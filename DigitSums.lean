/- Sharp decimal digit-sum bounds. Lean 4.19.0. Standard library only. -/
import Std
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000

namespace Decimal

/-- Ordinary decimal digit sum (zero has digit sum zero). -/
def s (n : Nat) : Nat :=
  if h : n = 0 then 0 else n % 10 + s (n / 10)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

@[simp] theorem s_zero : s 0 = 0 := by rw [s]; simp

theorem s_step (n : Nat) : s n = n % 10 + s (n / 10) := by
  by_cases h : n = 0
  · subst n; simp
  · rw [s, dif_neg h]

/-- An executable bounded digit sum, used only after proving it agrees with s. -/
def low : Nat → Nat → Nat
  | 0, _ => 0
  | m+1, n => n % 10 + low m (n/10)

theorem s_low {m n : Nat} (h : n < 10^m) : s n = low m n := by
  induction m generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    subst n; simp [low]
  | succ m ih =>
    rw [Nat.pow_succ] at h
    rw [s_step n, low, ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 h)]

theorem s_le {m n : Nat} (h : n < 10^m) : s n ≤ 9*m := by
  rw [s_low h]
  clear h
  induction m generalizing n with
  | zero => simp [low]
  | succ m ih => rw [low]; specialize ih (n := n/10); omega

theorem s_mod (n : Nat) : s n % 9 = n % 9 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst n; simp
    · have e := ih (n/10) (Nat.div_lt_self (by omega) (by decide))
      rw [s_step n]
      omega

theorem join (a b k : Nat) (hb : b < 10^k) :
    s (10^k*a + b) = s a + s b := by
  induction k generalizing b with
  | zero =>
    have : b = 0 := by simpa using hb
    subst b; simp
  | succ k ih =>
    rw [Nat.pow_succ] at hb
    rw [Nat.pow_succ', Nat.mul_assoc, s_step (10*(10^k*a)+b),
      show (10*(10^k*a)+b)%10 = b%10 by omega,
      show (10*(10^k*a)+b)/10 = 10^k*a+b/10 by omega,
      ih _ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 hb), s_step b]
    omega

theorem shift (a k : Nat) : s (10^k*a) = s a := by
  simpa using join a 0 k (Nat.pow_pos (by decide : 0 < 10))

/-- Potential indexed by the carry. -/
def P (c : Nat) : Nat :=
  [0,31,32,33,34,35,36,37,38,39,61,62,63,64,59,60,
   61,62,63,64,62,63,64,65,60,61,62,63,61,62,63,64,
   65,66,61,62,63,64,62,63,64,65,66,67,62,63,64,65,
   63,64,65,66,67,68,63,64,65,66,64,65,66,67,68,69][c]?.getD 0

/-- Kernel reduction on small closed Boolean expressions. -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | m+1, p => p m && allBelow m p

theorem checked {m : Nat} {p : Nat → Bool} (ok : allBelow m p = true)
    {i : Nat} (hi : i < m) : p i = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [allBelow, Bool.and_eq_true] at ok
    by_cases e : i = m
    · exact e ▸ ok.1
    · exact ih ok.2 (by omega)

def edge (u d : Nat) : Bool :=
  decide (4*d + P u ≤ 30 + (64*d+u)%10 + P ((64*d+u)/10))

theorem edgeTable : allBelow 64 (fun u => allBelow 10 (edge u)) = true := by
  decide +kernel

theorem initialTable :
    allBelow 64 (fun c => decide (4*low 6 (15625*c) ≤ 102 + P c)) = true := by
  decide +kernel

theorem carry {m z c : Nat} (hc : c < 64) (hx : 64*z+c < 10^m) :
    4*s z + P c ≤ 30*m + s (64*z+c) := by
  induction m generalizing z c with
  | zero =>
    simp only [Nat.pow_zero] at hx
    have : z = 0 := by omega
    have : c = 0 := by omega
    subst z c
    simp [show P 0 = 0 by decide]
  | succ m ih =>
    have hd : z%10 < 10 := by omega
    have he : 4*(z%10) + P c ≤ 30 + (64*(z%10)+c)%10 + P ((64*(z%10)+c)/10) :=
      of_decide_eq_true (checked (checked edgeTable hc) hd)
    rw [Nat.pow_succ] at hx
    have h := ih (z := z/10) (c := (64*(z%10)+c)/10) (by omega) (by omega)
    rw [s_step z, s_step (64*z+c),
        show (64*z+c)/10 = 64*(z/10)+(64*(z%10)+c)/10 by omega]
    omega

/-- Main bound, with leading zeros permitted. -/
theorem sharpBound {m x : Nat} (hx : x < 10^m) :
    4*s (15625*x) ≤ 30*m + 102 + s x := by
  have hc : x%64 < 64 := by omega
  have h := carry (z := x/64) hc (m := m) (by omega)
  rw [Nat.div_add_mod] at h
  have hi : 4*low 6 (15625*(x%64)) ≤ 102 + P (x%64) :=
    of_decide_eq_true (checked initialTable hc)
  have hb : 15625*(x%64) < 10^6 := by omega
  rw [show 15625*x = 10^6*(x/64)+15625*(x%64) by omega,
    join _ _ _ hb, s_low hb]
  omega


/-- m is the number of digits minus one. -/
def lengthAt (m x : Nat) : Prop := 10^m ≤ x ∧ x < 10^(m+1)

theorem extendLength {m x k b : Nat} (hx : lengthAt m x) (hb : b < 10^k) :
    lengthAt (m+k) (10^k*x+b) := by
  unfold lengthAt at *
  have lo := Nat.mul_le_mul_left (10^k) hx.1
  have hi := Nat.mul_le_mul_left (10^k) hx.2
  rw [show m+k+1 = k+(m+1) by omega, Nat.add_comm m k, Nat.pow_add, Nat.pow_add]
  rw [Nat.mul_succ] at hi
  omega

/-- A prefix in carry state 63 with two recorded digit sums. -/
def run (m a b : Nat) : Prop :=
  ∃ x z, lengthAt m x ∧ 64*z+63 = x ∧ s x = a ∧ s z = b

theorem start63 : run 1 9 0 := by
  refine ⟨63, 0, by unfold lengthAt; decide, rfl, ?_, s_zero⟩
  rw [s_low (show 63 < 10^2 by decide)]; decide

theorem start511 : run 2 7 7 := by
  refine ⟨511, 7, by unfold lengthAt; decide, rfl, ?_, ?_⟩
  · rw [s_low (show 511 < 10^3 by decide)]; decide
  · rw [s_low (show 7 < 10^1 by decide)]; decide

theorem insert35 {m a b : Nat} (h : run m a b) : run (m+2) (a+8) (b+17) := by
  obtain ⟨x,z,hx,e,h1,h2⟩ := h
  have u : 35 < 10^2 := by decide
  have v : 98 < 10^2 := by decide
  refine ⟨_,10^2*z+98,extendLength hx u,by omega,?_,?_⟩
  · rw [join _ _ _ u, h1, s_low u]; rfl
  · rw [join _ _ _ v, h2, s_low v]; rfl

theorem insert231 {m a b : Nat} (h : run m a b) : run (m+3) (a+6) (b+24) := by
  obtain ⟨x,z,hx,e,h1,h2⟩ := h
  have u : 231 < 10^3 := by decide
  have v : 987 < 10^3 := by decide
  refine ⟨_,10^3*z+987,extendLength hx u,by omega,?_,?_⟩
  · rw [join _ _ _ u, h1, s_low u]; rfl
  · rw [join _ _ _ v, h2, s_low v]; rfl

theorem blocks {m a b : Nat} (h : run m a b) (i j : Nat) :
    run (m+2*i+3*j) (a+8*i+6*j) (b+17*i+24*j) := by
  induction j with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    induction i with
    | zero => simpa using h
    | succ i ih =>
      simp only [Nat.mul_succ, ← Nat.add_assoc]
      exact insert35 ih
  | succ j ih =>
    simp only [Nat.mul_succ, ← Nat.add_assoc]
    exact insert231 ih

theorem witness : ∃ x, lengthAt 1866 x ∧ s x = 6400 ∧ s (15625*x) = 15625 := by
  obtain ⟨x,z,hx,e,h1,h2⟩ := blocks start63 664 178
  have u : 155 < 10^3 := by decide
  have v : 986796875 < 10^9 := by decide
  refine ⟨_, extendLength hx u, ?_, ?_⟩
  · rw [join _ _ _ u, h1, s_low u]; decide
  · rw [show 15625*(10^3*x+155) = 10^9*z+986796875 by omega,
        join _ _ _ v, h2, s_low v]
    decide

/-- An alternative shortest start with the longer suffix from the exploratory calculation. -/
theorem alternateWitness : ∃ x, lengthAt 1866 x ∧ s x = 6400 ∧ s (15625*x) = 15625 := by
  obtain ⟨x,z,hx,e,h1,h2⟩ := blocks start63 666 175
  have u : 23001331 < 10^8 := by decide
  have v : 98796895796875 < 10^14 := by decide
  refine ⟨_, extendLength hx u, ?_, ?_⟩
  · rw [join _ _ _ u, h1, s_low u]; decide
  · rw [show 15625*(10^8*x+23001331) = 10^14*z+98796895796875 by omega,
        join _ _ _ v, h2, s_low v]
    decide

theorem prescribedMin {x : Nat} (ha : s x = 6400) (hb : s (15625*x) = 15625) :
    10^1866 ≤ x := by
  apply Nat.le_of_not_lt
  intro h
  have := sharpBound h
  omega


/-- Complete value of the maximum, with m indexed from zero. -/
def maximum (m : Nat) : Nat :=
  if m = 0 then 117 else if m = 2 then 189 else 30*(m+1)+102

theorem finish23 {m a b : Nat} (h : run m a b) (he : 4*(b+59) = 30*(m+3)+102+(a+5)) :
    ∃ x, lengthAt (m+2) x ∧ 4*s (15625*x) = 30*(m+3)+102+s x := by
  obtain ⟨x,z,hx,e,h1,h2⟩ := h
  have u : 23 < 10^2 := by decide
  have v : 98796875 < 10^8 := by decide
  refine ⟨_,extendLength hx u,?_⟩
  rw [show 15625*(10^2*x+23) = 10^8*z+98796875 by omega,
      join _ _ _ u,join _ _ _ v,h1,h2,s_low u,s_low v]
  exact he

def test (t x : Nat) := decide (4*low 8 (15625*x) ≤ t + low 3 x)

theorem smallTable : allBelow 10 (test 117) = true ∧ allBelow 1000 (test 189) = true := by
  decide +kernel

theorem maximumUpper {m x : Nat} (hx : lengthAt m x) :
    4*s (15625*x) ≤ maximum m + s x := by
  have h := hx.2
  unfold maximum
  split
  · subst m
    rw [s_low (show 15625*x < 10^8 by omega), s_low (show x < 10^3 by omega)]
    exact of_decide_eq_true (checked smallTable.1 h)
  split
  · subst m
    rw [s_low (show 15625*x < 10^8 by omega), s_low (show x < 10^3 by omega)]
    exact of_decide_eq_true (checked smallTable.2 h)
  exact sharpBound h

theorem maximumAttained (m : Nat) :
    ∃ x, lengthAt m x ∧ 4*s (15625*x) = maximum m + s x := by
  by_cases h0 : m = 0
  · subst m
    refine ⟨3, by unfold lengthAt; decide, ?_⟩
    rw [s_low (show 15625*3 < 10^8 by decide), s_low (show 3 < 10^3 by decide)]
    decide
  by_cases h1 : m = 1
  · subst m
    refine ⟨51, by unfold lengthAt; decide, ?_⟩
    rw [s_low (show 15625*51 < 10^8 by decide), s_low (show 51 < 10^3 by decide)]
    decide
  by_cases h2 : m = 2
  · subst m
    refine ⟨627, by unfold lengthAt; decide, ?_⟩
    rw [s_low (show 15625*627 < 10^8 by decide), s_low (show 627 < 10^3 by decide)]
    decide
  rw [maximum, if_neg h0, if_neg h2]
  let k := (m-3)/2
  by_cases h : m = 1+2*k+3*0+2
  · rw [h]
    exact finish23 (blocks start63 k 0) (by omega)
  · have e : m = 2+2*k+3*0+2 := by dsimp [k] at *; omega
    rw [e]
    exact finish23 (blocks start511 k 0) (by omega)


/-- Period refers to scaling by a positive decimal power, as in Peet et al. -/
def Scales (a : Nat → Nat) (L : Nat) : Prop :=
  ∃ k : Nat, 0 < k ∧ ∀ n, a (n+L) = 10^k * a n

def PeriodTwoStart (x : Nat) : Prop :=
  0 < x ∧ ∃ a : Nat → Nat, a 0 = x ∧
    (∀ n, a (n+1) = s (a (n+1)) * a n ∧ a n < a (n+1)) ∧
    Scales a 2 ∧ ¬ Scales a 1

theorem criteria {x : Nat} (h : PeriodTwoStart x) :
    ∃ b k : Nat, 1 < b ∧ s (b*x) = b ∧ s x * b = 10^k ∧
      (∀ j : Nat, b ≠ 10^j) := by
  obtain ⟨hx, a, ax, step, ⟨k, hk, scale⟩, hn⟩ := h
  let b := s (a 1)
  have first : a 1 = b*x := by simpa only [ax] using (step 0).1
  have lt : x < b*x := by rw [← first, ← ax]; exact (step 0).2
  have hb : 1 < b := by
    apply Nat.lt_of_not_ge; intro le
    have := Nat.mul_le_mul_right x le
    omega
  have eb : s (b*x) = b := by rw [← first]
  have prod : s x * b = 10^k := by
    apply Nat.mul_right_cancel hx
    have e := (step 1).1
    rw [show a (1+1) = 10^k*x by simpa only [ax] using scale 0, shift, first] at e
    rw [Nat.mul_assoc]
    exact e.symm
  refine ⟨b,k,hb,eb,prod,?_⟩
  intro j ej
  have hj : 0 < j := by
    apply Nat.lt_of_not_ge; intro hz
    have : j = 0 := by omega
    rw [this, Nat.pow_zero] at ej
    omega
  have e0 : s (a 0) = b := by rw [ax, ← shift x j, ← ej]; exact eb
  apply hn
  refine ⟨j,hj,?_⟩
  intro n
  have hpair : s (a n) = b ∧ s (a (n+1)) = b := by
    induction n with
    | zero => exact ⟨e0,rfl⟩
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      change s (a (n+2)) = b
      rw [scale, shift, ih.1]
  exact (step n).1.trans (by rw [hpair.2,ej])

theorem logCrude (b : Nat) : b < 10^(b/10+2) := by
  have h := Nat.lt_two_pow_self (n := b/10)
  have t := Nat.pow_le_pow_left (by decide : 2 ≤ 10) (b/10)
  rw [Nat.pow_add]
  omega

theorem smallMultiplier {x b : Nat} (hx : x < 10^1867) (e : s (b*x) = b) :
    b < 17000 := by
  have step (r : Nat) (hr : b < 10^r) : b ≤ 9*(r+1867) := by
    have h : b*x < 10^(r+1867) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_lt_of_le hr (Nat.le_of_lt hx) (Nat.pow_pos (by decide : 0 < 10))
    exact e ▸ s_le h
  have h := step _ (logCrude b)
  have := step 6 (by omega)
  omega

theorem tenMod (k : Nat) : 10^k % 9 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

def candidates (t : Nat) : Bool :=
  let b := 9*t+1
  decide (10^8%b ≠ 0 ∨ b = 1 ∨ b = 10 ∨ b = 100 ∨ b = 1000 ∨ b = 10000 ∨
    b = 64 ∨ b = 640 ∨ b = 6400 ∨ b = 15625)

theorem possibleTable : allBelow 1900 candidates = true := by decide +kernel

theorem possible {b : Nat} (h : b < 17000) (e : b%9 = 1) (hd : b ∣ 10^8) :
    b = 1 ∨ b = 10 ∨ b = 100 ∨ b = 1000 ∨ b = 10000 ∨
    b = 64 ∨ b = 640 ∨ b = 6400 ∨ b = 15625 := by
  have hh := checked possibleTable (show b/9 < 1900 by omega)
  unfold candidates at hh
  dsimp only at hh
  rw [show 9*(b/9)+1 = b by omega] at hh
  exact (of_decide_eq_true hh).resolve_left (fun bad => bad (Nat.mod_eq_zero_of_dvd hd))


/-- A shortest start must have the indicated order of digit sums. -/
theorem forcedSums {x : Nat} (hs : PeriodTwoStart x) (hx : x < 10^1867) :
    s x = 6400 ∧ s (15625*x) = 15625 := by
  obtain ⟨b,k,hb,eb,prod,hpow⟩ := criteria hs
  have ha := s_le hx
  have hsmall := smallMultiplier hx eb
  have hprod := Nat.mul_le_mul (show s x ≤ 17000 by omega) (show b ≤ 17000 by omega)
  have hk : k ≤ 8 := by
    by_cases h : k ≤ 8
    · exact h
    · have := Nat.pow_le_pow_right (by decide : 0 < 10) (show 9 ≤ k by omega)
      omega
  have hd : b ∣ 10^k := by rw [← prod, Nat.mul_comm]; exact Nat.dvd_mul_right _ _
  have hm : b%9 = 1 := by
    have e := s_mod (b*x)
    rw [eb, Nat.mul_mod, ← s_mod x, ← Nat.mul_mod, Nat.mul_comm b, prod, tenMod] at e
    exact e
  have hh := possible hsmall hm (Nat.dvd_trans hd (Nat.pow_dvd_pow 10 hk))
  have hv := carry (z := x) (c := 0) (m := 1869) (by decide)
    (by rw [show 1869 = 1867+2 by decide,Nat.pow_add]; omega)
  rw [Nat.add_zero, show P 0 = 0 by decide] at hv
  rcases hh with e|e|e|e|e|e|e|e|e
  · omega
  · exact False.elim (hpow 1 e)
  · exact False.elim (hpow 2 e)
  · exact False.elim (hpow 3 e)
  · exact False.elim (hpow 4 e)
  · subst b
    have ht : 6 ≤ k := by
      apply Nat.le_of_not_lt; intro hl
      have := Nat.dvd_trans hd (Nat.pow_dvd_pow 10 (show k ≤ 5 by omega))
      exact (by decide : ¬64 ∣ 10^5) this
    have := Nat.pow_le_pow_right (by decide : 0 < 10) ht
    omega
  · subst b
    have ht : 7 ≤ k := by
      apply Nat.le_of_not_lt; intro hl
      have := Nat.dvd_trans hd (Nat.pow_dvd_pow 10 (show k ≤ 6 by omega))
      exact (by decide : ¬640 ∣ 10^6) this
    have := Nat.pow_le_pow_right (by decide : 0 < 10) ht
    rw [show 640*x = 10^1*(64*x) by omega, shift] at eb
    omega
  · subst b
    have ht : 8 ≤ k := by
      apply Nat.le_of_not_lt; intro hl
      have := Nat.dvd_trans hd (Nat.pow_dvd_pow 10 (show k ≤ 7 by omega))
      exact (by decide : ¬6400 ∣ 10^7) this
    have := Nat.pow_le_pow_right (by decide : 0 < 10) ht
    rw [show 6400*x = 10^2*(64*x) by omega, shift] at eb
    omega
  · subst b
    have := Nat.pow_le_pow_right (by decide : 0 < 10) hk
    have ha' := sharpBound hx
    have hk' : 8 ≤ k := by
      apply Nat.le_of_not_lt; intro h
      have := Nat.pow_le_pow_right (by decide : 0 < 10) (show k ≤ 7 by omega)
      omega
    have eq : k = 8 := by omega
    rw [eq] at prod
    omega

theorem periodLower {x : Nat} (hs : PeriodTwoStart x) : 10^1866 ≤ x := by
  apply Nat.le_of_not_lt
  intro hx
  obtain ⟨ha,hb⟩ := forcedSums hs (Nat.lt_trans hx
    (Nat.pow_lt_pow_of_lt (by decide) (by decide)))
  exact Nat.not_le_of_lt hx (prescribedMin ha hb)


def chain (x : Nat) : Nat → Nat
  | 0 => x
  | 1 => 15625*x
  | n+2 => 10^8 * chain x n

theorem builds {x : Nat} (hx : 0 < x) (ha : s x = 6400)
    (hb : s (15625*x) = 15625) : PeriodTwoStart x := by
  refine ⟨hx,chain x,rfl,?_,⟨8,by decide,fun n => by rw [chain]⟩,?_⟩
  · intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      match n with
      | 0 =>
        change 15625*x = s (15625*x)*x ∧ x < 15625*x
        rw [hb]; omega
      | 1 =>
        change 10^8*x = s (10^8*x)*(15625*x) ∧ 15625*x < 10^8*x
        rw [shift,ha]; omega
      | n+2 =>
        have h := ih n (by omega)
        change chain x ((n+1)+2) = s (chain x ((n+1)+2))*chain x (n+2) ∧
          chain x (n+2) < chain x ((n+1)+2)
        have sc (j : Nat) : chain x (j+2) = 10^8 * chain x j := by rw [chain]
        rw [sc (n+1),sc n,shift]
        constructor
        · rw [Nat.mul_left_comm (s _) (10^8), ← h.1]
        · exact Nat.mul_lt_mul_of_pos_left h.2 (by decide)
  · rintro ⟨j,_,h⟩
    have e : 15625*x = 10^j*x := h 0
    rw [e,shift,ha] at hb
    contradiction

/-- Complete characterization in the range of the shortest starts. -/
theorem shortStartIff {x : Nat} (hp : 0 < x) (hl : x < 10^1867) :
    PeriodTwoStart x ↔ (s x = 6400 ∧ s (15625*x) = 15625) := by
  exact ⟨fun h => forcedSums h hl, fun h => builds hp h.1 h.2⟩

/-- The shortest initial length among *all* genuine decimal period-two chains. -/
theorem shortestPeriodTwo :
    (∀ x, PeriodTwoStart x → 10^1866 ≤ x) ∧
    (∃ x, PeriodTwoStart x ∧ lengthAt 1866 x) := by
  refine ⟨fun _ h => periodLower h,?_⟩
  obtain ⟨x,hx,ha,hb⟩ := witness
  exact ⟨x, builds (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 10)) hx.1) ha hb, hx⟩

#print axioms sharpBound
#print axioms maximumUpper
#print axioms maximumAttained
#print axioms prescribedMin
#print axioms witness
#print axioms alternateWitness
#print axioms builds
#print axioms forcedSums
#print axioms shortStartIff
#print axioms shortestPeriodTwo

end Decimal

