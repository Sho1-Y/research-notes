"""Exact endpoint checks for rectangular Neumann modes. Python >= 3.9."""
from math import isqrt
from fractions import Fraction as Q

def row_max(s,D,T):
    # For t=s/sqrt(D), mode i^2/t+j^2*t is at most T/sqrt(D)
    # iff D*i^2+s^2*j^2 <= T*s.
    a,b=s.numerator,s.denominator
    return [isqrt(a*(T*b-j*j*a)//(D*b*b)) for j in range(isqrt(T*b//a)+1)]

def check(k,D,T,critical):
    def common(s,t):
        return sum(min(u,v)+1 for u,v in zip(row_max(s,D,T),row_max(t,D,T)))
    def cover(a,b,depth):
        h=common(a,b)
        if h>=k+1: return [(a,b,h)]
        if depth>40: raise ValueError((k,float(a),float(b),h))
        m=(a+b)/2
        return cover(a,m,depth+1)+cover(m,b,depth+1)
    S=critical[0]
    H=row_max(S,D,T)
    boundary=[(i,j) for j,i in enumerate(H) if D*i*i+S*S*j*j==T*S]
    closed=sum(i+1 for i in H)
    assert closed-len(boundary)<=k<closed
    assert S*S>=D
    # By symmetry t>=1 suffices. At s>=D*k^2/T use modes (0,0),...,(k,0).
    ends=sorted(set([Q(isqrt(D)),*map(Q,critical),Q((k*k*D+T-1)//T)]))
    assert ends[0]**2<=D and ends[-1]*T>=D*k*k
    data=[]
    for a,b in zip(ends,ends[1:]): data+=cover(a,b,0)
    assert all(h>=k+1 for a,b,h in data)
    assert all(r[1]==s[0] for r,s in zip(data,data[1:]))
    candidates=set()
    for s in set(ends).union(a for a,b,h in data):
        row=row_max(s,D,T)
        opened=sum(i+1-int(D*i*i+s*s*j*j==T*s) for j,i in enumerate(row))
        if opened<=k: candidates.add(s)
    print("possible s:", sorted(candidates))
    assert candidates == set(critical)
    print("index",k,"boundary",boundary,"closed",closed,"intervals",len(data))
    return data

def compare(p,q):
    L=sorted((i*i*q*q+j*j*p*p,i,j) for i in range(64) for j in range(64))
    V=L[833][0]
    assert min(p,q)**2*64**2 > V
    print("ratio",Q(p,q),"below and at most 1024:",sum(w<1024*p*q for w,i,j in L),
          sum(w<=1024*p*q for w,i,j in L),"mode:",L[833][1:],"value:",Q(V,p*q))
    if (p,q)==(11,9):
        assert sum(1+isqrt((101379-121*j*j)//81) for j in range(29))==833
    return Q(V,p*q)

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Do not use -O")
    assert compare(1,1)==1024
    assert compare(11,9)==Q(101380,99)>1024
    for n,k in [(0,1),(1,4),(2,15),(3,56),(4,214),(5,833)]:
        r=2**n
        assert k==sum(isqrt(r*r-i*i-1)+1 for i in range(r))
        if n<5:
            check(k,1,r*r,[1,4] if n in (1,2) else [1])
        else:
            assert 6400**2>39*1024**2
            check(k,39,6400,[16])

