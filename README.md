# 研究ノート | Research notes

製作者 **Shoichi Yamaguchi（山口晶一）** · [公開サイト](https://sho1-y.github.io/research-notes/) · [更新履歴](https://github.com/Sho1-Y/research-notes/commits/main/)

この研究に関するお問い合わせは、専用のGitHub Issuesにお寄せください。 [お問い合わせ / Contact](https://github.com/Sho1-Y/research-notes/issues)（公開）

生成AI（ChatGPT）を利用した未査読の研究草稿です。結果・新規性の独立検証は未完了です。AI-assisted drafts, not peer reviewed.

## 初回公開分（2026-12-23）

プレプリントの単体PDFは著者の日英表記・問い合わせ先・公開日・AI利用声明を加えた v1.2 です。本文と再現用ZIPは初版のままです。

## プレプリント / Preprints

### 三角格子イジング反強磁性体の動的凍結（プレプリント）

縞が完成する直前に残る二本の壁を追い、消滅までの時間と、まれに壁の間隔が再び広がる過程を調べる。

[日本語](./Stripe_JA.pdf)　[English](./Stripe_EN.pdf)　[先行ノート](./TwoWallKinetics.pdf)　[再現データとコード](./Stripe_Reproduction.zip)　

### 周期2のハーシャッド数列（プレプリント）

十進法で最小スケーリング周期が2となる数列について、初項の最小桁数を1867桁とする証明案。Leanファイルと検算資料を併録。

[日本語](./Harshad_JA.pdf)　[English](./ShortestPeriodTwo.pdf)　[Lean](./DigitSums.lean)　[証明と検算](./Harshad_Period2.zip)　

## 研究ノート / Research Notes

### 三次元イジング模型の二粒子転送（研究記録）

最短経路の総和と、軸方向を限定した二歩分の補正を扱う。三次元自由エネルギーの厳密解は未解決。

[全体像](./IsingHandoff.pdf)　[第16稿](./IsingPair.pdf)　[第17稿](./IsingExtra.pdf)　[全17稿とコード](./IsingHandoff.zip)　

### 多体相関から長さの交換子へ（理論ノート）

ファノ平面を用いたマヨラナ模型から、異なる時刻の測定順序と量子重力の長さ演算子の関係を探る。

[日本語](./QuantumGravity.pdf)　[計算資料](./GravityLab.zip)　

### 交差する物質線と重力の境界電荷（理論ノート）

二次元重力で、物質線の交差に現れる内部自由度を調べる。作用に加えた仮定と、そこから従う結論を区別して読むための試論。

[日本語](./GravityAction.pdf)　[計算資料](./ActionLab.zip)　

## 研究課題 / Open Problems

### 長方形のノイマン固有値と格子点（予備結果）

第833固有値に関する反例候補を楕円内の格子点の計数に帰着する。新規性は要確認。

[研究ノート](./Neumann_Research.md)　[検算](./neumann_check.py)　

### 左不変計量と測地フレーム（予備結果）

リー群に左不変な正規直交測地フレームが存在する条件を考える。計量を変えたときの違いを7次元の例で調べる。

[研究ノート](./Geodesic_Frames.md)　

### 八点相関で読む量子幾何（研究提案）

スペクトルと低次の相関関数が一致する二つの系を、八点相関で識別する構成を検討する。

[日本語](./ChordReadout.pdf)　[計算資料](./ChordReadout.zip)　

## 公開資料の追加方法

1. PDFの作成者情報、ZIPの内容、公開権限を確認してください。公開後に削除しても履歴に残ります。一覧外のファイルも公開されます。
2. 研究名・版・言語を揃えます。例として ising-v2-ja.pdf、ising-v2-en.pdf、ising-v2-code.zip を使用できます。
3. [アップロード](https://github.com/Sho1-Y/research-notes/upload/main)して main にコミットします。PDF、ZIP、CSV、PY、LEAN、IPYNB、TEX、TXT、JL が一覧に自動追加されます。テーマ別にまとめる場合は index.html の記事と known 配列を更新します。
4. 公開ページとリンクを確認します。改訂・撤回時は対象の版、変更内容と理由を記録してください。

著者、日付、版、仮定、限界、AI利用と検証範囲、参考文献、再現環境、コマンドと乱数シードを資料に明記してください。引用時には対象のコミットへのリンクも添えてください。
