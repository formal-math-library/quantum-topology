import Canon.Bridge.Proofs.Cluster.ThetaBases.Chambers
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.TropicalRun
import Canon.Published3.Cluster.SeedGVector

/-!
# The vectors of a seed are the g-vectors of its variables

`Cluster.IsChamberVectors` describes the vectors of a seed by the exchanges that lead to it and by a
choice of side at each of them. The vectors it describes are the g-vectors
`Published3.Cluster.seedGVector` along the same exchanges.

## Main statements

* `Published3.Links.seedGVector_cons`: the first mutation of a g-vector.
* `Published3.Links.isChamberVectors_iff_seedGVector`: the two descriptions agree.
-/

open Cluster Matrix GarsideBaxter.DonaldsonThomas

namespace Published3.Links

variable {ι : Type*} [DecidableEq ι]

/-- The g-vectors seen from the first of two neighbouring seeds are the ones seen from the second,
changed by a tropical mutation. -/
theorem seedGVector_cons (b : Matrix ι ι ℤ) (k : ι) (ks : List ι) (i : ι) :
    Published3.Cluster.seedGVector b (k :: ks) i =
      tropicalXMutation (matrixMutation id b k) k
        (Published3.Cluster.seedGVector (matrixMutation id b k) ks i) := by
  rw [Published3.Cluster.seedGVector, List.reverse_cons, tropicalXRun_append, List.foldl_cons,
    foldl_matrixMutation_reverse]
  rfl

variable [Fintype ι] {ex : Finset ι} {F : Type*} [Field F]

/-- The variables `S` are reached from the variables `x` with the exchange matrix `B` by the
exchanges at the entries of a list, where no variable on the way is zero. -/
inductive ExchangesTo (S : ι → F) : List ex → (ι → F) → Matrix ι ex ℤ → Prop
  | nil (B : Matrix ι ex ℤ) : ExchangesTo S [] S B
  | cons {x : ι → F} {B : Matrix ι ex ℤ} {ks : List ex} (k : ex) (hx : ∀ i, x i ≠ 0) {y : F}
      (hy0 : y ≠ 0) (hy : x k * y = ∏ i, x i ^ (B i k).toNat + ∏ i, x i ^ (-B i k).toNat)
      (h : ExchangesTo S ks (Function.update x k y)
        (matrixMutation (fun j : ex => (j : ι)) B k)) :
      ExchangesTo S (k :: ks) x B

omit [Fintype ι] in
/-- The exchangeable columns of a square matrix follow the mutations. -/
theorem matrixMutation_id_apply {b : Matrix ι ι ℤ} {B : Matrix ι ex ℤ}
    (hb : ∀ i (j : ex), b i j = B i j) (k : ex) (i : ι) (j : ex) :
    matrixMutation id b k i j = matrixMutation (fun j : ex => (j : ι)) B k i j := by
  simp [matrixMutation, hb]

omit [Fintype ι] in
/-- The shear of an exchange on the side of a vector is its tropical mutation. -/
theorem shearPoint_exchangeShift {b : Matrix ι ι ℤ} {B : Matrix ι ex ℤ}
    (hb : ∀ i (j : ex), b i j = B i j) (k : ex) {f : ℤ} (hf : f = 1 ∨ f = -1) {v : ι → ℤ}
    (hv : f * v k ≤ 0) :
    shearPoint (k : ι) (exchangeShift B k f) v =
      tropicalXMutation (matrixMutation id b k) k v := by
  funext i
  by_cases hi : i = k
  · subst hi
    simp [shearPoint, tropicalXMutation]
  · rw [tropicalXMutation_eq _ (k : ι) _ hi (s := -f) (by omega) (by linarith), shearPoint,
      Function.update_of_ne hi, matrixMutation_of_eq id b k i k (.inr rfl), hb]
    simp [exchangeShift]

/-- The vectors of a seed are the g-vectors along exchanges that lead to it. -/
theorem exists_seedGVector_of_isChamberVectors {S x : ι → F} {B : Matrix ι ex ℤ} {v : ι → ι → ℤ}
    (h : IsChamberVectors S x B v) {b : Matrix ι ι ℤ} (hb : ∀ i (j : ex), b i j = B i j) :
    ∃ ks : List ex, ExchangesTo S ks x B ∧
      v = Published3.Cluster.seedGVector b (ks.map (↑)) := by
  induction h generalizing b with
  | refl B => exact ⟨[], .nil B, rfl⟩
  | step k f hf hx hy0 hy _ hsign ih =>
    obtain ⟨ks, hks, rfl⟩ := ih (matrixMutation_id_apply hb k)
    refine ⟨k :: ks, .cons k hx hy0 hy hks, ?_⟩
    funext i
    rw [List.map_cons, seedGVector_cons]
    exact shearPoint_exchangeShift hb k hf (hsign i)

/-- For an exchange matrix of full rank the g-vectors along exchanges are the vectors of the seed
that they lead to. -/
theorem ExchangesTo.isChamberVectors {S x : ι → F} {B : Matrix ι ex ℤ} {ks : List ex}
    (h : ExchangesTo S ks x B) {d : ι → ℕ+} (hB : IsScaledFullRank d B) {b : Matrix ι ι ℤ}
    (hb : ∀ i (j : ex), b i j = B i j) :
    IsChamberVectors S x B (Published3.Cluster.seedGVector b (ks.map (↑))) := by
  induction h generalizing b with
  | nil B => exact .refl B
  | cons k hx hy0 hy _ ih =>
    have hv := ih (hB.matrixMutation k) (matrixMutation_id_apply hb k)
    obtain ⟨f, hf, hsign⟩ := hv.exists_sign (hB.matrixMutation k) k
    convert IsChamberVectors.step k f hf hx hy0 hy hv hsign using 1
    funext i
    rw [List.map_cons, seedGVector_cons]
    exact (shearPoint_exchangeShift hb k hf (hsign i)).symm

/-- **The vectors of a seed are the g-vectors of its variables**, for every exchange matrix of full
rank and every square matrix `b` with the same exchangeable columns. -/
theorem isChamberVectors_iff_seedGVector {S x : ι → F} {B : Matrix ι ex ℤ} {d : ι → ℕ+}
    (hB : IsScaledFullRank d B) {b : Matrix ι ι ℤ} (hb : ∀ i (j : ex), b i j = B i j)
    {v : ι → ι → ℤ} :
    IsChamberVectors S x B v ↔ ∃ ks : List ex, ExchangesTo S ks x B ∧
      v = Published3.Cluster.seedGVector b (ks.map (↑)) :=
  ⟨fun h => exists_seedGVector_of_isChamberVectors h hb, fun ⟨_, h, hv⟩ =>
    hv ▸ h.isChamberVectors hB hb⟩

end Published3.Links
