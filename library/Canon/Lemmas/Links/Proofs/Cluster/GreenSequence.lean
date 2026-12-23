import Canon.Lemmas.Links.Proofs.Cluster.FrameStep
import Canon.Published.Cluster.GreenSequence
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Module

/-!
# Green mutation sequences: the two definitions agree

`Published.Cluster.IsGreenSequence B ks` mutates the exchange matrix `B` together with the identity
matrix below it and asks that the mutations take place at columns whose lower half has no negative
entry. `Cluster.UpWord ks (B, C)` mutates a family `C` of columns by a rule of its own and asks
that the columns at the mutations be nonnegative and nonzero. For the columns of the identity matrix
the two conditions are the same.

## Main results

* `Published.Links.GreenSequence.upWord_iff_isGreenSequence`: the two notions agree.
* `Published.Links.GreenSequence.upWord_iff`: the same for any linearly independent columns below
  the exchange matrix.
-/

open Cluster
open Published.Links.Cluster (extend frameStep_iff)

namespace Published.Links.GreenSequence

variable {ι : Type*} [DecidableEq ι]

/-- Mutation at a positive column keeps the columns linearly independent. -/
theorem linearIndependent_frameStep {p : Matrix ι ι ℤ × (ι → ι → ℤ)} {k : ι}
    (hp : LinearIndependent ℤ p.2) (h : IsPosVec (p.2 k)) :
    LinearIndependent ℤ (frameStep p k).2 := by
  -- the new columns are the images of the old ones under an involution
  let a : ι → ℤ := fun j => if j = k then -2 else max (p.1 k j) 0
  let T : (ι →₀ ℤ) →ₗ[ℤ] ι →₀ ℤ :=
    Finsupp.linearCombination ℤ fun j => Finsupp.single j 1 + a j • Finsupp.single k 1
  have hT : Function.Involutive T := by
    have h1 : T ∘ₗ T = LinearMap.id := by
      refine Finsupp.lhom_ext' fun j => LinearMap.ext_ring ?_
      simp only [T, LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
        one_smul, map_add, map_smul, LinearMap.id_apply]
      simp only [a, if_true]
      module
    exact fun x => LinearMap.congr_fun h1 x
  have h2 : Finsupp.linearCombination ℤ (frameStep p k).2 =
      Finsupp.linearCombination ℤ p.2 ∘ₗ T := by
    refine Finsupp.lhom_ext' fun j => LinearMap.ext_ring ?_
    simp only [T, LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
      one_smul, map_add, map_smul, frameStep]
    by_cases hj : j = k
    · subst hj
      rw [columnMutation_self]
      simp only [a, if_true]
      module
    · rw [columnMutation_of_pos _ _ h hj]
      simp only [a, if_neg hj]
  rw [LinearIndependent, h2, LinearMap.coe_comp]
  exact Function.Injective.comp hp hT.injective

/-- **Green mutation sequences below any linearly independent columns.** -/
theorem upWord_iff {B : Matrix ι ι ℤ} {C : ι → ι → ℤ} (hC : LinearIndependent ℤ C) (ks : List ι) :
    UpWord ks (B, C) ↔ ∀ (t : Fin ks.length) (i : ι),
      0 ≤ (ks.take t).foldl (matrixMutation Sum.inl) (extend (B, C)) (.inr i) (ks.get t) := by
  suffices ∀ p : Matrix ι ι ℤ × (ι → ι → ℤ), LinearIndependent ℤ p.2 → (UpWord ks p ↔
      ∀ (t : Fin ks.length) (i : ι),
        0 ≤ (ks.take t).foldl (matrixMutation Sum.inl) (extend p) (.inr i) (ks.get t)) from
    this _ hC
  clear hC
  induction ks with
  | nil => exact fun p _ => ⟨fun _ t => t.elim0, fun _ => trivial⟩
  | cons k ks ih =>
    intro p hp
    have h0 : IsPosVec (p.2 k) ↔ ∀ i, 0 ≤ extend p (.inr i) k :=
      and_iff_left (hp.ne_zero k)
    have h1 : (∀ (t : Fin (k :: ks).length) (i : ι), 0 ≤ ((k :: ks).take t).foldl
        (matrixMutation Sum.inl) (extend p) (.inr i) ((k :: ks).get t)) ↔
        (∀ i, 0 ≤ extend p (.inr i) k) ∧ ∀ (t : Fin ks.length) (i : ι), 0 ≤ (ks.take t).foldl
          (matrixMutation Sum.inl) (matrixMutation Sum.inl (extend p) k) (.inr i) (ks.get t) :=
      Fin.forall_fin_succ
    rw [h1, ← h0]
    refine and_congr_right fun hk => ?_
    rw [← (frameStep_iff p.1 p.2 k).2 (.inl hk.1)]
    exact ih _ (linearIndependent_frameStep hp hk)

/-- **The two notions of a green mutation sequence agree**: a word satisfies `Cluster.UpWord` for an
exchange matrix `B` with the columns of the identity matrix if and only if it satisfies
`Published.Cluster.IsGreenSequence` for `B`. -/
theorem upWord_iff_isGreenSequence (B : Matrix ι ι ℤ) (ks : List ι) :
    UpWord ks (B, fun k => Pi.single k 1) ↔ Published.Cluster.IsGreenSequence B ks := by
  have h : extend (B, fun k => Pi.single k 1) = Matrix.fromRows B 1 := by
    refine congrArg (Matrix.fromRows B) ?_
    ext i j
    simp [Matrix.one_apply, Pi.single_apply]
  have hli : LinearIndependent ℤ fun k : ι => (Pi.single k 1 : ι → ℤ) :=
    Pi.linearIndependent_single_one ι ℤ
  rw [upWord_iff hli, h, Published.Cluster.IsGreenSequence]

end Published.Links.GreenSequence
