/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.MarkTransfer
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.UnionAbsorb
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Seam
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Sides

/-!
# The state sum of a region as a function of the weight

It is linear in the weight, and sees its values at labels of the degrees of the sides and at states
of these labels only.

## Main results

* `FurtherTheorems.GraphHQFT.Region.sum_sum_mul`: the state sum of a linear combination of weights.
* `FurtherTheorems.GraphHQFT.Region.IsProper.sum_congr`: weights with the same values at labels and
  states of the triangles.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT DefectTQFT.TetraSystem FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface
open FieldTheoryResults.Orbifold (faceMapping)

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} [Nonempty R.Label]

/-- The state sum of a linear combination of weights. -/
theorem sum_sum_mul {ι : Type*} (S : Finset ι) (a : ι → k)
    (Ψ : ι → (P.around.W → R.Label) → (P.around.W → ℕ) → k) :
    P.sum φ R (fun χ s => ∑ i ∈ S, a i * Ψ i χ s) = ∑ i ∈ S, a i * P.sum φ R (Ψ i) := by
  unfold sum
  split_ifs
  · exact systemSumWith_sum_mul _ _ _ _ _ _ _ S a _
  · simp

/-- The state sum of a multiple of a weight. -/
theorem sum_mul_left (a : k) (Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k) :
    P.sum φ R (fun χ s => a * Ψ χ s) = a * P.sum φ R Ψ := by
  simpa using sum_sum_mul (φ := φ) {()} (fun _ => a) fun _ => Ψ

/-- **Weights with the same values at labels and states of the triangles** have the same sum. -/
theorem IsProper.sum_congr (hP : P.IsProper) {d : P.Index → Fin 3 → G}
    (hd : ∀ i m, P.IsSideDegree φ i m (d i m))
    {Ψ Ψ' : (P.around.W → R.Label) → (P.around.W → ℕ) → k}
    (h : ∀ χ s, (∀ i m, χ (P.face i (sideMiddlePoint m)) ∈ R.labelsOfDegree (d i m)) →
      (∀ i, s (P.face i stdSimplex.barycenter) < R.rank (χ (P.face i (sideMiddlePoint 0)))
        (χ (P.face i (sideMiddlePoint 1))) (χ (P.face i (sideMiddlePoint 2)))) → Ψ χ s = Ψ' χ s) :
    P.sum φ R Ψ = P.sum φ R Ψ' := by
  unfold sum
  split_ifs with hS
  · set S := hS.some
    have hi := S.isEmbedding.injective
    refine systemSumWith_congr _ _ _ _ _ _ _ _ fun χ s hχ hs => h _ _ (fun i m => ?_) fun i => ?_
    · obtain ⟨a, -, ha⟩ := S.exists_faceMapping_eq hP i
      rw [← ha, hi.extend_apply, ← hd i m S _ (ha _)]
      exact hχ _ (faceMapping_side_mem S.system a m)
    · obtain ⟨a, -, ha⟩ := S.exists_faceMapping_eq hP i
      have hm := hs _ (S.system.mem_faceCentres.2 ⟨a.1, a.2, rfl⟩)
      rw [stateSet_faceCentre] at hm
      simp only [← ha, hi.extend_apply, ← edgeCentre_succAbove]
      exact Finset.mem_range.1 hm
  · rfl

end FurtherTheorems.GraphHQFT.Region

end
