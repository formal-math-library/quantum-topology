/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting.CornerLimit
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting.Line
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting.SectionsProduct
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting.TensorSection

/-!
# The product with the class of the trivial representation at a point

## Main results

* `KTheory.CompactOperatorBundle.Pairing.map_sectionsMap_eq`: a class of a corner is the product of
  the class of its slices with that of the trivial representation.
-/

open InnerProductSpace

noncomputable section

namespace KTheory.CompactOperatorBundle.Pairing

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}
  (μ : Pairing τ₁ τ₂ τ f)

variable [Subsingleton X₂] {q : P₂} {π : G →* unitary (H₂ →L[ℂ] H₂)} {κ : Type*} [Fintype κ]
  [DecidableEq κ] {ρ : G →* Matrix κ κ ℂ} {e : Matrix κ κ (Unitization ℂ τ₂.sectionAlgebra)}
  {w v : κ → H₂}

/-- A section that lives on an invariant subspace, in terms of its slices and of the units of a
line. -/
theorem targetMap_eq_sum (hf : IsHomeomorph f.1) (h : τ₂.IsTrivialLine q π ρ e w v)
    (V : FiniteInvariant ((unitary (H₂ →L[ℂ] H₂)).subtype.comp π))
    {j j' : Fin V.dim → κ → τ₂.sectionAlgebra}
    (hj : ∀ a n, (j a n).1 q = rankOne ℂ (V.vec a) (v n))
    (hj' : ∀ a n, (j' a n).1 q = rankOne ℂ (w n) (V.vec a)) (c : μ.corner q V) :
    μ.targetMap (Unitization.inr (c : τ.Sections)) =
      ∑ a, ∑ b, ∑ n, μ.commutingMaps.left (μ.sliceHom hf q V c a b) *
        μ.commutingMaps.right ((j a n : Unitization ℂ τ₂.sectionAlgebra) * j' b n) := by
  have hc : (c : τ.Sections) = ∑ a, ∑ b, ∑ n, μ.tensorSection hf
      (μ.sliceSection hf q (V.vec a) (V.vec b) c) (j a n * j' b n : τ₂.sectionAlgebra) :=
    μ.eq_of_frame_eq hf.surjective q fun p => by
      have hn : ∀ a b, ∑ n, μ.right ((j a n * j' b n : τ₂.sectionAlgebra).1 q) =
          μ.right (rankOne ℂ (V.vec a) (V.vec b)) := fun a b => by
        rw [← map_sum]
        refine congrArg μ.right ?_
        calc ∑ n, (j a n).1 q * (j' b n).1 q = ∑ n, inner ℂ (v n) (w n) •
              rankOne ℂ (V.vec a) (V.vec b) := Finset.sum_congr rfl fun n _ => by
                rw [hj, hj', ContinuousLinearMap.mul_def, rankOne_comp_rankOne]
          _ = _ := by rw [← Finset.sum_smul, h.sum_inner, one_smul]
      have hP : μ.right V.1.starProjection = ∑ a, μ.right (rankOne ℂ (V.vec a) (V.vec a)) := by
        rw [← map_sum]
        exact congrArg μ.right (ContinuousLinearMap.ext fun x => by
          simp [V.starProjection_apply])
      obtain ⟨h₁, h₂⟩ := μ.mem_corner.1 c.2 p
      rw [← τ.frameEval_apply (μ.frame p q) (∑ a, _)]
      simp only [map_sum, frameEval_apply]
      calc (c : τ.Sections) (μ.frame p q) = μ.right V.1.starProjection *
            (c : τ.Sections) (μ.frame p q) * μ.right V.1.starProjection := by rw [h₁, h₂]
        _ = ∑ a, ∑ b, μ.left (μ.slice (V.vec a) (V.vec b) ((c : τ.Sections) (μ.frame p q))) *
              μ.right (rankOne ℂ (V.vec a) (V.vec b)) := by
            rw [hP, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ => μ.right_rankOne_mul_mul _ _ _ _ _
        _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
            rw [← hn, Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ => (μ.tensorSection_frame hf
              (μ.sliceSection hf q (V.vec a) (V.vec b) c) (j a n * j' b n : τ₂.sectionAlgebra)
              p q).symm
  let F : τ.Sections →+ μ.productAlgebra :=
    { toFun := fun s => μ.targetMap (Unitization.inr s)
      map_zero' := (congrArg μ.targetMap (Unitization.inr_zero ℂ)).trans (map_zero μ.targetMap)
      map_add' := fun s t => (congrArg μ.targetMap (Unitization.inr_add ℂ s t)).trans
        (map_add μ.targetMap _ _) }
  refine (congrArg F hc).trans ?_
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun n _ => ?_
  refine (μ.left_mul_right_eq hf _ _).symm.trans (congrArg _ (congrArg _ ?_))
  exact Unitization.inr_mul ℂ _ _

variable [IsTopologicalGroup G] [CompactSpace G]

/-- **The product with the class of a trivial line.** -/
theorem map_sectionsMap_eq (hf : IsHomeomorph f.1) (h : τ₂.IsTrivialLine q π ρ e w v)
    (hρ : Continuous ρ) (he : IsIdempotentElem e) (heq : Intertwines τ₂.action ρ ρ e)
    (V : FiniteInvariant ((unitary (H₂ →L[ℂ] H₂)).subtype.comp π)) (hW : Continuous V.matrixRep)
    (hi : (μ.cornerAction h.smul_frame V).IsEquivariant τ.sectionsAction
      (NonUnitalSubalgebraClass.subtype (μ.corner q V))) (y : (μ.cornerAction h.smul_frame V).k0) :
    equivariantK0.map μ.sectionsMap μ.sectionsMap_unitAction
        (AlgAction.unitK0Map (NonUnitalSubalgebraClass.subtype (μ.corner q V)) hi y) =
      k0Product μ.isCommutingPair_leftMap
        (flattenHom (μ.isMatrixEquivariant_sliceHom h.smul_frame V hf) hW y)
        (idemClass τ₂.action ρ hρ e he heq) := by
  choose j hj using fun a n => τ₂.exists_frameEval_eq q
    (isCompactOperator_rankOne_apply (V.vec a) (v n))
  choose j' hj' using fun a n => τ₂.exists_frameEval_eq q
    (isCompactOperator_rankOne_apply (w n) (V.vec a))
  have hφ := AlgAction.comp_unitMap_unitAction _ hi μ.sectionsMap μ.sectionsMap_unitAction
  rw [AlgAction.map_unitK0Map _ hi μ.sectionsMap μ.sectionsMap_unitAction hφ]
  refine (h.isLineUnits V hj hj').map_eq_k0Product μ.isCommutingPair_leftMap
    (μ.isMatrixEquivariant_sliceHom h.smul_frame V hf) hW hρ he heq hφ (fun c => ?_) y
  have hc : AlgAction.unitMap (NonUnitalSubalgebraClass.subtype (μ.corner q V)) c =
      Unitization.inr (c : τ.Sections) := Unitization.ext (by simp) (by simp)
  exact (congrArg μ.sectionsMap hc).trans (μ.targetMap_eq_sum hf h V hj hj' c)

end KTheory.CompactOperatorBundle.Pairing
