/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting.CornerLimit
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting.LineCorner

/-!
# The slices of the tensor product with a line

## Main results

* `KTheory.CompactOperatorBundle.Pairing.flattenHom_lineHom`: they give the class back.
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

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The slices of the tensor product with a line give the class back. -/
theorem flattenHom_lineHom (hf : IsHomeomorph f.1) (h : τ₂.IsTrivialLine q π ρ e w v)
    {V V' : FiniteInvariant ((unitary (H₂ →L[ℂ] H₂)).subtype.comp π)}
    (hV : ∀ n, w n ∈ V.1 ∧ v n ∈ V.1) (hVV' : V ≤ V') (hρ : Continuous ρ)
    (hW : Continuous V'.matrixRep)
    (hi : (μ.cornerAction h.smul_frame V).IsEquivariant (μ.cornerAction h.smul_frame V')
      (NonUnitalSubalgebra.inclusion (μ.corner_mono q hVV'))) (x : τ₁.sectionsAction.k0) :
    flattenHom (μ.isMatrixEquivariant_sliceHom h.smul_frame V' hf) hW
      (AlgAction.unitK0Map (NonUnitalSubalgebra.inclusion (μ.corner_mono q hVV')) hi
        (flattenHom (μ.isMatrixEquivariant_lineHom hf h hV) hρ x)) = x := by
  rw [AlgAction.unitK0Map, flattenHom_map]
  refine flattenHom_flattenHom _ hρ _ hW (u := fun n a => inner ℂ (V'.vec a) (w n))
    (v := fun n a => inner ℂ (v n) (V'.vec a)) (h.sum_inner_mul_inner fun n => hVV' (hV n).1)
    (h.sum_mul_inner fun n => hVV' (hV n).1) h.sum_inner_mul (fun c n m a b => ?_) x
  have hs : μ.sliceSection hf q (V'.vec a) (V'.vec b) (μ.lineSection hf h hV n m c) =
      (inner ℂ (V'.vec a) (w n) * inner ℂ (v m) (V'.vec b)) • c := Sections.ext fun p => by
    rw [sliceSection_apply, μ.lineSection_frame, μ.slice_left_mul_right, rankOne_apply,
      inner_smul_right, mul_comm, Sections.smul_apply]
  refine Eq.trans ?_ ((congrArg Unitization.inr hs).trans (Unitization.inr_smul ℂ _ _))
  have hu : ∀ s : μ.corner q V, AlgAction.unitMap (NonUnitalSubalgebra.inclusion
      (μ.corner_mono q hVV')) (s : Unitization ℂ (μ.corner q V)) =
      (NonUnitalSubalgebra.inclusion (μ.corner_mono q hVV') s : Unitization ℂ (μ.corner q V')) :=
    fun s => lift_inr _ s
  rw [AlgHom.comp_apply, lift_inr]
  refine (congrFun (congrFun (congrArg _ (hu _)) a) b).trans ?_
  rw [lift_inr]
  rfl

end KTheory.CompactOperatorBundle.Pairing
