/-
The deformation operator and its formal adjoint on product ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ProductEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TurnedAdjoint

/-!
# The deformation operator and its formal adjoint on product ends

On an end which is the product of a half line with a closed three-manifold the deformation operator
is `d/dt` plus an operator on the slices, and its formal adjoint is `-d/dt` plus the same operator.

## Main definitions

* `FurtherProofs.PropertyP.sliceOperatorAt hf v y`: the operator on the slices.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.formTurn_deformationAt`: the operator on the end.
* `FurtherProofs.PropertyP.IsProductEnd.formTurn_deformationAdjointAt`: the formal adjoint.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open ContinuousLinearMap (adjoint)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  (hf : IsLocalFrameOn J E' ∞ f univ) {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 4 → M → ℍ[ℝ]}
  {w : M → FormSpace} {p : ℝ × N}

/-- The operator on the slices at the connection zero. -/
def sliceOperatorAt (v : N → FormSpace) (y : N) : FormSpace :=
  ∑ k, sliceSymbol k (frameDeriv f k v y) + (halfField hf sliceSymbol y + sliceField hf y) (v y)

omit [FiniteDimensional ℝ E'] [BoundarylessManifold J N] [CompactSpace N] [T2Space N] in
/-- The adjoint of the symbol of the slices. -/
theorem adjoint_sliceSymbol (k : Fin 3) : adjoint (sliceSymbol k) = -sliceSymbol k :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun a b => by
    rw [neg_apply, inner_neg_left, isCliffordSystem_sliceSymbol.skew, neg_neg]).symm

omit [FiniteDimensional ℝ E'] [BoundarylessManifold J N] [CompactSpace N] [T2Space N] in
/-- The part of order zero which belongs to the symbol is skew. -/
theorem adjoint_halfField (y : N) :
    adjoint (halfField hf sliceSymbol y) = -halfField hf sliceSymbol y :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun a b => by
    simp only [halfField, neg_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, inner_neg_left,
      sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      isCliffordSystem_sliceSymbol.skew, mul_neg, Finset.sum_neg_distrib, neg_neg]).symm

/-- **The formal adjoint on a product.** -/
theorem deformationAdjointAt_cylinderFrame (B : Fin 4 → ℝ × N → ℍ[ℝ]) {v : ℝ × N → FormSpace}
    (hv : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, FormSpace) v p) :
    deformationAdjointAt (isLocalFrameOn_cylinderFrame hf) B v p =
      -deriv (fun t => v (t, p.2)) p.1 + sliceOperatorAt hf (fun y => v (p.1, y)) p.2 +
        adjoint (formBracket (WithLp.toLp 2 fun i => B i p)) (v p) := by
  have h4 : deformationPotential (isLocalFrameOn_cylinderFrame hf) 0 p =
      halfField hf sliceSymbol p.2 + sliceField hf p.2 := by
    rw [sliceField, add_sub_cancel]
    refine ContinuousLinearMap.ext fun a => ?_
    rw [deformationPotential_cylinderFrame hf, deformationPotential_cylinderFrame hf]
  have h0 : deformationSymbol 0 = ContinuousLinearMap.id ℝ FormSpace :=
    ContinuousLinearMap.ext deformationSymbol_zero
  have h1 : ∀ k : Fin 3, adjoint (deformationSymbol k.succ) = -sliceSymbol k := adjoint_sliceSymbol
  have h2 : adjoint (sliceField hf p.2) = sliceField hf p.2 :=
    ((ContinuousLinearMap.eq_adjoint_iff _ _).2 (inner_sliceField hf p.2)).symm
  have h3 : ∀ a, (∑ k, frameDivergence (isLocalFrameOn_cylinderFrame hf) k p •
      adjoint (deformationSymbol k)) a =
        -halfField hf sliceSymbol p.2 a - halfField hf sliceSymbol p.2 a := fun a => by
    simp only [halfField, FunLike.coe_sum, Finset.sum_apply, smul_apply]
    rw [Fin.sum_univ_succ]
    simp only [frameDivergence_cylinderFrame hf, Fin.cases_zero, Fin.cases_succ, h1, neg_apply,
      ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, zero_smul, zero_add]
    exact Finset.sum_congr rfl fun k _ => by module
  rw [deformationAdjointAt, deformationPotential_eq, h4, Fin.sum_univ_succ, h0,
    frameDeriv_cylinderFrame_zero hv, show adjoint (ContinuousLinearMap.id ℝ FormSpace) =
      ContinuousLinearMap.id ℝ FormSpace from ContinuousLinearMap.adjoint_id]
  simp only [h1, frameDeriv_cylinderFrame_succ hv, map_add, h2, adjoint_halfField hf,
    sliceOperatorAt, add_apply, sub_apply, neg_apply, neg_neg, ContinuousLinearMap.id_apply, h3]
  abel

namespace IsProductEnd

variable (h : IsProductEnd G f e τ R j)
include h

/-- **The deformation operator on the end.** -/
theorem formTurn_deformationAt (hp : 0 < p.1) (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) :
    formTurn (valueTurn (R p.2)) (deformationAt he A w (j p)) =
      deriv (fun t => formTurn (R p.2) (w (j (t, p.2)))) p.1 +
        sliceOperatorAt hf (fun y => formTurn (R y) (w (j (p.1, y)))) p.2 +
        formBracket (formTurn (R p.2) (WithLp.toLp 2 fun i => A i (j p)))
          (formTurn (R p.2) (w (j p))) := by
  rw [deformationAt_eq (hw.mdifferentiableAt (by simp)), h.formTurn_deformation hf he hp A hw,
    sliceOperatorAt, add_apply]
  abel

omit [BoundarylessManifold J N] [CompactSpace N] [T2Space N] in
/-- The formal adjoint on the end, in the turned frame. -/
theorem deformationAdjointAt_comp (hp : 0 < p.1) (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) :
    deformationAdjointAt (h.isLocalFrameOn hf) (fun i p => A i (j p)) (fun p => w (j p)) p =
      deformationAdjointAt he A w (j p) := by
  have h1 (k : Fin 4) : frameDivergence (h.isLocalFrameOn hf) k p = frameDivergence he k (j p) := by
    simp only [frameDivergence, h.structureFunction_eq hf he hp]
  have h2 : deformationPotential (h.isLocalFrameOn hf) (fun i p => A i (j p)) p =
      deformationPotential he A (j p) := by
    refine ContinuousLinearMap.ext fun a => ?_
    ext i : 1
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [deformationPotential_apply_zero, h1]
    · simp only [deformationPotential_apply_succ, h.structureFunction_eq hf he hp]
  simp only [deformationAdjointAt, h1, h2,
    h.frameDeriv_comp hp (hw.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))]

/-- **The formal adjoint on the end.** -/
theorem formTurn_deformationAdjointAt (hp : 0 < p.1) (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) :
    formTurn (R p.2) (deformationAdjointAt he A w (j p)) =
      -deriv (fun t => formTurn (valueTurn (R p.2)) (w (j (t, p.2)))) p.1 +
        sliceOperatorAt hf (fun y => formTurn (valueTurn (R y)) (w (j (p.1, y)))) p.2 +
        adjoint (formBracket (formTurn (R p.2) (WithLp.toLp 2 fun i => A i (j p))))
          (formTurn (valueTurn (R p.2)) (w (j p))) := by
  have hM : ∀ p, frameMatrix (h.isLocalFrameOn hf) (cylinderFrame f) p = R p.2 := fun p =>
    frameMatrix_eq _ fun i => cylinderFrame_eq_sum h.turn_mem i p
  have hwj : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, FormSpace) ∞ (fun p => w (j p)) p :=
    hw.contMDiffAt.comp p (h.contMDiffAt hp)
  have hwv := contMDiffAt_turned (S := fun p => valueTurn (R p.2)) (contMDiffAt_valueTurn fun i k =>
    ((h.contMDiff_turn i k).comp contMDiff_snd).contMDiffAt) hwj
  have h1 := deformationAdjointAt_formIn (he := h.isLocalFrameOn hf)
    (hf := isLocalFrameOn_cylinderFrame hf) (A := fun i p => A i (j p)) (x := p)
    (fun q => by rw [hM]; exact h.turn_mem q.2) hwj
  simp only [hM, h.deformationAdjointAt_comp hf hp hw (he := he)] at h1
  rw [← h1, deformationAdjointAt_cylinderFrame hf _ (hwv.mdifferentiableAt (by simp))]
  have h2 : (WithLp.toLp 2 fun i => formIn (h.isLocalFrameOn hf) (cylinderFrame f)
      (fun i p => A i (j p)) i p : FormSpace) =
        formTurn (R p.2) (WithLp.toLp 2 fun i => A i (j p)) := by
    ext i : 1
    simp only [formIn, hM]
    rfl
  rw [h2]

end IsProductEnd

end FurtherProofs.PropertyP
