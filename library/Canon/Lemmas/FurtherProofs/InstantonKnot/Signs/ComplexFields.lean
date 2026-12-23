/-
Complex structures on the fibres of a bundle over a closed manifold.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.CompletionCongr
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Symbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Operator

/-!
# Complex structures over a closed manifold

A field of complex structures on the fibres of a bundle over a closed manifold acts on the smooth
sections, and on the square integrable ones.  If it commutes with the symbol of an operator of first
order, this operator is complex linear after a change of its terms of order zero.

## Main definitions

* `FurtherProofs.InstantonKnot.formI V`: the complex structure of functions and one-forms.
* `FurtherProofs.InstantonKnot.IsComplexField F β Y`: fields which commute with the symbol `β`.
* `FurtherProofs.InstantonKnot.IsComplexField.sections`,
  `FurtherProofs.InstantonKnot.IsComplexField.term`: the complex structures of the sections.
* `FurtherProofs.InstantonKnot.IsComplexField.IsLinearTerm`: terms with which the operator is
  complex linear.
-/

open scoped Manifold ContDiff RealInnerProductSpace NNReal BoundedContinuousFunction
open Set Manifold MeasureTheory UniformSpace WithLp
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Forms

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (V) in
/-- The complex structure of a function and a one-form: right multiplication by the first unit. -/
def formI : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V) →ₗᵢ[ℝ]
    WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V) where
  toFun p := toLp 2 (p.snd 0, toLp 2 ![-p.fst, p.snd 2, -p.snd 1])
  map_add' p q := by
    refine ofLp_injective 2 (Prod.ext rfl (PiLp.ext fun i => ?_))
    match i with
    | 0 => exact neg_add _ _
    | 1 => rfl
    | 2 => exact neg_add _ _
  map_smul' c p := by
    refine ofLp_injective 2 (Prod.ext rfl (PiLp.ext fun i => ?_))
    match i with
    | 0 => exact (smul_neg c _).symm
    | 1 => rfl
    | 2 => exact (smul_neg c _).symm
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three]
    show ‖p.snd 0‖ ^ 2 + (‖-p.fst‖ ^ 2 + ‖p.snd 2‖ ^ 2 + ‖-p.snd 1‖ ^ 2) = _
    rw [norm_neg, norm_neg]
    ring

theorem formI_formI (p : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) : formI V (formI V p) = -p := by
  refine ofLp_injective 2 (Prod.ext rfl (PiLp.ext fun i => ?_))
  match i with
  | 0 | 1 | 2 => rfl

theorem formI_hessianMap (i : Fin 3) (p : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) :
    formI V (hessianMap i p) = hessianMap i (formI V p) := by
  refine ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun j => ?_))
  · show (hessianMap i p).snd 0 = (formI V p).snd i
    rw [hessianMap_snd]
    match i with
    | 0 | 1 | 2 => rfl
  · show (formI V (hessianMap i p)).snd j = (hessianMap i (formI V p)).snd j
    rw [hessianMap_snd]
    match i, j with
    | 0, 1 => exact (neg_neg _).symm
    | 0, 2 => exact neg_neg _
    | 0, 0 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => rfl

end Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V} {Y : N → V →L[ℝ] V}

/-- A smooth field `Y` of complex structures on the fibres of `F` which commute with the symbol
`β`. -/
structure IsComplexField (F : MetricBundle T V) (β : Fin n → V →L[ℝ] V) (Y : N → V →L[ℝ] V) :
    Prop where
  isSmooth {u : N → V} (hu : F.IsSmooth u) : F.IsSmooth fun x => Y x (u x)
  apply_apply (x : N) (p : V) : Y x (Y x p) = -p
  norm_apply (x : N) (p : V) : ‖Y x p‖ = ‖p‖
  symbol_apply (i : Fin n) (x : N) (p : V) : Y x (β i p) = β i (Y x p)

namespace IsComplexField

variable [I.Boundaryless] [T2Space N] [CompactSpace N] [FiniteDimensional ℝ V]
  (hY : IsComplexField F β Y)

/-- The complex structure of the smooth sections. -/
def sections : SmoothSection F ≃ₗᵢ[ℝ] SmoothSection F where
  toFun v := .mk F (fun x => Y x (v x)) (hY.isSmooth v.isSmooth)
  invFun v := .mk F (fun x => Y x ((-v) x)) (hY.isSmooth (-v).isSmooth)
  map_add' v w := DFunLike.ext _ _ fun x => map_add (Y x) (v x) (w x)
  map_smul' c v := DFunLike.ext _ _ fun x => map_smul (Y x) c (v x)
  left_inv v := DFunLike.ext _ _ fun x => (map_neg (Y x) _).trans
    ((congrArg Neg.neg (hY.apply_apply x _)).trans (neg_neg _))
  right_inv v := DFunLike.ext _ _ fun x => (hY.apply_apply x _).trans (neg_neg _)
  norm_map' v := by
    borelize N
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, SmoothSection.inner_def,
      SmoothSection.inner_def]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [real_inner_self_eq_norm_sq]
    exact congrArg (· ^ 2) (hY.norm_apply x (v x))

/-- The complex structure of the square integrable sections. -/
def term : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F) :=
  (completionCongr hY.sections).toContinuousLinearEquiv.toContinuousLinearMap

theorem term_coe (v : SmoothSection F) : hY.term v = (hY.sections v : Completion _) :=
  completionCongr_coe _ _

theorem sections_sections (v : SmoothSection F) : hY.sections (hY.sections v) = -v :=
  DFunLike.ext _ _ fun x => hY.apply_apply x (v x)

theorem term_comp_term : hY.term ∘L hY.term = -.id ℝ (Completion (SmoothSection F)) := by
  refine ContinuousLinearMap.ext fun x => ?_
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih v =>
    show hY.term (hY.term v) = -(v : Completion (SmoothSection F))
    rw [term_coe, term_coe, sections_sections, Completion.coe_neg]

/-- The operator of first order is complex linear if the term `b` is added. -/
def IsLinearTerm (h : IsParallelSymbol F F β)
    (b : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) : Prop :=
  ∀ v : SmoothSection F,
    b (hY.sections v) + h.operator (hY.sections v) = hY.term (b v + h.operator v)

end IsComplexField

end FurtherProofs.InstantonKnot
