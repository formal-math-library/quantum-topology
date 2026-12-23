/-
Complex structures on the fibres of a bundle over a closed orbifold.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.CompletionCongr
import Canon.Lemmas.FurtherProofs.Orbifold.Framings.FieldTerm

/-!
# Complex structures over a closed orbifold

A field of complex structures on the fibres of a bundle over a closed orbifold acts on the smooth
sections, and on the square integrable ones.  If it commutes with the symbol of an operator of first
order, this operator is complex linear after a change of its terms of order zero.

## Main definitions

* `FurtherProofs.Orbifold.IsComplexField F β Y`: fields which commute with the symbol `β`.
* `FurtherProofs.Orbifold.IsComplexField.sections`,
  `FurtherProofs.Orbifold.IsComplexField.term`: the complex structures of the sections.
* `FurtherProofs.Orbifold.IsComplexField.IsLinearTerm`: terms with which the operator is
  complex linear.
-/

open scoped RealInnerProductSpace
open MeasureTheory UniformSpace
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V}
  {Y : N → V →L[ℝ] V}

/-- A smooth field `Y` of complex structures on the fibres of `F` which commute with the symbol
`β`. -/
structure IsComplexField (F : MetricBundle T V) (β : Fin n → V →L[ℝ] V) (Y : N → V →L[ℝ] V) :
    Prop where
  isSmooth : F.IsSmoothField fun x => (Y x).toLinearMap
  apply_apply (x : N) (p : V) : Y x (Y x p) = -p
  norm_apply (x : N) (p : V) : ‖Y x p‖ = ‖p‖
  symbol_apply (i : Fin n) (x : N) (p : V) : Y x (β i p) = β i (Y x p)

namespace IsComplexField

variable [I.Boundaryless] [CompactSpace N] [FiniteDimensional ℝ V]
  (hY : IsComplexField F β Y)

/-- The complex structure of the smooth sections. -/
def sections : SmoothSection F ≃ₗᵢ[ℝ] SmoothSection F where
  toFun v := .mk F (fun x => Y x (v x)) (hY.isSmooth.isSmooth v.isSmooth)
  invFun v := .mk F (fun x => Y x ((-v) x)) (hY.isSmooth.isSmooth (-v).isSmooth)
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

/-- The operator of first order is complex linear if the term `b` is added. -/
def IsLinearTerm (h : IsParallelSymbol F F β)
    (b : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) : Prop :=
  ∀ v : SmoothSection F,
    b (hY.sections v) + h.operator (hY.sections v) = hY.term (b v + h.operator v)

end IsComplexField

end FurtherProofs.Orbifold
