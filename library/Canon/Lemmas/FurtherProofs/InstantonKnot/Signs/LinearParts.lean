/-
The complex linear part of an operator of first order.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexFields

/-!
# Complex linear parts

A field of complex structures over a closed manifold commutes with the symbol of an operator of
first order.  So the complex linear part of this operator differs from it by a term of order zero.

## Main definition

* `FurtherProofs.InstantonKnot.IsComplexField.linearPart`: the term of the complex linear part.

## Main results

* `FurtherProofs.InstantonKnot.IsComplexField.linearPart_add_operator`: the complex linear part.
* `FurtherProofs.InstantonKnot.IsComplexField.isLinearTerm_linearPart`: it is complex linear.
-/

open scoped Manifold ContDiff
open Manifold MeasureTheory UniformSpace

noncomputable section

namespace FurtherProofs.InstantonKnot.IsComplexField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V}
  {Y : N → V →L[ℝ] V} (hY : IsComplexField F β Y)
  {b₀ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}

/-- The term which belongs to the complex linear part of the operator with the term `b`, if the
operator with the term `b₀` is complex linear. -/
def linearPart (b₀ b : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
    Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F) :=
  (1 / 2 : ℝ) • (b + b₀ - hY.term ∘L (b - b₀) ∘L hY.term)

private theorem term_term (x : Completion (SmoothSection F)) : hY.term (hY.term x) = -x :=
  DFunLike.congr_fun hY.term_comp_term x

private theorem norm_term (x : Completion (SmoothSection F)) : ‖hY.term x‖ = ‖x‖ :=
  LinearIsometryEquiv.norm_map _ x

theorem linearPart_apply (b : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))
    (x : Completion (SmoothSection F)) : hY.linearPart b₀ b x =
      (1 / 2 : ℝ) • (b x + b₀ x - hY.term (b (hY.term x) - b₀ (hY.term x))) := rfl

/-- **The complex linear part** of the operator with the term `b`. -/
theorem linearPart_add_operator {h : IsParallelSymbol F F β} (h₀ : hY.IsLinearTerm h b₀)
    (b : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) (v : SmoothSection F) :
    hY.linearPart b₀ b v + h.operator v = (1 / 2 : ℝ) •
      (b v + h.operator v - hY.term (b (hY.sections v) + h.operator (hY.sections v))) := by
  have h1 := congrArg hY.term (h₀ v)
  rw [hY.term_term, map_add] at h1
  rw [hY.linearPart_apply, hY.term_coe, map_sub, map_add, eq_sub_of_add_eq' h1]
  module

theorem isLinearTerm_linearPart {h : IsParallelSymbol F F β} (h₀ : hY.IsLinearTerm h b₀)
    (b : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
    hY.IsLinearTerm h (hY.linearPart b₀ b) := by
  intro v
  rw [hY.linearPart_add_operator h₀, hY.linearPart_add_operator h₀, hY.sections_sections, map_smul,
    map_sub, hY.term_term, map_neg, Completion.coe_neg, map_neg, Completion.coe_neg, ← neg_add,
    map_neg, sub_neg_eq_add, sub_neg_eq_add, add_comm]

variable {hY} in
theorem IsLinearTerm.sub {h : IsParallelSymbol F F β}
    {b c : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hb : hY.IsLinearTerm h b) (hc : ∀ v : SmoothSection F, c (hY.sections v) = hY.term (c v)) :
    hY.IsLinearTerm h (b - c) := fun v => by
  rw [sub_apply, sub_apply, hc, sub_add_eq_add_sub, sub_add_eq_add_sub, hb v, map_sub]

theorem norm_linearPart_sub_le
    (b b' : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
    ‖hY.linearPart b₀ b - hY.linearPart b₀ b'‖ ≤ ‖b - b'‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (b - b').opNorm_nonneg fun x => ?_
  have h1 : (hY.linearPart b₀ b - hY.linearPart b₀ b') x =
      (1 / 2 : ℝ) • ((b - b') x - hY.term ((b - b') (hY.term x))) := by
    simp only [sub_apply, hY.linearPart_apply, map_sub]
    module
  rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h2 := (norm_sub_le _ (hY.term ((b - b') (hY.term x)))).trans (add_le_add
    ((b - b').le_opNorm x) ((hY.norm_term _).trans_le ((b - b').le_opNorm _)))
  rw [hY.norm_term] at h2
  linarith

end FurtherProofs.InstantonKnot.IsComplexField
