/-
Bifold connections on one bundle form an affine space over the 1-forms of the adjoint bundle.
-/
import Canon.InstantonFloer.Webs.BifoldConnection

/-!
# Connections as an affine space

The inhomogeneous law of a connection under changes of charts and frames differs from the law of a
1-form by the term in the derivative of the change of frames, so two connections differ by a 1-form
and a connection plus a 1-form is a connection.

## Main results

* `GaugeAnalysis.isOneForm_sub`: two connections differ by a 1-form.
* `GaugeAnalysis.isConnection_add`: a connection plus a 1-form is a connection.
* `GaugeAnalysis.isConnection_add_iff`: over a connection, the connections are exactly the translates
  by 1-forms.
-/

open scoped Manifold ContDiff
open Set InstantonWeb

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}

/-- Two connections on one bundle differ by a 1-form with values in the adjoint bundle. -/
theorem isOneForm_sub {B B' : FrameOneForm A} (h : P.IsConnection B) (h' : P.IsConnection B') :
    P.IsOneForm (B - B') := by
  refine ⟨fun i μ => (h.1 i μ).sub (h'.1 i μ), fun i x hx => ?_, fun i x μ => ?_,
    fun i j U ψ hl r hr hf μ => ?_⟩
  · simp [h.2.1 i x hx, h'.2.1 i x hx]
  · show star (B i x μ - B' i x μ) = -(B i x μ - B' i x μ)
    refine (star_sub (R := End3) _ _).trans ?_
    rw [h.2.2.1, h'.2.2.1]
    abel
  · have e := h.2.2.2 i j U ψ hl r hr hf μ
    have e' := h'.2.2.2 i j U ψ hl r hr hf μ
    simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib, sub_mul, mul_sub, e, e']
    abel

/-- A connection plus a 1-form with values in the adjoint bundle is a connection. -/
theorem isConnection_add {B a : FrameOneForm A} (h : P.IsConnection B) (ha : P.IsOneForm a) :
    P.IsConnection (B + a) := by
  refine ⟨fun i μ => (h.1 i μ).add (ha.1 i μ), fun i x hx => ?_, fun i x μ => ?_,
    fun i j U ψ hl r hr hf μ => ?_⟩
  · simp [h.2.1 i x hx, ha.2.1 i x hx]
  · show star (B i x μ + a i x μ) = -(B i x μ + a i x μ)
    refine (star_add (R := End3) _ _).trans ?_
    rw [h.2.2.1, ha.2.2.1]
    abel
  · have e := h.2.2.2 i j U ψ hl r hr hf μ
    have e' := ha.2.2.2 i j U ψ hl r hr hf μ
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, add_mul, mul_add, e, e']
    abel

/-- Over a connection, the connections are exactly its translates by 1-forms: a translate by a
form that breaks the change of charts or frames of 1-forms is not a connection. -/
theorem isConnection_add_iff {B a : FrameOneForm A} (h : P.IsConnection B) :
    P.IsConnection (B + a) ↔ P.IsOneForm a :=
  ⟨fun h' => by simpa using isOneForm_sub h' h, isConnection_add h⟩

end GaugeAnalysis

end
