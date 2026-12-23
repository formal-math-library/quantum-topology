/-
Operators on sections that are first-order differential operators in charts.
-/
import Canon.Lemmas.Analysis.DiracSystem.MollifyingCharts
import Canon.Published3.Analysis.FirstOrderOperator

/-!
# First-order operators in charts

In the proofs a linear map between two spaces of sections is required to be a first-order operator
with smooth coefficients in finitely many charts and to have a formal adjoint. The operators in the
charts are the official first-order operators.

* `Published3.Links.ChartOperator.isOperator_iff`
-/

open scoped RealInnerProductSpace ContDiff

namespace Published3.Links.ChartOperator

open DiracSystem

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  {μ : MeasureTheory.Measure V} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {S S' : Type*} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {κ ι : Type*} [Fintype κ] [Fintype ι] {emb : S →ₗ[ℝ] H}
  {emb' : S' →ₗ[ℝ] H'}

/-- A linear map `D` between two spaces of sections is an operator with the coefficients `a` and `b`
and the formal adjoint `T` if and only if, with the same cut-offs and smooth coefficients, its
readings are the official first-order operators, on sections and on fields with compact support, and
`⟪D p, q⟫ = ⟪p, T q⟫`. -/
theorem isOperator_iff (X : MollifyingCharts F κ μ emb) (Y : MollifyingCharts F κ μ emb')
    (v : ι → V) (D : S →ₗ[ℝ] S') (T : S' →ₗ[ℝ] S) (a : κ → ι → V → F →L[ℝ] F)
    (b : κ → V → F →L[ℝ] F) :
    X.IsOperator Y v D T a b ↔ Y.cutoff = X.cutoff ∧
      (∀ c, (∀ i, ContDiff ℝ ∞ (a c i)) ∧ ContDiff ℝ ∞ (b c) ∧
        (∀ p, Y.read c (D p) = firstOrderOperator v (a c) (b c) (X.read c p)) ∧
        ∀ w : V → F, ContDiff ℝ ∞ w → HasCompactSupport w →
          emb' (D (X.glue c w)) = emb' (Y.glue c (firstOrderOperator v (a c) (b c) w))) ∧
      ∀ p q, ⟪emb' (D p), emb' q⟫ = ⟪emb p, emb (T q)⟫ :=
  ⟨fun h => ⟨h.cutoff_eq, fun c => ⟨h.contDiff_symbol c, h.contDiff_zeroOrder c,
    fun p => funext (h.read_apply c p), h.apply_glue c⟩, h.inner_apply⟩,
    fun ⟨h₁, h, h₂⟩ => ⟨h₁, fun c => (h c).1, fun c => (h c).2.1,
      fun c p => congrFun ((h c).2.2.1 p), fun c => (h c).2.2.2, h₂⟩⟩

end Published3.Links.ChartOperator
