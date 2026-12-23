/-
Degrees of the limits of operators over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndDegrees

/-!
# Degrees of limits over a cylinder

The parity of an operator over a cylinder is the sum of the degrees of its two limits.  The degrees
are zero at complex linear limits, and they do not change if the limits move.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.exists_degree`: **degrees exist**.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {L' : V →L[ℝ] W}

/-- **Degrees of limits** exist: the parity of an operator over the cylinder is the sum of the
degrees of its limits. -/
theorem MetricBundle.exists_degree (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c))
    {A : F'.jets →L[ℝ] F'.jets}
    {A' : Lp W 2 Ψ.frame.cylinder.volume →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume}
    {Y : Ψ.Slice → V' →L[ℝ] V'} {Y' : Ψ.Slice → W →L[ℝ] W}
    (hA : ∀ u, F'.jetValue (A u) =ᵐ[Ψ.frame.cylinder.volume] fun p => Y p.2 (F'.jetValue u p))
    (hA' : ∀ f, A' f =ᵐ[Ψ.frame.cylinder.volume] fun p => Y' p.2 (f p))
    (hAA : A ∘L A = -.id ℝ F'.jets) (hAA' : A' ∘L A' = -.id ℝ _) {𝓛 : Type*} [TopologicalSpace 𝓛]
    {β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} (hβ : Continuous β)
    (hi : ∀ s, (F.lineOperator F' γ L L' (.const ℝ (β s))).IsInvertible) {s₀ : 𝓛}
    (h₀ : F.lineOperator F' γ L L' (.const ℝ (β s₀)) ∘L A =
      A' ∘L F.lineOperator F' γ L L' (.const ℝ (β s₀))) :
    ∃ d : 𝓛 → ZMod 2, IsLocallyConstant d ∧
      (∀ s t, HasParity (F.lineOperators F' γ L L' (β s) (β t)) (d s + d t)) ∧
      ∀ s, F.lineOperator F' γ L L' (.const ℝ (β s)) ∘L A =
        A' ∘L F.lineOperator F' γ L L' (.const ℝ (β s)) → d s = 0 := by
  have hG := isGlueing_lineOperators hF' hi 0
  have hD := exists_isMoving_lineOperators (β₀ := fun _ => β s₀) continuous_const hβ
    fun s => (hG s₀ s₀ s).second
  have h := InstantonKnot.exists_degree hG hD.choose_spec
  exact h.imp fun d hd => ⟨hd.1, hd.2.1, fun s hs => hd.2.2 s (hasParity_of_isAlmostComplex hAA hAA'
    fun _ hK => isAlmostComplex_of_mem_lineOperators hF' hA hA' hAA hAA' h₀ hs hK)⟩

end FurtherProofs.InstantonKnot
