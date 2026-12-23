/-
Signs over the cylinder of an orbifold which multiply when the cylinder is cut.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineCylinder

/-!
# Coherent signs over a cylinder

Signs for the operators over a cylinder with given limits are coherent if they multiply whenever the
cylinder is cut at a late place.

## Main definition

* `FurtherProofs.Orbifold.AreLineSigns γ L L' hF' β σ`
-/

open scoped Topology BoundedContinuousFunction
open Set Filter MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction Multiplies Orients translate)
open MetricFrame.End (laterPieces)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'} {𝓛 : Type*}

/-- The signs `σ s t` of the operators over a cylinder with the limits `β s` and `β t` are
**coherent**: they multiply if the cylinder is cut at a late place. -/
structure AreLineSigns (γ : Fin (n + 1) → V' →L[ℝ] W) (L : V' →L[ℝ] V) (L' : V →L[ℝ] W)
    (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c))
    (β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))
    (σ : 𝓛 → 𝓛 → BorderFunction F'.jets (Lp W 2 Ψ.frame.cylinder.volume)) : Prop where
  isInvertible (s : 𝓛) : (F.lineOperator F' γ L L' (.const ℝ (β s))).IsInvertible
  orients (s t : 𝓛) : Orients (F.lineOperators F' γ L L' (β s) (β t)) (σ s t)
  multiplies (r s t : 𝓛) : ∀ᶠ a : Ioi (0 : ℝ) in atTop,
    Multiplies atTop (laterPieces W hF' a) 1 (F.lineOperators F' γ L L' (β r) (β t)) (σ r t)
      (F.lineOperators F' γ L L' (β r) (β s)) (σ r s) (F.lineOperators F' γ L L' (β s) (β t))
        (σ s t)

end FurtherProofs.Orbifold
