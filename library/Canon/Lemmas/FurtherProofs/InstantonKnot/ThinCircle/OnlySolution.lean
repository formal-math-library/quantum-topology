/-
Connections on a closed four-manifold which are the only solutions off a tube.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Sum

/-!
# The only solution off a tube

The projective plane with a flat tube about a circle of latitude has only one solution of the
equation with the term of the parallel circles, also if a thin tube about the circle is missing.

## Main definition

* `FurtherProofs.InstantonKnot.FlatTube.IsOnlySolution`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {ℓ c ρ : ℝ}

/-- The connection `B` is the only solution of the equation with the term `τ`, also if a tube of
radius at most `r₁` is missing.  It has the charge `π² / 2`, which is the least one for an odd
bundle.  Up to the distance `r₀` from the axis it is flat, its holonomy has the angle `θ`, and gauge
transformations which keep it extend. -/
structure FlatTube.IsOnlySolution (U : FlatTube T ℓ c (-1) ρ) (F : QuaternionBundle T)
    (τ : (M → FormSpace) → M → FormSpace) (B : M → FormSpace) (r₀ r₁ η C θ : ℝ) : Prop
    extends U.IsRigid F τ B r₀ η C where
  equation_eq_zero (x : M) (i : Fin 3) : F.selfDualCurvature B i x + τ B x i.succ = 0
  integral_chargeDensity : ∫ x, F.chargeDensity B x ∂T.volume = Real.pi ^ 2 / 2
  isDetermined {r : ℝ} : 0 < r → r ≤ r₁ → U.IsDetermined F τ B r₀ r
  re_holonomy {v : ℝ × EuclideanSpace ℝ (Fin 3)} :
    ‖v.2‖ ≤ r₀ → (U.holonomy F B (U.map v)).re = Real.cos θ
  exists_extension {σ σ' : ℝ} {w : M → ℍ[ℝ]} : 0 ≤ σ → σ < σ' → σ' ≤ r₀ →
    (∀ v ∈ tubeDomain σ σ', F.IsSmoothAt w (U.map v) ∧ ‖w (U.map v)‖ = 1 ∧
      F.gaugeTransform w B (U.map v) = B (U.map v)) →
    ∃ g ∈ F.gaugeGroup, F.gaugeTransform g B = B ∧ ∀ v ∈ tubeDomain σ σ', g (U.map v) = w (U.map v)

end FurtherProofs.InstantonKnot
