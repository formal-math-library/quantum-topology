/-
Connections on a closed four-manifold which are determined by their equation and flat in a tube.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Between
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Volume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.FlatTube

/-!
# Rigid connections which are flat in a tube

When a four-manifold is joined to another one along a thin tube about a circle, a solution on the
result is compared with one on the closed manifold.  This needs a connection there which every
approximate solution is near to, up to gauge transformations, and which is flat in the tube.

## Main definitions

* `FurtherProofs.InstantonKnot.FlatTube.IsRigid`: such connections.
* `FurtherProofs.InstantonKnot.FlatTube.IsShellBound`: bounds for the curvature on a shell about
  the axis by functions of the position along the axis.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.FlatTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {ℓ c σ ρ : ℝ}
  (U : FlatTube T ℓ c σ ρ) (F : QuaternionBundle T)

/-- On the shell between the distances `r` and `16 * r` from the axis the curvature of `A`, measured
in the scale `r`, is bounded by the function `φ` of the position along the axis. -/
structure IsShellBound (A : M → FormSpace) (r : ℝ) (φ : ℝ → ℝ) : Prop where
  continuous : Continuous φ
  norm_curvature_le {v : ℝ × EuclideanSpace ℝ (Fin 3)} (h : r < ‖v.2‖) (h' : ‖v.2‖ < 16 * r)
    (i j : Fin 4) : (c * r) ^ 2 * ‖F.curvature A i j (U.map v)‖ ≤ φ v.1

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- With the term `τ` of the equation of anti-self-duality every approximate solution is near `B`,
up to gauge transformations.  The constants are `η` and `C`.  The connection `B` is flat and there
is no term up to the distance `r` from the axis. -/
structure IsRigid (τ : (M → FormSpace) → M → FormSpace) (B : M → FormSpace) (r η C : ℝ) : Prop where
  isConnection : F.IsConnection B
  curvature_eq_zero {x : M} (hx : x ∈ U.core r) (i j : Fin 4) : F.curvature B i j x = 0
  isSmooth_term {A : M → FormSpace} (hA : F.IsConnection A) : F.values.IsSmooth (τ A)
  term_apply_zero {A : M → FormSpace} (hA : F.IsConnection A) (x : M) : τ A x 0 = 0
  term_eq_zero {A : M → FormSpace} (hA : F.IsConnection A) {x : M} (hx : x ∈ U.core r) : τ A x = 0
  term_congr {A A' : M → FormSpace} (h : ∀ x ∉ U.core r, A x = A' x) : τ A = τ A'
  integral_norm_term_sq_le {A : M → FormSpace} (hA : F.IsConnection A) :
    ∫ x, ‖τ A x‖ ^ 2 ∂T.volume ≤ 1
  integral_chargeDensity_le : ∫ x, F.chargeDensity B x ∂T.volume ≤ Real.pi ^ 2 / 2
  exists_gaugeTransform {A : M → FormSpace} (hA : F.IsConnection A) {ε : ℝ} (hε : ε ≤ η)
    (h : ∫ x, ∑ i : Fin 3, ‖F.selfDualCurvature A i x + τ A x i.succ‖ ^ 2 ∂T.volume ≤ ε) :
    ∃ u ∈ F.gaugeGroup,
      ∫ x, ∑ i, ∑ j, ‖F.curvature (F.gaugeTransform u A) i j x - F.curvature B i j x‖ ^ 2
        ∂T.volume ≤ C * ε ∧
      ∫ x, ‖F.gaugeTransform u A x - B x‖ ^ 4 ∂T.volume ≤ C * ε ^ 2

end FurtherProofs.InstantonKnot.FlatTube
