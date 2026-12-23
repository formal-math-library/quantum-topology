import Canon.Lemmas.Gauge.Uhlenbeck.Fold

/-!
# Smooth gauge transformations keep forms smooth

* `Gauge.Uhlenbeck.HasCoulombGauge`: gauge fixing in coordinates.
* `Gauge.Uhlenbeck.contDiff_gaugeAct_of_contDiff`: the transform of a smooth form by a smooth map
  is smooth.
-/

open Set Metric MeasureTheory Filter Module
open scoped ContDiff ENNReal NNReal Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.Uhlenbeck

section Gauge

variable {𝔹 : Type*} [CStarAlgebra 𝔹]

/-- Gauge fixing in coordinates: a smooth form on `ℝ⁴` with values in `𝔤` and small curvature on
the unit ball is carried by a smooth map to `G` to a form which is in Coulomb gauge on the open
ball, with `L²_1` norm bounded by the curvature. -/
def HasCoulombGauge (G : Submonoid 𝔹) (𝔤 : Submodule ℝ 𝔹) : Prop :=
  ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ A : Fin 4 → (Fin 4 → ℝ) → 𝔹, (∀ i, ContDiff ℝ ∞ (A i)) →
    (∀ i x, A i x ∈ 𝔤) → ∫ x in unitBall, density A x < η →
      ∃ u : (Fin 4 → ℝ) → 𝔹, ContDiff ℝ ∞ u ∧ (∀ x, u x ∈ G) ∧
        (∀ x, sqSum x < 1 → div (gaugeAct u A) x = 0) ∧
        ∫ x in {x | sqSum x < 1}, ((∑ i, ‖gaugeAct u A i x‖ ^ 2) +
          ∑ i, ∑ j, ‖pd i (gaugeAct u A j) x‖ ^ 2) ≤ C * ∫ x in unitBall, density A x

variable {u : (Fin 4 → ℝ) → 𝔹} {A : Fin 4 → (Fin 4 → ℝ) → 𝔹}

/-- The transform of a smooth form by a smooth map is smooth. -/
theorem contDiff_gaugeAct_of_contDiff (hu : ContDiff ℝ ∞ u) (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (i : Fin 4) : ContDiff ℝ ∞ (gaugeAct u A i) := by
  have hs : ContDiff ℝ ∞ fun x => star (u x) := (starL' ℝ : 𝔹 ≃L[ℝ] 𝔹).contDiff.comp hu
  exact ((hs.mul (hA i)).mul hu).add
    (hs.mul ((hu.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const))

end Gauge

end Gauge.Uhlenbeck
