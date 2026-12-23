/-
The circle bundle on the torus: the flat connections with constant potentials and their variations.
-/
import Canon.ChernSimons.Classical.PrequantumBundle
import Canon.Lemmas.FurtherTheory.ChernSimons.TorusModuli.Level

/-!
# Connections of the circle bundle on the torus

The flat connections of the circle bundle on the torus with constant potentials vary with their
periods along the two coordinate variations.

## Main results

* `FurtherTheorems.ChernSimonsMomentMap.not_isPullback_half`: two classes.
* `FurtherTheorems.ChernSimonsMomentMap.hasVariation_model`: the variations.
* `FurtherTheorems.ChernSimonsMomentMap.isNondegenerateForm_levelForm`: the form of the level one.
-/

open Bundle Set ChernSimons ChernSimons.CircleTorus
open FurtherTheory.ChernSimons.TorusModuli
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.ChernSimonsMomentMap

attribute [local instance] torusAction

/-- The form of the square of the first Chern class is nondegenerate. -/
theorem isNondegenerateForm_levelForm : IsNondegenerateForm CircleLevel.levelForm := fun x h => by
  have e := h x
  rw [CircleLevel.levelForm_apply] at e
  have hx : CircleLevel.levelCoord x = 0 := by
    have : (1 / (4 * Real.pi ^ 2) : ℝ) ≠ 0 := by positivity
    simpa [this, Real.pi_ne_zero] using e
  rw [CircleLevel.eq_levelCoord_smul x, hx, zero_smul]

/-- The product connection is not gauge equivalent to the translate with the periods `(1/2, 0)`. -/
theorem not_isPullback_half (φ : torusBundle.Gauge) :
    ¬ torusBundle.IsPullback φ (model ((1 / 2 : ℝ) • axis 0)) (model 0) := fun hφ => by
  have h := proj_periods_of_isPullback hφ
  rw [periods_model, periods_model] at h
  obtain ⟨n, hn⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 h 0
  have h2 : (2 * n : ℝ) = -1 := by
    rw [← hn]
    simp [axis]
  have h3 : 2 * n = -1 := by exact_mod_cast h2
  omega

/-- The translates by constant forms vary with their periods along the coordinate variations. -/
theorem hasVariation_model (p x : Plane) :
    torusBundle.HasVariation model p x (x 0 • axisVariation 0 + x 1 • axisVariation 1) := by
  have hd : ∀ j, HasDerivAt (fun t : ℝ => (p + t • x) j) (x j) 0 := fun j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (x j)).const_add (p j)
  have h := SurfaceBundle.hasVariation_affineSquare_comp flatConnection (axisVariation 0)
    (axisVariation 1) ((hd 0).prodMk (hd 1))
  intro q u
  have h' := h q u
  simp only [zero_add, smul_eq_mul, mul_one] at h'
  exact h'

/-- The form `-2 ∫ ⟨a ∧ b⟩` of the level one on these variations. -/
theorem atiyahBottForm_model {w : torusBundle.Variation →ₗ[ℝ] torusBundle.Variation →ₗ[ℝ] ℝ}
    (hw : IsAtiyahBottForm torusBundle CircleLevel.levelForm w) (x y : Plane) :
    w (x 0 • axisVariation 0 + x 1 • axisVariation 1)
      (y 0 • axisVariation 0 + y 1 • axisVariation 1) = -2 * (x 0 * y 1 - x 1 * y 0) := by
  obtain ⟨h01, h10⟩ := apply_axisVariation (one_smul ℝ CircleLevel.levelForm).symm hw
  have hw' : IsAtiyahBottForm torusBundle CircleLevel.levelForm (- -w) := (neg_neg w).symm ▸ hw
  have h : ∀ a, w a a = 0 := fun a => by
    have e : -w a a = - -w a a := hw'.apply_swap a a
    linarith
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h, h01, h10]
  ring

end FurtherTheorems.ChernSimonsMomentMap
