import Canon.Lemmas.Links2.Proofs.SurfaceKnot.TwistSpun
import Canon.Lemmas.SurfaceKnot.TwistSpun.Outer

/-!
# The knotted sheet of the twist-spun trefoil

The proof computes the state sum of the twice twist-spun trefoil from an explicit formula for the
part of the surface that is swept out by the knotted part of the arc. This formula is the official
twist spinning of every arc that runs along the long trefoil there, with the coordinates of `ℝ⁴`
exchanged cyclically.

## Main result

* `Published2.Links.TwistSpun.modelCoordinates_twistSpun`: the comparison.
-/

open Real Set SurfaceKnot

noncomputable section

namespace Published2.Links.TwistSpun

open SurfaceKnot.TwistSpun

/-- **The knotted sheet.** Let the arc `γ` run along the long trefoil in the ball over the middle
third of `[0, π]`. The official spinning map with two twists takes the point of the sphere with the
parameters `φ` and `t`, for `|t| < 64 / 9`, to the point that the proofs give for these parameters,
after the cyclic exchange of three coordinates of `ℝ⁴`, which preserves the orientation. -/
theorem modelCoordinates_twistSpun {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ v ∈ window, γ v = twistCentre + trefoilArc (windowParam v)) {q : ℝ × ℝ}
    (hq : |q.2| < 64 / 9) :
    modelCoordinates (Spinning.twistSpun 2 γ (sheetPoint q)) = sheetValue q := by
  obtain ⟨φ, t⟩ := q
  have hw : polarAngle t ∈ window := by
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hq
    simp only at h₁ h₂
    simp only [polarAngle, mem_Ioo]
    constructor <;> nlinarith [pi_pos]
  have hI : polarAngle t ∈ Ioo 0 π :=
    ⟨by linarith [hw.1, pi_pos], by linarith [hw.2, pi_pos]⟩
  have hspun : Spinning.twistSpun 2 γ (sheetPoint (φ, t)) = spunPoint γ (φ / 2) (polarAngle t) := by
    obtain ⟨hc, hs⟩ := cos_sin_arg (θ := φ / 2) (sin_pos_of_pos_of_lt_pi hI.1 hI.2)
    rw [← spunPoint_congr γ hc hs, ← spun_eq_twistSpun]
    simp [spun, sheetPoint, spherePoint, arccos_cos hI.1.le hI.2.le]
  have hv : |9 * t / 64| < 1 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64),
      abs_of_pos (by norm_num : (0 : ℝ) < 9), div_lt_one (by norm_num)]
    linarith [show |t| < 64 / 9 from hq]
  have hball : γ (polarAngle t) ∈ Metric.ball twistCentre 1 := by
    rw [hγ _ hw, windowParam_polarAngle, ← ballArc_one]
    exact ballArc_mem_ball (one_pow 2) hv
  rw [hspun, spunPoint, show 2 * (φ / 2) = φ by ring, ballTurn, if_pos hball, hγ _ hw,
    windowParam_polarAngle, modelCoordinates_apply]
  ext i
  fin_cases i <;>
    simp [twistCentre, axisRotation, spinPoint, trefoilArc, sheetValue, spinRadius,
      turnedY, turnedZ, show 64 * (9 * t / 64) / 9 = t by ring] <;>
    ring

end Published2.Links.TwistSpun
