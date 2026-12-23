/-
A rotation of the normal planes of the disc that turns once more than the standard one.
-/
import Canon.Lemmas.Brouwer.FixedPoint
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Boundary

/-!
# The turned rotation of the normal planes

## Main definitions and results

* `SkeinCount.ToricDisc.turnedRotation`: the rotation that is `i` on the line through
  `(z, 1 - |z|²)`, and the standard one on the boundary.
* `SkeinCount.ToricDisc.exists_eq_zero_turned`: a field in this line that is constant on the
  boundary has a zero.
-/

open Canon.Models.CayleyDisc Manifold Metric Set SkeinsOnBranes
open scoped ContDiff ComplexConjugate

noncomputable section

namespace SkeinCount.ToricDisc

/-- The square of the distance from the boundary: `1 - |z|²`. -/
def depth (p : Surface) : ℂ := 1 - val p * conj (val p)

/-- The coordinate along the line through `(z, 1 - |z|²)`. -/
def turnedForm (p : Surface) : ℂ × ℂ × ℂ →L[ℂ] ℂ :=
  (conj (val p) * (1 + depth p)) • (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (.snd ℂ ℂ (ℂ × ℂ)) +
    depth p • (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (.snd ℂ ℂ (ℂ × ℂ))

/-- The rotation that is `i` on the line through `(z, 1 - |z|²)` and `-i` on another line. -/
def turnedRotation (p : Surface) : ℂ × ℂ × ℂ →L[ℝ] ℂ × ℂ × ℂ :=
  (Complex.I • ((2 : ℂ) • (turnedForm p).smulRight ((0, val p, depth p) : ℂ × ℂ × ℂ) -
    (0 : ℂ × ℂ × ℂ →L[ℂ] ℂ).prod (.snd ℂ ℂ (ℂ × ℂ)))).restrictScalars ℝ

/-- The coordinate along the turned line, in coordinates. -/
theorem turnedForm_apply (p : Surface) (v : ℂ × ℂ × ℂ) :
    turnedForm p v = conj (val p) * (1 + depth p) * v.2.1 + depth p * v.2.2 := rfl

/-- The turned rotation in coordinates. -/
theorem turnedRotation_apply (p : Surface) (v : ℂ × ℂ × ℂ) : turnedRotation p v =
    (0, Complex.I * (2 * (turnedForm p v * val p) - v.2.1),
      Complex.I * (2 * (turnedForm p v * depth p) - v.2.2)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [turnedRotation]

/-- The form is `1` on the vector `(z, 1 - |z|²)`. -/
theorem turnedForm_line (p : Surface) : turnedForm p (0, val p, depth p) = 1 := by
  rw [turnedForm_apply, depth]
  ring

/-- On the turned line the turned rotation is multiplication by `i`. -/
theorem turnedForm_turnedRotation (p : Surface) (v : ℂ × ℂ × ℂ) :
    turnedForm p (turnedRotation p v) = Complex.I * turnedForm p v := by
  have h := turnedForm_line p
  rw [turnedForm_apply] at h
  rw [turnedForm_apply (v := turnedRotation p v), turnedRotation_apply]
  linear_combination 2 * Complex.I * turnedForm p v * h + Complex.I * turnedForm_apply p v

/-- The square of the turned rotation is `-1` on the normal planes. -/
theorem turnedRotation_turnedRotation (p : Surface) (v : ℂ × ℂ × ℂ) :
    turnedRotation p (turnedRotation p v) = (0, -v.2.1, -v.2.2) := by
  rw [turnedRotation_apply, turnedForm_turnedRotation, turnedRotation_apply]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · linear_combination v.2.1 * Complex.I_mul_I
  · linear_combination v.2.2 * Complex.I_mul_I

/-- The turned rotation is injective on the normal planes. -/
theorem turnedRotation_eq_zero_iff {p : Surface} {v : ℂ × ℂ × ℂ} :
    turnedRotation p v = 0 ↔ v.2 = 0 := by
  constructor <;> intro h
  · have h1 := turnedRotation_turnedRotation p v
    rw [h, map_zero] at h1
    exact Prod.ext (neg_eq_zero.1 (congrArg (fun v => v.2.1) h1.symm))
      (neg_eq_zero.1 (congrArg (fun v => v.2.2) h1.symm))
  · rw [turnedRotation_apply, turnedForm_apply, h]
    simp

/-- The turned rotation is complex linear. -/
theorem turnedRotation_smul (p : Surface) (a : ℂ) (v : ℂ × ℂ × ℂ) :
    turnedRotation p (a • v) = a • turnedRotation p v := by
  rw [turnedRotation_apply, turnedRotation_apply, map_smul]
  refine Prod.ext (by simp) (Prod.ext ?_ ?_) <;> simp <;> ring

/-- It turns smooth fields to smooth fields. -/
theorem contMDiff_turnedRotation {w : Surface → ℂ × ℂ × ℂ}
    (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ w) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ fun p => turnedRotation p (w p) := by
  have h : ContDiff ℝ ∞ fun q : ℂ × ℂ × ℂ × ℂ =>
      ((0 : ℂ), Complex.I * (2 * ((conj q.1 * (1 + (1 - q.1 * conj q.1)) * q.2.2.1 +
        (1 - q.1 * conj q.1) * q.2.2.2) * q.1) - q.2.2.1),
      Complex.I * (2 * ((conj q.1 * (1 + (1 - q.1 * conj q.1)) * q.2.2.1 +
        (1 - q.1 * conj q.1) * q.2.2.2) * (1 - q.1 * conj q.1)) - q.2.2.2)) := by
    have h1 : ContDiff ℝ ∞ fun q : ℂ × ℂ × ℂ × ℂ => conj q.1 :=
      Complex.conjCLE.contDiff.comp contDiff_fst
    fun_prop
  exact (h.contMDiff.comp (Disc.contMDiff_val.prodMk_space hw)).congr fun p => by
    rw [turnedRotation_apply, turnedForm_apply]
    rfl

/-- On the boundary it is the standard rotation. -/
theorem turnedRotation_boundary {p : Surface} (hp : ‖val p‖ = 1) :
    turnedRotation p = rotation p := by
  have h : val p * conj (val p) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hp]
    norm_num
  refine ContinuousLinearMap.ext fun v => ?_
  rw [turnedRotation_apply, turnedForm_apply, depth, h, rotation_apply]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · linear_combination 2 * Complex.I * v.2.1 * h
  · ring

/-- A field in the line through `(z, 1 - |z|²)` that is `(2, 0)` on the boundary has a zero. -/
theorem exists_eq_zero_turned {e : Surface → ℂ × ℂ × ℂ} (he : Continuous e)
    (h1 : ∀ p, turnedRotation p (e p) = Complex.I • e p)
    (h2 : ∀ p, ‖val p‖ = 1 → e p = (0, 2, 0)) : ∃ p, e p = 0 := by
  by_contra! h0
  have h3 : ∀ p, e p = turnedForm p (e p) • (0, val p, depth p) := fun p => by
    have h := h1 p
    rw [turnedRotation_apply] at h
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · have h4 : 0 = Complex.I * (e p).1 := congrArg Prod.fst h
      simpa using h4.symm
    · have h4 : Complex.I * (2 * (turnedForm p (e p) * val p) - (e p).2.1) =
          Complex.I * (e p).2.1 := congrArg (fun v => v.2.1) h
      have h5 := mul_left_cancel₀ Complex.I_ne_zero h4
      show (e p).2.1 = turnedForm p (e p) * val p
      linear_combination -h5 / 2
    · have h4 : Complex.I * (2 * (turnedForm p (e p) * depth p) - (e p).2.2) =
          Complex.I * (e p).2.2 := congrArg (fun v => v.2.2) h
      have h5 := mul_left_cancel₀ Complex.I_ne_zero h4
      show (e p).2.2 = turnedForm p (e p) * depth p
      linear_combination -h5 / 2
  have h4 : ∀ p, turnedForm p (e p) ≠ 0 := fun p h => h0 p (by rw [h3, h, zero_smul])
  have hc : Continuous fun p => turnedForm p (e p) := by
    simp only [turnedForm_apply, depth]
    have := continuous_val
    fun_prop
  let f : ℂ → ℂ := fun z => conj (turnedForm (ofPlane z) (e (ofPlane z)))
  have hf : ContinuousOn f (closedBall 0 1) :=
    (Complex.continuous_conj.comp hc).comp_continuousOn continuousOn_ofPlane
  have hf0 : ∀ z, f z ≠ 0 := fun z => (map_ne_zero _).2 (h4 _)
  refine Brouwer.not_exists_retraction (r := fun z => f z / ‖f z‖) ?_ (fun z _ => ?_) fun z hz => ?_
  · exact hf.div (Complex.continuous_ofReal.comp_continuousOn hf.norm) fun z _ =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hf0 z))
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hf0 z))]
  · have h5 : val (ofPlane z) = z := val_ofPlane (mem_closedBall_zero_iff.2 hz.le)
    have h6 : z * conj z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      norm_num
    have h7 : f z = 2 * z := by
      show conj (turnedForm (ofPlane z) (e (ofPlane z))) = _
      rw [h2 _ (h5.symm ▸ hz), turnedForm_apply, depth, h5, h6]
      simp [mul_comm, Complex.conj_ofNat]
    rw [h7, norm_mul, hz]
    simp

end SkeinCount.ToricDisc
