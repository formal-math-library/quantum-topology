/-
The argument of a function with simple zeros along a line grows when the disc is turned.
-/
import Canon.Lemmas.Knot.TubeUnique

/-!
# Turning the disc near simple zeros

A smooth complex function of a point of the line and a point of the plane that vanishes on the
line, with a derivative across it that keeps the orientation of the plane, has an argument that
grows when the plane is turned about the line, near the line.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_forall_turn_pos`
-/

open Set Filter Metric
open scoped Topology ComplexConjugate ContDiff

namespace FurtherTheorems.ZeroSurgery

/-- A real linear map of the plane turns a vector at a speed given by its determinant. -/
theorem im_conj_map_mul_map (D : ℂ →L[ℝ] ℂ) (w : ℂ) :
    (conj (D w) * D (Complex.I * w)).im = ‖w‖ ^ 2 * (conj (D 1) * D Complex.I).im := by
  have h1 : D w = w.re • D 1 + w.im • D Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have h2 : D (Complex.I * w) = w.re • D Complex.I - w.im • D 1 := by
    rw [← map_smul, ← map_smul, ← map_sub]
    congr 1
    apply Complex.ext <;> simp
  rw [h1, h2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.real_smul, map_add, map_mul, Complex.conj_ofReal, Complex.mul_im,
    Complex.add_im, Complex.add_re, Complex.sub_im, Complex.sub_re, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **Near a simple zero the argument grows when the disc is turned.** -/
theorem eventually_turn_pos {h : ℝ × ℂ → ℂ} {t₀ : ℝ} (hh : ContDiffAt ℝ 1 h (t₀, 0))
    (h0 : ∀ t, h (t, 0) = 0)
    (hpos : 0 < (conj (fderiv ℝ h (t₀, 0) (0, 1)) * fderiv ℝ h (t₀, 0) (0, Complex.I)).im) :
    ∀ᶠ q in 𝓝 (t₀, (0 : ℂ)), q.2 ≠ 0 → 0 < (conj (h q) * fderiv ℝ h q (0, Complex.I * q.2)).im := by
  set A := fderiv ℝ h (t₀, 0) with hA
  set D : ℂ →L[ℝ] ℂ := A.comp (ContinuousLinearMap.inr ℝ ℝ ℂ) with hD
  set d := (conj (D 1) * D Complex.I).im with hd
  have hd0 : 0 < d := hpos
  obtain ⟨ε, hε, hεd⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (2 * ‖D‖ + ε) < d := by
    have hc : ContinuousAt (fun ε : ℝ => ε * (2 * ‖D‖ + ε)) 0 := by fun_prop
    have := (hc.eventually_lt continuousAt_const (by simpa using hd0)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨ε, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ε, h2, h1⟩
  have hstrict := (hh.hasStrictFDerivAt (by simp)).isLittleO.def hε
  have ht : Tendsto (fun q : ℝ × ℂ => (q, (q.1, (0 : ℂ)))) (𝓝 (t₀, 0)) (𝓝 ((t₀, 0), (t₀, 0))) := by
    have : Continuous fun q : ℝ × ℂ => (q, (q.1, (0 : ℂ))) := by fun_prop
    exact this.tendsto' _ _ rfl
  have hcont : ContinuousAt (fderiv ℝ h) (t₀, 0) :=
    (hh.fderiv_right (m := 0) (by simp)).continuousAt
  filter_upwards [ht.eventually hstrict, hcont (Metric.ball_mem_nhds _ hε)] with q h1 h2 hq
  obtain ⟨t, w⟩ := q
  have hw : 0 < ‖w‖ := norm_pos_iff.2 hq
  have e1 : ‖h (t, w) - D w‖ ≤ ε * ‖w‖ := by
    have h3 : ((t, w) : ℝ × ℂ) - (t, 0) = (0, w) := by simp
    have h4 : ‖((0 : ℝ), w)‖ = ‖w‖ := by simp [Prod.norm_def]
    have h5 : fderiv ℝ h (t₀, 0) (0, w) = D w := rfl
    simpa only [h0, sub_zero, h3, h4, h5] using h1
  have e2 : ‖fderiv ℝ h (t, w) (0, Complex.I * w) - D (Complex.I * w)‖ ≤ ε * ‖w‖ := by
    have h3 : ‖fderiv ℝ h (t, w) - A‖ ≤ ε := (mem_ball_iff_norm.1 h2).le
    have h4 : ‖((0 : ℝ), Complex.I * w)‖ = ‖w‖ := by simp [Prod.norm_def]
    calc _ = ‖(fderiv ℝ h (t, w) - A) (0, Complex.I * w)‖ := rfl
      _ ≤ ‖fderiv ℝ h (t, w) - A‖ * ‖((0 : ℝ), Complex.I * w)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε * ‖w‖ := by rw [h4]; gcongr
  set a := h (t, w) - D w with ha
  set b := fderiv ℝ h (t, w) (0, Complex.I * w) - D (Complex.I * w) with hb
  have hkey : conj (h (t, w)) * fderiv ℝ h (t, w) (0, Complex.I * w) =
      conj (D w) * D (Complex.I * w) +
        (conj a * D (Complex.I * w) + conj (D w) * b + conj a * b) := by
    rw [ha, hb, map_sub]
    ring
  have hDw : ‖D w‖ ≤ ‖D‖ * ‖w‖ := D.le_opNorm w
  have hDi : ‖D (Complex.I * w)‖ ≤ ‖D‖ * ‖w‖ := by
    simpa using D.le_opNorm (Complex.I * w)
  have herr : ‖conj a * D (Complex.I * w) + conj (D w) * b + conj a * b‖ ≤
      ε * (2 * ‖D‖ + ε) * ‖w‖ ^ 2 := by
    have hE : 0 ≤ ε * ‖w‖ := by positivity
    calc _ ≤ ‖conj a * D (Complex.I * w)‖ + ‖conj (D w) * b‖ + ‖conj a * b‖ := norm_add₃_le
      _ = ‖a‖ * ‖D (Complex.I * w)‖ + ‖D w‖ * ‖b‖ + ‖a‖ * ‖b‖ := by
        simp only [norm_mul, Complex.norm_conj]
      _ ≤ (ε * ‖w‖) * (‖D‖ * ‖w‖) + (‖D‖ * ‖w‖) * (ε * ‖w‖) + (ε * ‖w‖) * (ε * ‖w‖) := by
        gcongr
      _ = _ := by ring
  rw [hkey, Complex.add_im, im_conj_map_mul_map D w]
  have h5 := (Complex.abs_im_le_norm _).trans herr
  have h6 := (abs_le.1 h5).1
  have h7 : ε * (2 * ‖D‖ + ε) * ‖w‖ ^ 2 < ‖w‖ ^ 2 * d := by
    rw [mul_comm (‖w‖ ^ 2)]
    gcongr
  linarith

/-- **Near a line of simple zeros the argument grows when the disc is turned**, uniformly along
the line if the function is periodic. -/
theorem exists_forall_turn_pos {h : ℝ × ℂ → ℂ} (hh : ContDiff ℝ 1 h) (h0 : ∀ t, h (t, 0) = 0)
    (hper : ∀ t w, h (t + 2 * Real.pi, w) = h (t, w))
    (hpos : ∀ t, 0 < (conj (fderiv ℝ h (t, 0) (0, 1)) * fderiv ℝ h (t, 0) (0, Complex.I)).im) :
    ∃ c : ℝ, 0 < c ∧ ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ < c →
      0 < (conj (h (t, w)) * fderiv ℝ h (t, w) (0, Complex.I * w)).im := by
  let P : ℝ × ℂ → Prop := fun q =>
    q.2 ≠ 0 → 0 < (conj (h q) * fderiv ℝ h q (0, Complex.I * q.2)).im
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), P (t, w) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have := eventually_turn_pos hh.contDiffAt h0 (hpos t)
    have hs : Tendsto (fun q : ℂ × ℝ => (q.2, q.1)) (𝓝 (0, t)) (𝓝 (t, 0)) :=
      (continuous_swap (X := ℂ) (Y := ℝ)).tendsto' _ _ rfl
    exact hs.eventually this
  obtain ⟨c, hc, hP⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨c, hc, fun t w hw hwc => ?_⟩
  obtain ⟨t₀, ht₀, k, rfl⟩ := Knot.Tube.exists_mem_Icc_add_int_mul t
  have hperk : ∀ q : ℝ × ℂ, h (q + (k * (2 * Real.pi), 0)) = h q := fun ⟨u, v⟩ => by
    have hp : Function.Periodic (fun u => h (u, v)) (2 * Real.pi) := fun u => hper u v
    rw [Prod.mk_add_mk, add_zero]
    exact hp.int_mul k u
  have hq : ((t₀ + k * (2 * Real.pi), w) : ℝ × ℂ) = (t₀, w) + (k * (2 * Real.pi), 0) := by simp
  have hd : fderiv ℝ h ((t₀, w) + (k * (2 * Real.pi), 0)) = fderiv ℝ h (t₀, w) := by
    rw [← fderiv_comp_add_right, show (fun q => h (q + (k * (2 * Real.pi), 0))) = h from
      funext hperk]
  rw [hq, hd, hperk]
  exact hP (by simpa using hwc) t₀ ht₀ hw

end FurtherTheorems.ZeroSurgery
