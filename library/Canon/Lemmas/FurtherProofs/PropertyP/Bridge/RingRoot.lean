/-
Roots of functions on the ring.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HoleRoots
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Ring
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Direction
import Canon.Lemmas.Topology.CircleDegree

/-!
# Roots on the ring

The ring is a circle times a ball, so a function on it without zeros is a square, or a square times
the first coordinate.

## Main result

* `FurtherProofs.PropertyP.exists_ring_root`
-/

open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Roots on the ring**: a function without zeros is a square times a power of the first
coordinate. -/
theorem exists_ring_root {f : ℂ × ℂ → ℂ} (hf : ContinuousOn f (ring 3))
    (h0 : ∀ q ∈ ring 3, f q ≠ 0) : ∃ (r : ℂ × ℂ → ℂ) (m : ℕ), ContinuousOn r (ring 3) ∧
      ∀ q ∈ ring 3, f q = r q ^ 2 * q.1 ^ m := by
  let P : ℂ → Circle := fun u => Circle.exp (Complex.arg u)
  have hP {u : ℂ} (hu : u ≠ 0) : ContinuousAt P u :=
    (contMDiffAt_exp_arg hu).continuousAt
  have hPu (u : ℂ) : (‖u‖ : ℂ) * (P u : ℂ) = u := by
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have hP1 : ContinuousOn (fun q : ℂ × ℂ => P q.1) (ring 3) := fun q hq =>
    ((hP hq.1).comp continuousAt_fst).continuousWithinAt
  have hP2 : ContinuousOn (fun q : ℂ × ℂ => (P q.1 : ℂ)) (ring 3) :=
    continuous_subtype_val.comp_continuousOn hP1
  -- the homotopy to the circle
  let K : ℝ × ℂ × ℂ → ℂ × ℂ := fun p =>
    ((Real.exp (p.1 * Real.log ‖p.2.1‖) : ℂ) * (P p.2.1 : ℂ), p.1 * p.2.2)
  have hK : ContinuousOn K (Icc 0 1 ×ˢ ring 3) :=
    ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_fst.mul
      ((continuous_fst.comp continuous_snd).continuousOn.norm.log
        fun p hp => norm_ne_zero_iff.2 hp.2.1)).rexp).mul
      (hP2.comp continuousOn_snd fun p hp => hp.2)).prodMk (by fun_prop)
  have hKr : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ ring 3, K p ∈ ring 3 := fun p hp => by
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (Circle.coe_ne_zero _), ?_⟩
    have h1 : Real.log ‖(K p).1‖ = p.1 * Real.log ‖p.2.1‖ := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
        Real.log_exp]
    have h2 : ‖(K p).2‖ = p.1 * ‖p.2.2‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.1.1]
    rw [h1, h2, mul_pow, mul_pow, ← mul_add]
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hp.1.1 hp.1.2)).trans_lt hp.2.2
  have hC (z : Circle) : ((z : ℂ), (0 : ℂ)) ∈ ring 3 := by
    refine ⟨z.coe_ne_zero, ?_⟩
    rw [Circle.norm_coe, Real.log_one]
    norm_num
  have h1 : IsSquareTimes (ring 3) (fun q => f (P q.1, 0)) f := by
    obtain ⟨s, hs, h⟩ := IsSquareTimes.of_homotopy (K := fun p => f (K p)) (hf.comp hK hKr)
      fun t ht q hq => h0 _ (hKr (t, q) ⟨ht, hq⟩)
    refine ⟨s, hs, fun q hq => ⟨(h q hq).1, ?_⟩⟩
    have h2 := (h q hq).2
    simpa only [K, one_mul, zero_mul, Real.exp_zero, Complex.ofReal_one, Complex.ofReal_zero,
      Real.exp_log (norm_pos_iff.2 hq.1), hPu] using h2
  -- the function on the circle
  have hg : Continuous fun z : Circle => f (z, 0) := hf.comp_continuous (by fun_prop) hC
  let F : C(Circle, Circle) := ⟨fun z => P (f (z, 0)), continuous_iff_continuousAt.2 fun z =>
    (hP (h0 _ (hC z))).comp (f := fun z : Circle => f (z, 0)) hg.continuousAt⟩
  obtain ⟨j, m, hm⟩ : ∃ (j : ℤ) (m : ℕ), Circle.degree F = 2 * j + m := by
    obtain ⟨j, h | h⟩ := Int.even_or_odd' (Circle.degree F)
    · exact ⟨j, 0, by simpa using h⟩
    · exact ⟨j, 1, by simpa using h⟩
  obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero
    ((Circle.degree_zpow_mul_zpow F (ContinuousMap.id Circle) 1 (-(2 * j + m))).trans
      (by rw [Circle.degree_id, hm]; ring))
  have h2 : IsSquareTimes (ring 3) (fun q => (P q.1 : ℂ) ^ m) fun q => (F (P q.1) : ℂ) := by
    refine ⟨fun q => (Circle.exp (φ (P q.1) / 2) * P q.1 ^ j : Circle),
      (continuous_subtype_val.comp ((Circle.exp.continuous.comp (φ.continuous.div_const 2)).mul
        (continuous_zpow j))).comp_continuousOn hP1, fun q _ => ⟨Circle.coe_ne_zero _, ?_⟩⟩
    have h3 : F (P q.1) ^ (1 : ℤ) * P q.1 ^ (-(2 * j + m)) = Circle.exp (φ (P q.1)) := hφ _
    rw [zpow_one, zpow_neg, mul_inv_eq_iff_eq_mul] at h3
    show (F (P q.1) : ℂ) = ((Circle.exp (φ (P q.1) / 2) * P q.1 ^ j : Circle) : ℂ) ^ 2 * P q.1 ^ m
    rw [h3, ← Circle.coe_pow, ← Circle.coe_pow, ← Circle.coe_mul, mul_pow, sq (Circle.exp _),
      ← Circle.exp_add, add_halves, mul_assoc, zpow_add, zpow_natCast, mul_comm 2 j, zpow_mul]
    norm_cast
  have h3 : IsSquareTimes (ring 3) (fun q => q.1 ^ m) fun q => (P q.1 : ℂ) ^ m := by
    refine .of_slitPlane (by fun_prop) (hP2.pow m) fun q hq => ?_
    have h4 : (P q.1 : ℂ) ^ m / q.1 ^ m = ((‖q.1‖⁻¹ ^ m : ℝ) : ℂ) := by
      rw [← div_pow, Complex.ofReal_pow, Complex.ofReal_inv]
      refine congrArg (· ^ m) ?_
      rw [div_eq_iff hq.1, eq_inv_mul_iff_mul_eq₀, hPu]
      exact_mod_cast norm_ne_zero_iff.2 hq.1
    rw [h4, Complex.ofReal_mem_slitPlane]
    exact pow_pos (inv_pos.2 (norm_pos_iff.2 hq.1)) m
  have h4 : IsSquareTimes (ring 3) (fun q => (F (P q.1) : ℂ)) fun q => f (P q.1, 0) := by
    refine .of_slitPlane ((continuous_subtype_val.comp F.continuous).comp_continuousOn hP1)
      (hg.comp_continuousOn hP1) fun q _ => ?_
    have h5 : f (P q.1, 0) / (F (P q.1) : ℂ) = (‖f (P q.1, 0)‖ : ℝ) :=
      (div_eq_iff (Circle.coe_ne_zero _)).2 (hPu _).symm
    exact h5 ▸ Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 (h0 _ (hC _)))
  obtain ⟨r, hr, h⟩ := ((h3.trans h2).trans h4).trans h1
  exact ⟨r, m, hr, fun q hq => (h q hq).2⟩

end FurtherProofs.PropertyP
