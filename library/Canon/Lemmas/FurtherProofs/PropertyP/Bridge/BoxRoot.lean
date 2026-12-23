/-
Roots of functions on the product of an annulus and a square.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Handle
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingRoot

/-!
# Roots on a box

The product of an annulus and a square is a circle times a ball, so a function on it without zeros is
a square times a power of the coordinate of the annulus.

## Main results

* `FurtherProofs.PropertyP.exists_box_root`
* `FurtherProofs.PropertyP.isSquareTimes_box`: functions on the product of the annulus and an
  interval.
-/

open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- The part of the box over a shorter interval. -/
private theorem smul_mem_handleBox {y : ℂ × ℝ} (hy : y ∈ handleBox) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ((Real.exp ((u - 1) * Real.log ‖y.1‖) : ℂ) * y.1, u * y.2) ∈ handleBox := by
  obtain ⟨h0, h1, h2⟩ := hy
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') h0, ?_, ?_⟩
  · have h3 : Real.log ‖(Real.exp ((u - 1) * Real.log ‖y.1‖) : ℂ) * y.1‖ =
        u * Real.log ‖y.1‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
        Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 h0), Real.log_exp]
      ring
    rw [h3, abs_mul, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans_lt h1
  · rw [abs_mul, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans_lt h2

/-- **Roots on the product of an annulus and a square**: a function without zeros is a square times
a power of the coordinate of the annulus. -/
theorem exists_box_root {f : ℝ × ℂ × ℝ → ℂ}
    (hf : ContinuousOn f {p | |p.1| < 4 ∧ p.2 ∈ handleBox})
    (h0 : ∀ σ : ℝ, |σ| < 4 → ∀ y ∈ handleBox, f (σ, y) ≠ 0) :
    ∃ (r : ℝ × ℂ × ℝ → ℂ) (m : ℕ), ContinuousOn r {p | |p.1| < 4 ∧ p.2 ∈ handleBox} ∧
      ∀ σ : ℝ, |σ| < 4 → ∀ y ∈ handleBox, f (σ, y) = r (σ, y) ^ 2 * y.1 ^ m := by
  set U : Set (ℝ × ℂ × ℝ) := {p | |p.1| < 4 ∧ p.2 ∈ handleBox}
  -- the function on the ring
  have hr : ∀ q ∈ ring 3, ((0 : ℝ), q.1, (0 : ℝ)) ∈ U := fun q hq => by
    refine ⟨by simp, hq.1, abs_lt.2 ⟨?_, ?_⟩, by simp⟩ <;>
      nlinarith [hq.2, sq_nonneg ‖q.2‖, sq_nonneg (Real.log ‖q.1‖ - 3),
        sq_nonneg (Real.log ‖q.1‖ + 3)]
  obtain ⟨r, m, hr1, hr2⟩ := exists_ring_root (f := fun q => f (0, q.1, 0))
    (hf.comp (by fun_prop) hr) fun q hq => h0 0 (by simp) _ (hr q hq).2
  -- the homotopy to the circle
  let K : ℝ × ℝ × ℂ × ℝ → ℝ × ℂ × ℝ := fun p =>
    (p.1 * p.2.1, (Real.exp ((p.1 - 1) * Real.log ‖p.2.2.1‖) : ℂ) * p.2.2.1, p.1 * p.2.2.2)
  have hK : ContinuousOn K (Icc 0 1 ×ˢ U) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ × ℂ × ℝ => Real.log ‖p.2.2.1‖) (Icc 0 1 ×ˢ U) :=
      ContinuousOn.log (by fun_prop) fun p hp => norm_ne_zero_iff.2 hp.2.2.1
    fun_prop
  have hKU : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ U, K p ∈ U := fun p hp => by
    refine ⟨?_, smul_mem_handleBox hp.2.2 hp.1⟩
    rw [abs_mul, abs_of_nonneg hp.1.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp.1.2).trans_lt hp.2.1
  obtain ⟨s, hs, h⟩ := IsSquareTimes.of_homotopy (K := fun p => f (K p)) (hf.comp hK hKU)
    fun u hu p hp => h0 _ (hKU (u, p) ⟨hu, hp⟩).1 _ (hKU (u, p) ⟨hu, hp⟩).2
  -- the root
  let P : ℝ × ℂ × ℝ → ℂ := fun p => (Real.exp (-Real.log ‖p.2.1‖) : ℂ) * p.2.1
  have hlog : ContinuousOn (fun p : ℝ × ℂ × ℝ => Real.log ‖p.2.1‖) U :=
    ContinuousOn.log (by fun_prop) fun p hp => norm_ne_zero_iff.2 hp.2.1
  have hP : ContinuousOn P U := by fun_prop
  have hPr : ∀ p ∈ U, (P p, (0 : ℂ)) ∈ ring 3 := fun p hp => by
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') hp.2.1, ?_⟩
    have h3 : Real.log ‖P p‖ = 0 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
        Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 hp.2.1), Real.log_exp]
      ring
    rw [h3]
    norm_num
  refine ⟨fun p => s p * r (P p, 0) * (Real.exp (-(m / 2) * Real.log ‖p.2.1‖) : ℂ), m, ?_,
    fun σ hσ y hy => ?_⟩
  · exact (hs.mul (hr1.comp (hP.prodMk continuousOn_const) hPr)).mul (by fun_prop)
  · have h1 : f (K (1, σ, y)) = s (σ, y) ^ 2 * f (K (0, σ, y)) := (h (σ, y) ⟨hσ, hy⟩).2
    have h2 := hr2 _ (hPr (σ, y) ⟨hσ, hy⟩)
    have h3 : K (0, σ, y) = (0, P (σ, y), 0) := by simp [K, P]
    have h5 : K (1, σ, y) = (σ, y) := by simp [K]
    have h4 : (Real.exp (-Real.log ‖y.1‖) : ℂ) ^ m =
        (Real.exp (-(m / 2) * Real.log ‖y.1‖) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    rw [h5, h3, h2, mul_pow, h4] at h1
    rw [h1]
    ring

/-- **Functions of odd degree on the product of an annulus and an interval** are squares times the
coordinate of the annulus, if this is so at the middle of the interval. -/
theorem isSquareTimes_box {f : ℂ × ℝ → ℂ} (hf : ContinuousOn f handleBox)
    (h0 : ∀ y ∈ handleBox, f y ≠ 0)
    (h : IsSquareTimes {ζ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| < 4} (fun ζ => ζ) fun ζ => f (ζ, 0)) :
    IsSquareTimes handleBox (fun y => y.1) f := by
  obtain ⟨r, hr, h1⟩ := h
  have h2 : IsSquareTimes handleBox (fun y => y.1) fun y => f (y.1, 0) :=
    ⟨fun y => r y.1, hr.comp continuousOn_fst fun y hy => ⟨hy.1, hy.2.1⟩,
      fun y hy => h1 y.1 ⟨hy.1, hy.2.1⟩⟩
  have hK : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ handleBox, (p.2.1, p.1 * p.2.2) ∈ handleBox := fun p hp => by
    refine ⟨hp.2.1, hp.2.2.1, ?_⟩
    rw [abs_mul, abs_of_nonneg hp.1.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp.1.2).trans_lt hp.2.2.2
  have h3 := IsSquareTimes.of_homotopy (K := fun p : ℝ × ℂ × ℝ => f (p.2.1, p.1 * p.2.2))
    (hf.comp (by fun_prop) hK) fun u hu y hy => h0 _ (hK (u, y) ⟨hu, hy⟩)
  simp only [zero_mul, one_mul] at h3
  exact h2.trans h3

end FurtherProofs.PropertyP
