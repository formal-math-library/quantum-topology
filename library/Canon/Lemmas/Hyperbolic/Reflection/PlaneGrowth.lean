/-
Planes near a future timelike vector.
-/
import Canon.Lemmas.Hyperbolic.Reflection.CapFeet

/-!
# Planes near a future timelike vector

Near a future timelike vector all but finitely many planes of a locally finite right-angled family
exceed any given bound.  Future causal vectors with vanishing product are proportional.

## Main results

* `Hyperbolic.eq_smul_of_lorentz_eq_zero`: future causal vectors with product zero.
* `Hyperbolic.RightAngledWalls.exists_finite_le`: growth of the planes near a timelike vector.
-/

open Set Filter Topology

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-- Orthogonal future causal vectors are proportional null vectors. -/
theorem eq_smul_of_lorentz_eq_zero {x y : Fin 4 → ℝ} (hx : lorentz x x ≤ 0) (hx0 : 0 < x 0)
    (hy : lorentz y y ≤ 0) (h : lorentz x y = 0) :
    y = (y 0 / x 0) • x := by
  set d := y - (y 0 / x 0) • x with hd
  have hd0 : d 0 = 0 := by simp [hd, hx0.ne']
  have hdd : lorentz d d ≤ 0 := by
    simp only [hd, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h,
      lorentz_comm y x]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg (y 0 / x 0)) hx]
  rw [lorentz_apply, hd0] at hdd
  refine sub_eq_zero.1 (funext fun k => ?_)
  rw [← hd]
  fin_cases k <;> simp [hd0] <;> nlinarith [sq_nonneg (d 1), sq_nonneg (d 2), sq_nonneg (d 3)]

namespace RightAngledWalls

variable {ι : Type*} {P : RightAngledWalls ι}

/-- **Near a future timelike vector all but finitely many planes are large.** -/
theorem exists_finite_le (hP : P.IsLocallyFinite) {v : Fin 4 → ℝ} (hv : lorentz v v < 0)
    (h0 : 0 < v 0) (R : ℝ) :
    ∃ U ∈ 𝓝 v, {i | ∃ w ∈ U, lorentz (P.wall i).normalVector w ≤ R}.Finite := by
  obtain ⟨U₀, hU₀, hfin₀⟩ := exists_finite_nonpos (P := P) hP hv h0
  set s := √(-lorentz v v) with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  obtain ⟨p, hp⟩ := exists_toHyperboloid_eq (X := s⁻¹ • v) (by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp
    rw [hs_def, Real.sq_sqrt (by linarith)]
    ring) (by simpa using mul_pos (inv_pos.2 hs) h0)
  set S := √(v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2)
  have hgap : 0 < v 0 - S := sub_pos.2 ((Real.sqrt_lt' h0).2 (by
    rw [lorentz_apply] at hv; nlinarith))
  set C := 1 + (S + 1) / (v 0 - S) with hC
  have hCpos : 0 < C := by positivity
  refine ⟨Metric.ball v (1 / (8 * C)) ∩ U₀, inter_mem (Metric.ball_mem_nhds _ (by positivity)) hU₀,
    (hfin₀.union (hP p (2 * (s⁻¹ * (2 * |R| + 1))))).subset ?_⟩
  rintro i ⟨w, ⟨hw, hwU⟩, hwi⟩
  by_cases hneg : lorentz (P.wall i).normalVector v ≤ 0
  · exact Or.inl ⟨v, mem_of_mem_nhds hU₀, hneg⟩
  refine Or.inr ?_
  obtain ⟨M, hM0, hM, hk⟩ := (P.wall i).abs_normalVector_le hv h0
  set n := (P.wall i).normalVector
  set t := lorentz n v
  have hd : ∀ k, |w k - v k| ≤ 1 / (8 * C) := fun k => by
    have := (norm_le_pi_norm (w - v) k).trans (le_of_lt (by simpa [dist_eq_norm] using hw))
    simpa using this
  have hlin : t - lorentz n w ≤ (1 + M) / (2 * C) := by
    have hterm : ∀ k, |n k * (w k - v k)| ≤ (1 + M) / (8 * C) := fun k => by
      rw [abs_mul, div_eq_mul_one_div]
      exact mul_le_mul (hk k) (hd k) (abs_nonneg _) (by linarith)
    have e : t - lorentz n w = n 0 * (w 0 - v 0) - n 1 * (w 1 - v 1) - n 2 * (w 2 - v 2) -
        n 3 * (w 3 - v 3) := by
      simp only [t, lorentz_apply]
      ring
    rw [e, show (1 + M) / (2 * C) = 4 * ((1 + M) / (8 * C)) by ring_nf]
    linarith [abs_le.1 (hterm 0), abs_le.1 (hterm 1), abs_le.1 (hterm 2), abs_le.1 (hterm 3)]
  have hM' : (1 + M) / (2 * C) ≤ (1 + t) / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have : 1 + M ≤ C * (1 + t) := by
      have e : M = (S + |t|) / (v 0 - S) := by rw [eq_div_iff hgap.ne', hM]
      rw [e, hC, abs_of_pos (not_le.1 hneg), add_mul, one_mul, div_mul_eq_mul_div]
      refine add_le_add (by linarith [not_le.1 hneg]) ((div_le_div_iff_of_pos_right hgap).2 ?_)
      have : 0 ≤ S * t := mul_nonneg (Real.sqrt_nonneg _) (not_le.1 hneg).le
      nlinarith
    linarith
  show |(P.wall i).value p| ≤ 2 * (s⁻¹ * (2 * |R| + 1))
  rw [Wall.value_eq_lorentz, hp, map_smul, smul_eq_mul, abs_mul, abs_mul, abs_two,
    abs_of_pos (inv_pos.2 hs), abs_of_pos (not_le.1 hneg)]
  gcongr
  linarith [le_abs_self R]

end RightAngledWalls

end Hyperbolic
