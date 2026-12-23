import Canon.Lemmas.Topology.DiscInterlaced

/-!
# Interlaced arcs of a half plane and of a strip meet

Two paths in the closed upper half plane whose ends on the real line are interlaced have a common
point: the Cayley transform maps the half plane into the closed disc, where the statement is known.
An exponential map carries the closed strip into the closed half plane, and the two edges of the
strip, read counterclockwise from the bottom left, to the real line in its order.

## Main results

* `exists_eq_of_interlaced_halfPlane`: interlaced paths of the half plane meet.
* `stripMap`: the map of the strip to the half plane, with its values on the edges.
-/

open Set
open scoped ComplexConjugate

namespace Published2.Links.TemperleyLieb

/-- The Cayley transform has no pole in the closed upper half plane. -/
theorem add_I_ne_zero {z : ℂ} (hz : 0 ≤ z.im) : z + Complex.I ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this
  linarith

/-- The difference of two values of the Cayley transform. -/
theorem cayley_sub (z w : ℂ) (hz : z + Complex.I ≠ 0) (hw : w + Complex.I ≠ 0) :
    (z - Complex.I) / (z + Complex.I) - (w - Complex.I) / (w + Complex.I) =
      2 * Complex.I * (z - w) / ((z + Complex.I) * (w + Complex.I)) := by
  rw [div_sub_div _ _ hz hw]
  congr 1
  ring

/-- The side of the chord between the Cayley transforms of two real numbers `a` and `c` on which
the one of `b` lies is read off from the order of the three numbers. -/
theorem im_conj_cayley_sub_mul (a b c : ℝ) :
    (conj (((c : ℂ) - Complex.I) / (c + Complex.I) - (a - Complex.I) / (a + Complex.I)) *
      ((b - Complex.I) / (b + Complex.I) - (a - Complex.I) / (a + Complex.I))).im =
      4 * (c - a) * (b - a) / ((a ^ 2 + 1) * (b ^ 2 + 1) * (c ^ 2 + 1)) * (b - c) := by
  have h : ∀ t : ℝ, (t : ℂ) + Complex.I ≠ 0 := fun t => add_I_ne_zero (by simp)
  have h1 : ∀ t : ℝ, ((t : ℂ) ^ 2 + 1) = (t + Complex.I) * (t - Complex.I) := fun t => by
    linear_combination Complex.I_sq
  have h2 : ∀ t : ℝ, (t : ℂ) - Complex.I ≠ 0 := fun t ht => by
    have := congrArg Complex.im ht
    simp at this
  have key : conj (((c : ℂ) - Complex.I) / (c + Complex.I) - (a - Complex.I) / (a + Complex.I)) *
      ((b - Complex.I) / (b + Complex.I) - (a - Complex.I) / (a + Complex.I)) =
      ((4 * (c - a) * (b - a) / ((a ^ 2 + 1) * (b ^ 2 + 1) * (c ^ 2 + 1)) : ℝ) : ℂ) *
        ((c + Complex.I) * (b - Complex.I)) := by
    rw [cayley_sub _ _ (h c) (h a), cayley_sub _ _ (h b) (h a)]
    push_cast
    simp only [h1, map_div₀, map_mul, map_sub, map_add, Complex.conj_ofReal, Complex.conj_I,
      map_ofNat]
    have := h a; have := h b; have := h c; have := h2 a; have := h2 b; have := h2 c
    have e : ∀ t : ℝ, (t : ℂ) + -Complex.I = t - Complex.I := fun t => by ring
    simp only [e]
    field_simp
    linear_combination (-4 * ((c : ℂ) - a) * (b - a)) * Complex.I_sq
  rw [key, Complex.im_ofReal_mul]
  congr 1
  simp
  ring

/-- Two paths in the closed upper half plane whose ends on the real line are interlaced have a
common point. -/
theorem exists_eq_of_interlaced_halfPlane {γ δ : unitInterval → ℂ} (hγ : Continuous γ)
    (hδ : Continuous δ) (hγ0 : ∀ t, 0 ≤ (γ t).im) (hδ0 : ∀ t, 0 ≤ (δ t).im) {a b c d : ℝ}
    (ha : γ 0 = a) (hc : γ 1 = c) (hb : δ 0 = b) (hd : δ 1 = d) (hab : a < b) (hbc : b < c)
    (hcd : c < d) : ∃ s t, γ s = δ t := by
  have hnorm : ∀ z : ℂ, 0 ≤ z.im → ‖(z - Complex.I) / (z + Complex.I)‖ ≤ 1 := fun z hz => by
    rw [norm_div, div_le_one (norm_pos_iff.2 (add_I_ne_zero hz))]
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith
  have hcirc : ∀ t : ℝ, ‖((t : ℂ) - Complex.I) / (t + Complex.I)‖ = 1 := fun t => by
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (add_I_ne_zero (by simp))),
      ← Complex.norm_conj]
    simp
  have hcont : ∀ {f : unitInterval → ℂ}, Continuous f → (∀ t, 0 ≤ (f t).im) →
      Continuous fun t => (f t - Complex.I) / (f t + Complex.I) := fun hf h =>
    (hf.sub continuous_const).div (hf.add continuous_const) fun t => add_I_ne_zero (h t)
  obtain ⟨s, t, h⟩ := Complex.exists_eq_of_interlaced_closedBall (hcont hγ hγ0) (hcont hδ hδ0)
    (fun t => hnorm _ (hγ0 t)) (fun t => hnorm _ (hδ0 t)) (by rw [ha, hcirc]) (by rw [hc, hcirc])
    (by rw [hb, hcirc]) (by rw [hd, hcirc])
    (by
      rw [ha, hb, hc, im_conj_cayley_sub_mul]
      exact mul_neg_of_pos_of_neg (div_pos (mul_pos (mul_pos (by norm_num) (by linarith))
        (by linarith)) (by positivity)) (by linarith))
    (by
      rw [ha, hd, hc, im_conj_cayley_sub_mul]
      exact mul_pos (div_pos (mul_pos (mul_pos (by norm_num) (by linarith))
        (by linarith)) (by positivity)) (by linarith))
  refine ⟨s, t, ?_⟩
  have h' := sub_eq_zero.2 h
  rw [cayley_sub _ _ (add_I_ne_zero (hγ0 s)) (add_I_ne_zero (hδ0 t)), div_eq_zero_iff] at h'
  have hs := add_I_ne_zero (hγ0 s)
  have ht := add_I_ne_zero (hδ0 t)
  simpa [hs, ht, sub_eq_zero] using h'

/-- The map `z ↦ -exp (-π z)` of the strip of height `1` to the upper half plane. -/
noncomputable def stripMap (x : ℝ × ℝ) : ℂ :=
  -Complex.exp (-(Real.pi : ℂ) * (x.1 + x.2 * Complex.I))

theorem stripMap_re (x : ℝ × ℝ) :
    (stripMap x).re = -(Real.exp (-(Real.pi * x.1)) * Real.cos (Real.pi * x.2)) := by
  simp [stripMap, Complex.exp_re]

theorem stripMap_im (x : ℝ × ℝ) :
    (stripMap x).im = Real.exp (-(Real.pi * x.1)) * Real.sin (Real.pi * x.2) := by
  simp [stripMap, Complex.exp_im]

theorem continuous_stripMap : Continuous stripMap := by
  unfold stripMap
  fun_prop

/-- The closed strip is mapped to the closed upper half plane. -/
theorem stripMap_im_nonneg {x : ℝ × ℝ} (hx : x.2 ∈ Icc (0 : ℝ) 1) : 0 ≤ (stripMap x).im := by
  rw [stripMap_im]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le hx.1) (mul_le_of_le_one_right Real.pi_pos.le hx.2))

/-- Different points of the closed strip have different images in the half plane. -/
theorem stripMap_injOn : InjOn stripMap {x | x.2 ∈ Icc (0 : ℝ) 1} := by
  intro x hx y hy h
  have h := neg_injective h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k, hk⟩ := h
  have h1 := congrArg Complex.re hk
  have h2 := congrArg Complex.im hk
  simp at h1 h2
  have hpi := Real.pi_pos
  have hk0 : (k : ℝ) * 2 = y.2 - x.2 := by
    have : Real.pi * ((k : ℝ) * 2) = Real.pi * (y.2 - x.2) := by linarith
    exact mul_left_cancel₀ hpi.ne' this
  have hk1 : k = 0 := by
    have h3 := hx.1; have h4 := hx.2; have h5 := hy.1; have h6 := hy.2
    have h7 : (-1 : ℝ) < k := by linarith
    have h8 : (k : ℝ) < 1 := by linarith
    have h9 : (-1 : ℤ) < k := by exact_mod_cast h7
    have h10 : k < 1 := by exact_mod_cast h8
    omega
  rw [hk1] at hk0
  exact Prod.ext h1 (by push_cast at hk0; linarith)

end Published2.Links.TemperleyLieb
