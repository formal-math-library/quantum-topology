/-
Moving the curves `z₁ ^ p = z₂ ^ q` of the 3-sphere onto the Clifford torus.
-/
import Canon.Lemmas.Knot.SphereStretch

/-!
# The curves `z₁ ^ p = z₂ ^ q` and the curves on the Clifford torus

For coprime positive integers `p` and `q` the points `(z₁, z₂)` of the 3-sphere with
`z₁ ^ p = z₂ ^ q` form the curve `z ↦ (r z ^ q, r' z ^ p)` on the torus `|z₁| = r`, `|z₂| = r'`.
A stretch of the second coordinate carries it onto the curve `z ↦ (z ^ q, z ^ p)/√2` on the
Clifford torus.

* `Knot.stretch_log_roundMap`: the map `Knot.stretch (log (r / r'))` carries `(r u, r' v)` to
  `(u, v)/√2`.
* `Knot.ambientIsotopic_setOf_pow_eq_pow_range_cliffordCurve`: the set `z₁ ^ p = z₂ ^ q` is
  ambient isotopic to the curve of type `(p, q)` on the Clifford torus.
-/

namespace Knot

/-- The map `stretch (log (r / r'))` carries the point `(r u, r' v)` of the torus `|z₁| = r`,
`|z₂| = r'` of the 3-sphere to the point `(u, v)/√2` of the Clifford torus. -/
theorem stretch_log_roundMap {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (h : r ^ 2 + r' ^ 2 = 1)
    (u v : Circle) :
    stretch (Real.log (r / r')) (roundMap r r' h u v) = cliffordMap u v := by
  have hE : Real.exp (Real.log (r / r')) = r / r' := Real.exp_log (div_pos hr hr')
  have hu := circle_re_sq_add_im_sq u
  have hv := circle_re_sq_add_im_sq v
  have hN : stretchNormSq (Real.log (r / r')) (roundMap r r' h u v) = 2 * r ^ 2 := by
    unfold stretchNormSq
    rw [hE]
    simp only [roundMap, sphereMk_apply_zero, sphereMk_apply_one, sphereMk_apply_two,
      sphereMk_apply_three]
    have e : (r / r') ^ 2 * ((r' * (v : ℂ).re) ^ 2 + (r' * (v : ℂ).im) ^ 2) =
        r ^ 2 * ((v : ℂ).re ^ 2 + (v : ℂ).im ^ 2) := by
      field_simp
    rw [e, hv]
    calc (r * (u : ℂ).re) ^ 2 + (r * (u : ℂ).im) ^ 2 + r ^ 2 * 1
        = r ^ 2 * ((u : ℂ).re ^ 2 + (u : ℂ).im ^ 2) + r ^ 2 := by ring
      _ = 2 * r ^ 2 := by rw [hu]; ring
  have hs : √(2 * r ^ 2) = √2 * r := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hr.le]
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  apply sphere_ext_apply
  · show (stretchFun _ _).1 0 = (cliffordMap u v).1 0
    simp only [stretchFun, sphereMk_apply_zero]
    rw [hN, hs]
    simp only [roundMap, cliffordMap, cliffordRadius, sphereMk_apply_zero]
    field_simp
  · show (stretchFun _ _).1 1 = (cliffordMap u v).1 1
    simp only [stretchFun, sphereMk_apply_one]
    rw [hN, hs]
    simp only [roundMap, cliffordMap, cliffordRadius, sphereMk_apply_one]
    field_simp
  · show (stretchFun _ _).1 2 = (cliffordMap u v).1 2
    simp only [stretchFun, sphereMk_apply_two]
    rw [hN, hs, hE]
    simp only [roundMap, cliffordMap, cliffordRadius, sphereMk_apply_two]
    field_simp
  · show (stretchFun _ _).1 3 = (cliffordMap u v).1 3
    simp only [stretchFun, sphereMk_apply_three]
    rw [hN, hs, hE]
    simp only [roundMap, cliffordMap, cliffordRadius, sphereMk_apply_three]
    field_simp

/-- For coprime positive integers `p` and `q` the set `z₁ ^ p = z₂ ^ q` of the 3-sphere is
ambient isotopic to the curve `z ↦ (z ^ q, z ^ p)/√2` of type `(p, q)` on the Clifford torus. -/
theorem ambientIsotopic_setOf_pow_eq_pow_range_cliffordCurve {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : Nat.Coprime p q) :
    AmbientIsotopic {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (⟨x.1 0, x.1 1⟩ : ℂ) ^ p = (⟨x.1 2, x.1 3⟩ : ℂ) ^ q} (Set.range (cliffordCurve p q)) := by
  obtain ⟨r, r', hr, hr', h, hrr⟩ := exists_pos_sq_add_sq_eq_one_and_pow_eq_pow hp hq
  obtain ⟨-, hrange⟩ := isEmbedding_roundMap_pow_and_range_eq hp hq hpq hr hr' h hrr
  rw [← hrange]
  have himg : stretch (Real.log (r / r')) ''
      Set.range (fun z : Circle => roundMap r r' h (z ^ q) (z ^ p)) =
        Set.range (cliffordCurve p q) := by
    rw [← Set.range_comp]
    congr 1
    funext z
    show stretch _ (roundMap r r' h (z ^ q) (z ^ p)) = cliffordMap (z ^ (q : ℤ)) (z ^ (p : ℤ))
    rw [stretch_log_roundMap hr hr', zpow_natCast, zpow_natCast]
  rw [← himg]
  exact ambientIsotopic_stretch_image _ _

end Knot
