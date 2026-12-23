/-
The flat surface over a torus with a hole has a handle at the saddle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Handle
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Pleat

/-!
# A surface with a handle at the saddle

Near the saddle the zeros of `flatPleat` are a plane with a handle: on the segment from this
function to `planeHandle`, in suitable coordinates, zero is a regular value of all functions.

## Main definitions

* `FurtherProofs.PropertyP.saddlePoint`: the coordinates near the saddle.

## Main results

* `FurtherProofs.PropertyP.fderiv_saddle_ne_zero`: zero is a regular value on the whole segment.
-/

open Real Filter Topology

noncomputable section

namespace FurtherProofs.PropertyP

variable {c : ℂ → ℝ} {w : ℂ} {a b t : ℝ}

/-- The coordinates near the saddle. -/
def saddlePoint (w : ℂ) : ℂ := ⟨1 / 2 + w.re / 40, 1 / 2 + w.im / (2 * π)⟩

/-- The level in these coordinates. -/
theorem saddleLevel_saddlePoint (w : ℂ) : saddleLevel (saddlePoint w) =
    sin (π * w.re / 40) ^ 2 - sin (w.im / 2) ^ 2 := by
  have h1 : 2 * π * (1 / 2 + w.re / 40) = 2 * (π * w.re / 40) + π := by ring
  have h2 : 2 * π * (1 / 2 + w.im / (2 * π)) = 2 * (w.im / 2) + π := by field_simp; ring
  rw [saddleLevel, saddlePoint, h1, h2, cos_add_pi, cos_add_pi, cos_two_mul_eq_one_sub,
    cos_two_mul_eq_one_sub]
  ring

/-- The distance from the saddle in these coordinates. -/
theorem saddleDist_saddlePoint (w : ℂ) : saddleDist (saddlePoint w) =
    sin (π * w.re / 40) ^ 2 + sin (w.im / 2) ^ 2 := by
  have h1 : 2 * π * (1 / 2 + w.re / 40) = 2 * (π * w.re / 40) + π := by ring
  have h2 : 2 * π * (1 / 2 + w.im / (2 * π)) = 2 * (w.im / 2) + π := by field_simp; ring
  rw [saddleDist, saddlePoint, h1, h2, cos_add_pi, cos_add_pi, cos_two_mul_eq_one_sub,
    cos_two_mul_eq_one_sub]
  ring

/-! ### Bounds for the sine -/

private theorem sin_sq_le (x : ℝ) : sin (π * x / 40) ^ 2 ≤ x ^ 2 / 100 := by
  have h : π ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ pi_pos.le pi_le_four 2
  calc sin (π * x / 40) ^ 2 ≤ (π * x / 40) ^ 2 := sin_sq_le_sq
    _ = π ^ 2 * x ^ 2 / 1600 := by ring
    _ ≤ x ^ 2 / 100 := by nlinarith [sq_nonneg x]

private theorem le_sin_sq {x : ℝ} (h : |x| ≤ π / 2) : (2 / π * x) ^ 2 ≤ sin x ^ 2 := by
  rw [← sq_abs (sin x), ← sq_abs (2 / π * x), abs_mul, abs_of_pos (by positivity : 0 < 2 / π)]
  exact pow_le_pow_left₀ (by positivity) (mul_abs_le_abs_sin h) 2

private theorem mul_sin_pos {x : ℝ} (hx : x ≠ 0) (h : |x| < π) : 0 < x * sin x := by
  rcases hx.lt_or_gt with h1 | h1
  · exact mul_pos_of_neg_of_neg h1 (sin_neg_of_neg_of_neg_pi_lt h1 (abs_lt.1 h).1)
  · exact mul_pos h1 (sin_pos_of_pos_of_lt_pi h1 (abs_lt.1 h).2)

/-! ### The two functions near the saddle -/

/-- The flat surface near the saddle. -/
theorem flatPleat_saddlePoint (hre : |w.re| < 5 / 4) (him : |w.im| < 5 / 4) (t : ℝ) :
    flatPleat c (saddlePoint w, 3 / 2 * t) = 5 * t * (((5 * t) ^ 2 - 1) / 1600 +
      (sin (π * w.re / 40) ^ 2 + sin (w.im / 2) ^ 2)) +
      (1 - smoothTransition (648 * sin (π * w.re / 40) ^ 2 + 16 * sin (w.im / 2) ^ 2 - 2)) *
        (sin (π * w.re / 40) ^ 2 - sin (w.im / 2) ^ 2) := by
  have h1 : sin (π * w.re / 40) ^ 2 ≤ 1 / 64 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hre.le 2
    rw [sq_abs] at h
    linarith [sin_sq_le w.re]
  have h2 : sin (w.im / 2) ^ 2 ≤ 2 / 5 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) him.le 2
    rw [sq_abs] at h
    have h' : sin (w.im / 2) ^ 2 ≤ (w.im / 2) ^ 2 := sin_sq_le_sq
    linarith
  have hd := saddleDist_saddlePoint w
  have hs := saddleLevel_saddlePoint w
  have hU : 0 ≤ sin (π * w.re / 40) ^ 2 := sq_nonneg _
  have hV : 0 ≤ sin (w.im / 2) ^ 2 := sq_nonneg _
  generalize sin (π * w.re / 40) ^ 2 = U at *
  generalize sin (w.im / 2) ^ 2 = V at *
  have h3 : (U - V) ^ 2 ≤ 1 / 4 := by nlinarith
  have hb : ∀ a b e : ℝ, 12 ≤ a → 4 ≤ b → e ≤ b / 2 → rimBump a b e (saddlePoint w) = 1 := by
    intro a b e ha hb he
    rw [rimBump, hd, hs, smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le (by nlinarith), one_mul]
  rw [flatPleat, lowPleat, levelPleat, mixedLevel, lowFold, hb 34 200 2 (by norm_num) (by norm_num)
    (by norm_num), hb 31 3000 1 (by norm_num) (by norm_num) (by norm_num),
    hb 30 1500 1 (by norm_num) (by norm_num) (by norm_num), hd, hs,
    smoothTransition.zero_of_nonpos (x := 4 * (U + V) - 2) (by linarith),
    show 332 * (U + V) + 316 * (U - V) - 2 = 648 * U + 16 * V - 2 by ring]
  ring

/-- The plane with a handle in the same coordinates. -/
theorem planeHandle_two_mul (ht : |t| ≤ 2 / 5) :
    planeHandle (2 * w, 5 * t) = (1 - smoothTransition (4 * (w.re ^ 2 + w.im ^ 2) - 3)) *
      ((5 * t) ^ 3 + (4 * (w.re ^ 2 + w.im ^ 2) - 1) * (5 * t) +
        (1 - smoothTransition (4 * (w.re ^ 2 + w.im ^ 2) - 2)) * (4 * (w.re ^ 2 - w.im ^ 2))) +
      smoothTransition (4 * (w.re ^ 2 + w.im ^ 2) - 3) * (5 * t) := by
  have h1 : ‖2 * w‖ ^ 2 = 4 * (w.re ^ 2 + w.im ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have h2 : ((2 * w) ^ 2).re = 4 * (w.re ^ 2 - w.im ^ 2) := by
    simp [sq]
    ring
  have h3 : (5 * t) ^ 2 - 4 ≤ 0 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at h
    linarith
  rw [planeHandle]
  simp only [h1, h2, smoothTransition.zero_of_nonpos h3]
  ring

/-- Far from the saddle the flat surface is on the side of the height. -/
theorem mul_flatPleat_pos (hre : |w.re| < 5 / 4) (him : |w.im| < 5 / 4) (ht : 2 ≤ |5 * t|) :
    0 < 5 * t * flatPleat c (saddlePoint w, 3 / 2 * t) := by
  rw [flatPleat_saddlePoint hre him]
  have hU : 0 ≤ sin (π * w.re / 40) ^ 2 := sq_nonneg _
  have hV : 0 ≤ sin (w.im / 2) ^ 2 := sq_nonneg _
  generalize sin (π * w.re / 40) ^ 2 = U at *
  generalize sin (w.im / 2) ^ 2 = V at *
  have h1 := smoothTransition.nonneg (648 * U + 16 * V - 2)
  have h2 := smoothTransition.le_one (648 * U + 16 * V - 2)
  generalize smoothTransition (648 * U + 16 * V - 2) = σ at *
  generalize 5 * t = T at *
  have h3 : |(1 - σ) * (U - V) * T| ≤ (U + V) * T ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - σ), ← sq_abs T]
    have h4 : |U - V| ≤ U + V := abs_le.2 ⟨by linarith, by linarith⟩
    have h5 : (1 - σ) * |U - V| ≤ U + V := by nlinarith [abs_nonneg (U - V)]
    exact mul_le_mul h5 (by nlinarith) (abs_nonneg _) (by linarith)
  have h4 := (abs_le.1 h3).1
  have h5 : 4 ≤ T ^ 2 := by
    rw [← sq_abs]
    nlinarith
  nlinarith

/-- Far from the saddle the plane with a handle is on the side of the height. -/
theorem mul_planeHandle_pos {y : ℂ × ℝ} (h : 2 ≤ |y.2|) : 0 < y.2 * planeHandle y := by
  have h1 : |(y.1 ^ 2).re| ≤ ‖y.1‖ ^ 2 := (Complex.abs_re_le_norm _).trans (norm_pow _ _).le
  have hR : 0 ≤ ‖y.1‖ ^ 2 := sq_nonneg _
  rw [planeHandle]
  generalize ‖y.1‖ ^ 2 = R at *
  generalize (y.1 ^ 2).re = P at *
  generalize y.2 = T at *
  have h2 := smoothTransition.nonneg (R - 3)
  have h3 := smoothTransition.le_one (R - 3)
  have h4 := smoothTransition.nonneg (T ^ 2 - 4)
  have h5 := smoothTransition.le_one (T ^ 2 - 4)
  have h6 := smoothTransition.nonneg (R - 2)
  have h7 := smoothTransition.le_one (R - 2)
  have hα : 0 ≤ (1 - smoothTransition (R - 3)) * (1 - smoothTransition (T ^ 2 - 4)) :=
    mul_nonneg (by linarith) (by linarith)
  have hα1 : (1 - smoothTransition (R - 3)) * (1 - smoothTransition (T ^ 2 - 4)) ≤ 1 :=
    mul_le_one₀ (by linarith) (by linarith) (by linarith)
  generalize (1 - smoothTransition (R - 3)) * (1 - smoothTransition (T ^ 2 - 4)) = α at *
  generalize smoothTransition (R - 2) = β at *
  clear h2 h3 h4 h5
  have h8 : 4 ≤ T ^ 2 := by
    rw [← sq_abs]
    nlinarith
  have h9 : |(1 - β) * P * T| ≤ R * T ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - β), ← sq_abs T]
    have h10 : (1 - β) * |P| ≤ R := by nlinarith [abs_nonneg P]
    exact mul_le_mul h10 (by nlinarith) (abs_nonneg _) hR
  have h10 := (abs_le.1 h9).1
  have h11 : 0 < T * (T ^ 3 + (R - 1) * T + (1 - β) * P) := by nlinarith
  have h12 : 0 < T * T := by nlinarith
  rcases hα.eq_or_lt with h | h
  · rw [← h]
    linarith
  · nlinarith [mul_pos h h11, mul_nonneg (sub_nonneg.2 hα1) h12.le]

/-! ### The regular value -/

private theorem combination_pos {x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) (hx : 0 < x)
    (hy : 0 < y) : 0 < a * x + b * y := by
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_add] at hab
    rw [← h, zero_mul, zero_add]
    exact mul_pos hab hy
  · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)

/-- The three partial derivatives in the disc are not zero at once. -/
private theorem not_critical {x y t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (h0 : (a / 1600 + b) * (t ^ 3 - t) +
      (1 + t) * (a * sin (π * x / 40) ^ 2 + 4 * b * x ^ 2) +
      (t - 1) * (a * sin (y / 2) ^ 2 + 4 * b * y ^ 2) = 0)
    (h1 : (1 + t) * (a * (π / 40 * sin (π * x / 20)) + 8 * b * x) = 0)
    (h2 : (t - 1) * (a * (sin y / 2) + 8 * b * y) = 0)
    (h3 : (a / 1600 + b) * (3 * t ^ 2 - 1) + (a * sin (π * x / 40) ^ 2 + 4 * b * x ^ 2) +
      (a * sin (y / 2) ^ 2 + 4 * b * y ^ 2) = 0) : False := by
  have hA : 0 < a / 1600 + b := by
    have h := combination_pos ha hb hab (x := 1 / 1600) (y := 1) (by norm_num) one_pos
    linarith
  have hU : 0 ≤ a * sin (π * x / 40) ^ 2 + 4 * b * x ^ 2 := by positivity
  have hV : 0 ≤ a * sin (y / 2) ^ 2 + 4 * b * y ^ 2 := by positivity
  have h4 : t ^ 2 ≠ 1 := fun h => by
    rw [h] at h3
    linarith
  have h5 : x = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact (h4 (by rw [show t = -1 by linarith]; norm_num)).elim
    by_contra hx0
    have h5 : 0 < π * x / 20 * sin (π * x / 20) := mul_sin_pos (by positivity) (by
      rw [abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
      nlinarith [pi_pos])
    have h6 := combination_pos ha hb hab h5 (by positivity : 0 < 16 * x ^ 2)
    exact h6.ne' (by linear_combination 2 * x * h)
  have h6 : y = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact (h4 (by rw [show t = 1 by linarith]; norm_num)).elim
    by_contra hy0
    have h6 := combination_pos ha hb hab (mul_sin_pos hy0 (by linarith [two_le_pi]))
      (by positivity : 0 < 16 * y ^ 2)
    exact h6.ne' (by linear_combination 2 * y * h)
  subst h5 h6
  simp only [mul_zero, zero_div, sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, mul_eq_zero, hA.ne', false_or] at h0 h3
  have h7 : t * (t ^ 2 - 1) = 0 := by linear_combination h0
  rcases mul_eq_zero.1 h7 with h | h
  · rw [h] at h3
    norm_num at h3
  · exact h4 (by linarith)

/-- If the derivative of a function is zero, so is the derivative along each curve. -/
private theorem eq_zero_of_fderiv_eq_zero {f g : ℂ × ℝ → ℝ} {x v : ℂ × ℝ} {γ : ℝ → ℂ × ℝ}
    {s d : ℝ} (h : fderiv ℝ f x = 0) (hfg : f =ᶠ[𝓝 x] g) (hg : DifferentiableAt ℝ g x)
    (hγ : HasDerivAt γ v s) (hs : γ s = x) (hd : HasDerivAt (fun t => g (γ t)) d s) : d = 0 := by
  subst hs
  have h1 := hg.hasFDerivAt.comp_hasDerivAt s hγ
  rw [← hfg.fderiv_eq, h] at h1
  exact hd.unique h1

private theorem differentiable_re : Differentiable ℝ fun q : ℂ × ℝ => q.1.re :=
  Complex.reCLM.differentiable.comp differentiable_fst

private theorem differentiable_im : Differentiable ℝ fun q : ℂ × ℝ => q.1.im :=
  Complex.imCLM.differentiable.comp differentiable_fst

/-- In the disc all cut-offs are constant. -/
private theorem fderiv_ne_zero_of_inner {f : ℂ × ℝ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (hre : |w.re| ≤ 1) (him : |w.im| ≤ 1) (h0 : f (w, t) = 0)
    (hf : f =ᶠ[𝓝 (w, t)] fun q => (a / 1600 + b) * ((5 * q.2) ^ 3 - 5 * q.2) +
      (1 + 5 * q.2) * (a * sin (π * q.1.re / 40) ^ 2 + 4 * b * q.1.re ^ 2) +
      (5 * q.2 - 1) * (a * sin (q.1.im / 2) ^ 2 + 4 * b * q.1.im ^ 2)) :
    fderiv ℝ f (w, t) ≠ 0 := by
  intro hd
  have hre₀ := differentiable_re
  have him₀ := differentiable_im
  have hg : DifferentiableAt ℝ (fun q : ℂ × ℝ => (a / 1600 + b) * ((5 * q.2) ^ 3 - 5 * q.2) +
      (1 + 5 * q.2) * (a * sin (π * q.1.re / 40) ^ 2 + 4 * b * q.1.re ^ 2) +
      (5 * q.2 - 1) * (a * sin (q.1.im / 2) ^ 2 + 4 * b * q.1.im ^ 2)) (w, t) := by fun_prop
  have hx := (((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt w.re
    ((hasDerivAt_id w.re).prodMk (hasDerivAt_const w.re w.im))).prodMk (hasDerivAt_const w.re t))
  have hy := (((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt w.im
    ((hasDerivAt_const w.im w.re).prodMk (hasDerivAt_id w.im))).prodMk (hasDerivAt_const w.im t))
  have ht := (hasDerivAt_const t w).prodMk (hasDerivAt_id t)
  refine not_critical ha hb hab hre him (t := 5 * t) (hf.eq_of_nhds.symm.trans h0) ?_ ?_ ?_
  · refine eq_zero_of_fderiv_eq_zero hd hf hg hx rfl ?_
    have h2 : HasDerivAt (fun x : ℝ => π * x / 40) (π / 40) w.re := by
      simpa using ((hasDerivAt_id w.re).const_mul π).div_const 40
    have h4 := ((((h2.sin.pow 2).const_mul a).add ((hasDerivAt_pow 2 w.re).const_mul
      (4 * b))).const_mul (1 + 5 * t)).const_add ((a / 1600 + b) * ((5 * t) ^ 3 - 5 * t))
        |>.add_const ((5 * t - 1) * (a * sin (w.im / 2) ^ 2 + 4 * b * w.im ^ 2))
    refine HasDerivAt.congr_deriv (f' := _) h4 ?_
    rw [show π * w.re / 20 = 2 * (π * w.re / 40) by ring, sin_two_mul]
    push_cast
    ring
  · refine eq_zero_of_fderiv_eq_zero hd hf hg hy rfl ?_
    have h2 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) w.im := (hasDerivAt_id w.im).div_const 2
    have h4 := ((((h2.sin.pow 2).const_mul a).add ((hasDerivAt_pow 2 w.im).const_mul
      (4 * b))).const_mul (5 * t - 1)).const_add ((a / 1600 + b) * ((5 * t) ^ 3 - 5 * t) +
        (1 + 5 * t) * (a * sin (π * w.re / 40) ^ 2 + 4 * b * w.re ^ 2))
    refine HasDerivAt.congr_deriv (f' := _) h4 ?_
    rw [show sin w.im = 2 * sin (w.im / 2) * cos (w.im / 2) by rw [← sin_two_mul]; congr 1; ring]
    push_cast
    ring
  · have h3 : HasDerivAt (fun t : ℝ => 5 * t) 5 t := by simpa using (hasDerivAt_id t).const_mul 5
    have h4 := ((((h3.pow 3).sub h3).const_mul (a / 1600 + b)).add ((h3.const_add 1).mul_const
      (a * sin (π * w.re / 40) ^ 2 + 4 * b * w.re ^ 2))).add
      ((h3.sub_const 1).mul_const (a * sin (w.im / 2) ^ 2 + 4 * b * w.im ^ 2))
    have h5 := eq_zero_of_fderiv_eq_zero hd hf hg ht rfl h4
    simp at h5
    linear_combination h5 / 5

/-- Off a disc the function grows with the height. -/
private theorem fderiv_ne_zero_of_outer {f : ℂ × ℝ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (hre : |w.re| ≤ 1) (him : |w.im| ≤ 1) (hR : 1 < 4 * (w.re ^ 2 + w.im ^ 2))
    (hfd : DifferentiableAt ℝ f (w, t)) (hf : (fun s => f (w, s)) =ᶠ[𝓝 t] fun s =>
      a * (5 * s * (((5 * s) ^ 2 - 1) / 1600 +
        (sin (π * w.re / 40) ^ 2 + sin (w.im / 2) ^ 2)) +
        (1 - smoothTransition (648 * sin (π * w.re / 40) ^ 2 + 16 * sin (w.im / 2) ^ 2 - 2)) *
          (sin (π * w.re / 40) ^ 2 - sin (w.im / 2) ^ 2)) +
      b * ((1 - smoothTransition (4 * (w.re ^ 2 + w.im ^ 2) - 3)) *
        ((5 * s) ^ 3 + (4 * (w.re ^ 2 + w.im ^ 2) - 1) * (5 * s) +
          (1 - smoothTransition (4 * (w.re ^ 2 + w.im ^ 2) - 2)) *
            (4 * (w.re ^ 2 - w.im ^ 2))) +
        smoothTransition (4 * (w.re ^ 2 + w.im ^ 2) - 3) * (5 * s))) :
    fderiv ℝ f (w, t) ≠ 0 := by
  intro hd
  have hU : w.re ^ 2 / 400 ≤ sin (π * w.re / 40) ^ 2 := by
    refine le_trans (le_of_eq ?_) (le_sin_sq ?_)
    · field_simp
      ring
    · rw [abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 40)]
      nlinarith [pi_pos]
  have hV : w.im ^ 2 / 16 ≤ sin (w.im / 2) ^ 2 := by
    refine le_trans ?_ (le_sin_sq ?_)
    · rw [show (2 / π * (w.im / 2)) ^ 2 = w.im ^ 2 / π ^ 2 by field_simp]
      have h : π ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ pi_pos.le pi_le_four 2
      gcongr
      linarith
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [two_le_pi]
  have h1 : 1 / 1600 < sin (π * w.re / 40) ^ 2 + sin (w.im / 2) ^ 2 := by
    nlinarith [sq_nonneg w.im]
  have hβ := smoothTransition.nonneg (4 * (w.re ^ 2 + w.im ^ 2) - 3)
  have hβ1 := smoothTransition.le_one (4 * (w.re ^ 2 + w.im ^ 2) - 3)
  clear hU hV
  generalize smoothTransition (4 * (w.re ^ 2 + w.im ^ 2) - 3) = β at *
  generalize smoothTransition (4 * (w.re ^ 2 + w.im ^ 2) - 2) = γ at *
  generalize smoothTransition (648 * sin (π * w.re / 40) ^ 2 + 16 * sin (w.im / 2) ^ 2 - 2) = σ at *
  generalize sin (π * w.re / 40) ^ 2 = U at *
  generalize sin (w.im / 2) ^ 2 = V at *
  generalize 4 * (w.re ^ 2 + w.im ^ 2) = R at *
  have h3 : HasDerivAt (fun t : ℝ => 5 * t) 5 t := by simpa using (hasDerivAt_id t).const_mul 5
  have h4 := ((h3.mul ((((h3.pow 2).sub_const 1).div_const 1600).add_const (U + V))).add_const
    ((1 - σ) * (U - V))).const_mul a
  have h5 := (((((h3.pow 3).add (h3.const_mul (R - 1))).add_const
    ((1 - γ) * (4 * (w.re ^ 2 - w.im ^ 2)))).const_mul (1 - β)).add (h3.const_mul β)).const_mul b
  have h6 := hfd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t w).prodMk (hasDerivAt_id t))
  rw [hd] at h6
  have h7 := ((h4.add h5).congr_of_eventuallyEq hf).unique h6
  have h8 : 0 < (3 * (5 * t) ^ 2 - 1) / 1600 + (U + V) := by nlinarith [sq_nonneg (5 * t)]
  have h9 : 0 < (1 - β) * (3 * (5 * t) ^ 2 + (R - 1)) + β := by
    have h6 : 0 < 3 * (5 * t) ^ 2 + (R - 1) := by nlinarith [sq_nonneg (5 * t)]
    rcases hβ.eq_or_lt with h | h
    · rw [← h]
      linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hβ1) h6.le]
  refine (combination_pos ha hb hab h8 h9).ne' ?_
  change _ = (0 : ℝ) at h7
  rw [Pi.pow_apply] at h7
  push_cast at h7
  linear_combination h7 / 5

/-- **The surface near the saddle**: on the segment between the two functions zero is a regular
value of all functions. -/
theorem fderiv_saddle_ne_zero {q : ℂ × ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≠ 0)
    (hre : |q.1.re| ≤ 1) (him : |q.1.im| ≤ 1) (ht : |q.2| ≤ 1 / 2)
    (h0 : a * flatPleat c (saddlePoint q.1, 3 / 2 * q.2) + b * planeHandle (2 * q.1, 5 * q.2) = 0) :
    fderiv ℝ (fun q => a * flatPleat c (saddlePoint q.1, 3 / 2 * q.2) +
      b * planeHandle (2 * q.1, 5 * q.2)) q ≠ 0 := by
  obtain ⟨w, t⟩ := q
  dsimp only at hre him ht h0
  have hab : 0 < a + b := (add_nonneg ha hb).lt_of_ne' hab
  have hre' : |w.re| < 5 / 4 := by linarith
  have him' : |w.im| < 5 / 4 := by linarith
  have ht' : |t| < 2 / 5 := by
    by_contra! h
    have h1 : 2 ≤ |5 * t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]; linarith
    refine (combination_pos ha hb hab (mul_flatPleat_pos (c := c) hre' him' h1)
      (mul_planeHandle_pos (y := (2 * w, 5 * t)) h1)).ne' ?_
    linear_combination 5 * t * h0
  have hre₀ := differentiable_re
  have him₀ := differentiable_im
  have hf : (fun q : ℂ × ℝ => a * flatPleat c (saddlePoint q.1, 3 / 2 * q.2) +
      b * planeHandle (2 * q.1, 5 * q.2)) =ᶠ[𝓝 (w, t)] fun q =>
      a * (5 * q.2 * (((5 * q.2) ^ 2 - 1) / 1600 +
        (sin (π * q.1.re / 40) ^ 2 + sin (q.1.im / 2) ^ 2)) +
        (1 - smoothTransition (648 * sin (π * q.1.re / 40) ^ 2 + 16 * sin (q.1.im / 2) ^ 2 - 2)) *
          (sin (π * q.1.re / 40) ^ 2 - sin (q.1.im / 2) ^ 2)) +
      b * ((1 - smoothTransition (4 * (q.1.re ^ 2 + q.1.im ^ 2) - 3)) *
        ((5 * q.2) ^ 3 + (4 * (q.1.re ^ 2 + q.1.im ^ 2) - 1) * (5 * q.2) +
          (1 - smoothTransition (4 * (q.1.re ^ 2 + q.1.im ^ 2) - 2)) *
            (4 * (q.1.re ^ 2 - q.1.im ^ 2))) +
        smoothTransition (4 * (q.1.re ^ 2 + q.1.im ^ 2) - 3) * (5 * q.2)) := by
    have h1 : Continuous fun q : ℂ × ℝ => |q.1.re| := by fun_prop
    have h2 : Continuous fun q : ℂ × ℝ => |q.1.im| := by fun_prop
    have h3 : Continuous fun q : ℂ × ℝ => |q.2| := by fun_prop
    filter_upwards [(h1.tendsto (w, t)).eventually_lt_const hre',
      (h2.tendsto (w, t)).eventually_lt_const him',
      (h3.tendsto (w, t)).eventually_lt_const ht'] with q h1 h2 h3
    rw [flatPleat_saddlePoint h1 h2, planeHandle_two_mul h3.le]
  rcases lt_or_ge 1 (4 * (w.re ^ 2 + w.im ^ 2)) with hR | hR
  · refine fderiv_ne_zero_of_outer ha hb hab hre him hR
      (hf.differentiableAt_iff.2 ?_) ((Continuous.tendsto (by fun_prop) t).eventually hf)
    have hσ : Differentiable ℝ smoothTransition :=
      smoothTransition.contDiff.differentiable one_ne_zero
    generalize smoothTransition = σ at hσ ⊢
    fun_prop
  · refine fderiv_ne_zero_of_inner ha hb hab hre him h0 (hf.trans ?_)
    have h1 : 648 * sin (π * w.re / 40) ^ 2 + 16 * sin (w.im / 2) ^ 2 < 2 := by
      have h2 := sin_sq_le w.re
      have h3 : sin (w.im / 2) ^ 2 ≤ (w.im / 2) ^ 2 := sin_sq_le_sq
      nlinarith
    have h2 : Continuous fun q : ℂ × ℝ => 648 * sin (π * q.1.re / 40) ^ 2 +
      16 * sin (q.1.im / 2) ^ 2 := by fun_prop
    have h3 : Continuous fun q : ℂ × ℝ => 4 * (q.1.re ^ 2 + q.1.im ^ 2) := by fun_prop
    filter_upwards [(h2.tendsto (w, t)).eventually_lt_const h1,
      (h3.tendsto (w, t)).eventually_lt_const (hR.trans_lt one_lt_two)] with q h2 h3
    rw [smoothTransition.zero_of_nonpos (by linarith), smoothTransition.zero_of_nonpos
      (x := 4 * (q.1.re ^ 2 + q.1.im ^ 2) - 3) (by linarith), smoothTransition.zero_of_nonpos
      (x := 4 * (q.1.re ^ 2 + q.1.im ^ 2) - 2) (by linarith)]
    ring

end FurtherProofs.PropertyP
