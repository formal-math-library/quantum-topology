/-
A solid torus in space that closes configurations.
-/
import Canon.Lemmas.LinkHomotopy.Decide.Pole
import Canon.Lemmas.LinkHomotopy.Markov.Closure

/-!
# A solid torus in space

The disc times the circle sits in `ℝ³` with the disc `z` at the distance `4 + re z` from the axis,
measured in the norm whose unit sphere is a triangle with a vertical side.  The inverse
stereographic image of a configuration closed in this solid torus is link-homotopic to the
closure of the configuration.

## Main definitions and results

* `LinkHomotopy.torusPoint`, `LinkHomotopy.triangleClosure`.
* `LinkHomotopy.linkHomotopic_closure_triangleClosure`.
-/

open Set Real Function
open DiscStringLink (toSphere cylinder)
open scoped unitInterval

noncomputable section

namespace LinkHomotopy

/-- The norm whose unit sphere is the triangle through `(-1, ±2)` and `(1, 0)`. -/
def gauge (x y : ℝ) : ℝ := max (-x) (x + |y|)

/-- The gauge is positive off the origin. -/
theorem gauge_pos {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) : 0 < gauge x y := by
  by_contra hle
  rw [gauge, not_lt, max_le_iff] at hle
  have hy := abs_nonneg y
  rcases h with h | h
  · exact h (by linarith [hle.1, hle.2])
  · exact h (abs_eq_zero.1 (by linarith [hle.1, hle.2]))

/-- The divisor between the round and the triangular torus. -/
def gaugeMix (s h : ℝ) : ℝ :=
  (1 - s) + s * gauge (Real.cos (2 * π * h)) (Real.sin (2 * π * h))

/-- The divisor is positive. -/
theorem gaugeMix_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : ℝ) : 0 < gaugeMix s h := by
  have hne : Real.cos (2 * π * h) ≠ 0 ∨ Real.sin (2 * π * h) ≠ 0 := by
    by_contra hz
    push Not at hz
    have := Real.sin_sq_add_cos_sq (2 * π * h)
    rw [hz.1, hz.2] at this
    norm_num at this
  have hg := gauge_pos hne
  unfold gaugeMix
  rcases hs.1.eq_or_lt with rfl | h0
  · norm_num
  · nlinarith [mul_pos h0 hg, hs.2]

/-- The torus between the round one at `s = 0` and the triangular one at `s = 1`. -/
def torusPoint (s : ℝ) (z : ℂ) (h : ℝ) : ℝ × ℝ × ℝ :=
  ((4 + z.re) / gaugeMix s h * Real.cos (2 * π * h),
    (4 + z.re) / gaugeMix s h * Real.sin (2 * π * h), z.im)

/-- Heights with the same direction differ by an integer. -/
theorem exists_int_of_cos_sin {h h' : ℝ} (hc : Real.cos (2 * π * h) = Real.cos (2 * π * h'))
    (hs : Real.sin (2 * π * h) = Real.sin (2 * π * h')) : ∃ m : ℤ, h = h' + m := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (show Circle.exp (2 * π * h) = Circle.exp (2 * π * h') from
    Subtype.ext (by
      rw [Circle.coe_exp, Circle.coe_exp]
      exact Complex.ext (by rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, hc])
        (by rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, hs])))
  exact ⟨m, by nlinarith [Real.pi_pos]⟩

/-- A point of the torus determines the point of the disc and the height modulo one. -/
theorem torusPoint_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {z z' : ℂ} (hz : ‖z‖ ≤ 1) (hz' : ‖z'‖ ≤ 1)
    {h h' : ℝ} (e : torusPoint s z h = torusPoint s z' h') :
    z = z' ∧ ∃ m : ℤ, h = h' + m := by
  have hρ : ∀ {z : ℂ}, ‖z‖ ≤ 1 → 0 < 4 + z.re := fun {z} hz => by
    linarith [(abs_le.1 ((Complex.abs_re_le_norm z).trans hz)).1]
  obtain ⟨e1, e23⟩ := Prod.mk.inj e
  obtain ⟨e2, e3⟩ := Prod.mk.inj e23
  have hA := div_pos (hρ hz) (gaugeMix_pos hs h)
  have hB := div_pos (hρ hz') (gaugeMix_pos hs h')
  set A := (4 + z.re) / gaugeMix s h
  set B := (4 + z'.re) / gaugeMix s h'
  have hAB : A = B := by
    have key : A ^ 2 = B ^ 2 := by
      linear_combination (A * Real.cos (2 * π * h) + B * Real.cos (2 * π * h')) * e1 +
        (A * Real.sin (2 * π * h) + B * Real.sin (2 * π * h')) * e2 -
        A ^ 2 * Real.sin_sq_add_cos_sq (2 * π * h) + B ^ 2 * Real.sin_sq_add_cos_sq (2 * π * h')
    exact (pow_left_inj₀ hA.le hB.le two_ne_zero).1 key
  rw [hAB] at e1 e2
  obtain ⟨m, rfl⟩ := exists_int_of_cos_sin (mul_left_cancel₀ hB.ne' e1)
    (mul_left_cancel₀ hB.ne' e2)
  have hm : gaugeMix s (h' + m) = gaugeMix s h' := by
    simp only [gaugeMix, show 2 * π * (h' + m) = 2 * π * h' + m * (2 * π) by ring,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  simp only [A, B, hm, div_left_inj' (gaugeMix_pos hs h').ne'] at hAB
  exact ⟨Complex.ext (by linarith) e3, m, rfl⟩

/-- The disc coordinate of the round torus in the standard solid torus of the sphere. -/
def roundCoord (z : ℂ) : ℂ :=
  ⟨((4 + z.re) + (z.im ^ 2 - 1) / (4 + z.re)) / 2, z.im / (4 + z.re)⟩

/-- The round torus is the standard solid torus in the coordinate `roundCoord`. -/
theorem spaceToSphere_torusPoint_zero {z : ℂ} (hz : ‖z‖ ≤ 1) (h : ℝ) :
    spaceToSphere (torusPoint 0 z h) = toSphere (roundCoord z) h := by
  have hρ : 0 < 4 + z.re := by linarith [(abs_le.1 ((Complex.abs_re_le_norm z).trans hz)).1]
  set ρ := 4 + z.re with hρdef
  have hS : spaceScale (torusPoint 0 z h) = 1 + ρ ^ 2 + z.im ^ 2 := by
    simp only [spaceScale, torusPoint, gaugeMix, sub_zero, zero_mul, add_zero, div_one, ← hρdef]
    linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq (2 * π * h)
  have hN : Real.sqrt (‖roundCoord z‖ ^ 2 + 1) = (1 + ρ ^ 2 + z.im ^ 2) / (2 * ρ) := by
    rw [← Real.sqrt_sq (show 0 ≤ (1 + ρ ^ 2 + z.im ^ 2) / (2 * ρ) by positivity), Complex.sq_norm]
    congr 1
    simp only [roundCoord, Complex.normSq_apply, ← hρdef]
    field_simp
    ring
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, (coe_spaceToSphere _).1, (coe_spaceToSphere _).2,
      (coe_toSphere _ _).1, (coe_toSphere _ _).2, hS, hN] <;>
    simp only [torusPoint, gaugeMix, sub_zero, zero_mul, add_zero, div_one, roundCoord, ← hρdef,
      Circle.coe_exp, Complex.ext_iff, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, inv_div] <;>
    constructor <;> field_simp <;> ring

/-- A lower bound for a quadratic form with a dominant diagonal. -/
theorem quadratic_lower {A B C X Y : ℝ} (hA : 1 / 2 ≤ A) (hC : 1 / 5 ≤ C) (hB : |B| ≤ 1 / 2) :
    (X ^ 2 + Y ^ 2) / 100 ≤ X ^ 2 * A + X * Y * B + Y ^ 2 * C := by
  obtain ⟨h1, h2⟩ := abs_le.1 hB
  have hsq : B ^ 2 ≤ 1 / 4 := by nlinarith
  have hX := mul_le_mul_of_nonneg_left hA (sq_nonneg X)
  have hY := mul_le_mul_of_nonneg_left hC (sq_nonneg Y)
  have hBY := mul_le_mul_of_nonneg_left hsq (sq_nonneg Y)
  nlinarith [sq_nonneg (49 / 50 * X + B * Y), sq_nonneg X, sq_nonneg Y]

/-- The straight motion to the coordinate `roundCoord` is injective on the disc. -/
theorem roundCoord_mix_injOn {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    InjOn (fun z => (1 - u) • z + u • roundCoord z) (Metric.closedBall 0 1) := by
  intro z hz w hw e
  rw [mem_closedBall_zero_iff] at hz hw
  obtain ⟨hz1, hz2⟩ := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  obtain ⟨hz3, hz4⟩ := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
  obtain ⟨hw1, hw2⟩ := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  obtain ⟨hw3, hw4⟩ := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  have e1 := congrArg Complex.re e
  have e2 := congrArg Complex.im e
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    roundCoord] at e1 e2
  set a := 4 + z.re with ha
  set c := 4 + w.re with hc
  have ha3 : 3 ≤ a := by linarith
  have hc3 : 3 ≤ c := by linarith
  have ha5 : a ≤ 5 := by linarith
  have hc5 : c ≤ 5 := by linarith
  set X := z.re - w.re with hX
  set Y := z.im - w.im with hY
  -- the scalar product of the displacement with its image is positive
  have key : X * (((a + (z.im ^ 2 - 1) / a) / 2) - ((c + (w.im ^ 2 - 1) / c) / 2)) +
      Y * (z.im / a - w.im / c) ≥ (X ^ 2 + Y ^ 2) / 100 := by
    have e : X * (((a + (z.im ^ 2 - 1) / a) / 2) - ((c + (w.im ^ 2 - 1) / c) / 2)) +
        Y * (z.im / a - w.im / c) =
        X ^ 2 * ((a * c + 1 - z.im ^ 2) / (2 * a * c)) +
          X * Y * (((z.im + w.im) * a - 2 * z.im) / (2 * a * c)) + Y ^ 2 * (1 / c) := by
      have hXa : X = a - c := by simp only [ha, hc, hX]; ring
      rw [hXa, hY]
      field_simp
      ring
    rw [e]
    have hA : (1 : ℝ) / 2 ≤ (a * c + 1 - z.im ^ 2) / (2 * a * c) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [sq_le_one_iff_abs_le_one _ |>.2 (abs_le.2 ⟨hz3, hz4⟩)]
    have hC : (1 : ℝ) / 5 ≤ 1 / c := one_div_le_one_div_of_le (by positivity) hc5
    have hBnum : |(z.im + w.im) * a - 2 * z.im| ≤ 2 * a + 2 := by
      have ha2 : 0 ≤ a - 2 := by linarith
      have ha0 : 0 ≤ a := by linarith
      rw [abs_le]
      constructor <;> linarith [mul_le_mul_of_nonneg_right hz3 ha2,
        mul_le_mul_of_nonneg_right hz4 ha2, mul_le_mul_of_nonneg_right hw3 ha0,
        mul_le_mul_of_nonneg_right hw4 ha0]
    have hB : |((z.im + w.im) * a - 2 * z.im) / (2 * a * c)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (show 0 < 2 * a * c by positivity), div_le_iff₀ (by positivity)]
      have hac : 3 * a ≤ c * a := mul_le_mul_of_nonneg_right hc3 (by linarith)
      linarith
    exact quadratic_lower hA hC hB
  have hzero : (1 - u) * (X ^ 2 + Y ^ 2) + u * ((X ^ 2 + Y ^ 2) / 100) ≤ 0 := by
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left key hu.1)) (le_of_eq ?_)
    simp only [hX, hY]
    linear_combination (z.re - w.re) * e1 + (z.im - w.im) * e2
  have hXY : X ^ 2 + Y ^ 2 = 0 := by nlinarith [sq_nonneg X, sq_nonneg Y, hu.1, hu.2]
  have hX0 : X = 0 := by nlinarith [sq_nonneg Y]
  have hY0 : Y = 0 := by nlinarith [sq_nonneg X]
  exact Complex.ext (by linarith) (by linarith)

namespace Config

variable {n : ℕ} {p : Fin n → ℂ}

/-- A family of maps of the cylinder that identify only congruent heights moves closed
configurations by a link homotopy. -/
theorem linkHomotopic_of_cylinderMaps {M : Type*} [TopologicalSpace M] (c : Config p)
    {G : ℝ → ℂ × ℝ → M} (hG : ContinuousOn (fun w : ℝ × ℂ × ℝ => G w.1 w.2) (univ ×ˢ cylinder))
    (hper : ∀ u i, G u (p i, 0) = G u (p i, 1))
    (hinj : ∀ u, ∀ x ∈ cylinder, ∀ y ∈ cylinder, G u x = G u y →
      x.1 = y.1 ∧ ∃ m : ℤ, x.2 = y.2 + m) :
    Knot.LinkHomotopic (fun i θ => G 0 (c.curve i (Int.fract (θ / (2 * π)))))
      fun i θ => G 1 (c.curve i (Int.fract (θ / (2 * π)))) := by
  have hmem : ∀ i s, c.curve i s ∈ cylinder := fun i s => by
    obtain ⟨t, ht⟩ : c.curve i s ∈ range (c.path i) := by
      rw [curve, ← Path.extend_range]; exact mem_range_self s
    exact ht ▸ c.mem i t
  refine ⟨fun i w => G w.1 (c.curve i (Int.fract (w.2 / (2 * π)))), fun i => ?_, fun i u t => ?_,
    fun i t => rfl, fun i t => rfl, fun u _ i j hij s t e => ?_⟩
  · have h : Continuous fun w : ℝ × ℝ => G w.1 (c.curve i w.2) :=
      hG.comp_continuous (f := fun w : ℝ × ℝ => (w.1, c.curve i w.2))
        (continuous_fst.prodMk ((Path.continuous_extend _).comp continuous_snd))
        fun w => ⟨mem_univ _, hmem i _⟩
    exact (ContinuousOn.comp_fract' (f := fun u s => G u (c.curve i s)) h.continuousOn fun u => by
      simpa [curve] using hper u i).comp
        (f := fun w : ℝ × ℝ => (w.1, w.2 / (2 * π))) (by fun_prop)
  · simp only [add_div, div_self (show (2 : ℝ) * π ≠ 0 by positivity), Int.fract_add_one]
  · obtain ⟨ez, hm⟩ := hinj u _ (hmem i _) _ (hmem j _) e
    refine hij (eq_of_toSphere_eq c (s := ⟨_, unitInterval.fract_mem (s / (2 * π))⟩)
      (t := ⟨_, unitInterval.fract_mem (t / (2 * π))⟩) ?_)
    rw [← curve_coe, ← curve_coe]
    exact toSphere_eq_iff.2 ⟨ez, hm⟩

/-- The closure of a configuration in the triangular torus. -/
def triangleClosure (c : Config p) (i : Fin n) (θ : ℝ) : ℝ × ℝ × ℝ :=
  torusPoint 1 (c.curve i (Int.fract (θ / (2 * π)))).1 (c.curve i (Int.fract (θ / (2 * π)))).2

/-- **The triangular torus closes configurations.** -/
theorem linkHomotopic_closure_triangleClosure (c : Config p) :
    Knot.LinkHomotopic c.closure fun i θ => spaceToSphere (c.triangleClosure i θ) := by
  let P : ℝ → I := projIcc 0 1 zero_le_one
  have hP : Continuous fun u => (P u : ℝ) := continuous_subtype_val.comp continuous_projIcc
  have hball : ∀ x ∈ cylinder, ‖x.1‖ ≤ 1 := fun x hx => mem_closedBall_zero_iff.1 hx.1
  have hρ : ∀ x ∈ cylinder, 4 + x.1.re ≠ 0 := fun x hx => by
    linarith [(abs_le.1 ((Complex.abs_re_le_norm x.1).trans (hball x hx))).1]
  have h1 := linkHomotopic_of_cylinderMaps c
    (G := fun u x => toSphere ((1 - (P u : ℝ)) • x.1 + (P u : ℝ) • roundCoord x.1) x.2) ?_ ?_ ?_
  have h2 := linkHomotopic_of_cylinderMaps c
    (G := fun u x => spaceToSphere (torusPoint (P u) x.1 x.2)) ?_ ?_ ?_
  · have hmem : ∀ i s, c.curve i s ∈ cylinder := fun i s => by
      obtain ⟨t, ht⟩ : c.curve i s ∈ range (c.path i) := by
        rw [curve, ← Path.extend_range]; exact mem_range_self s
      exact ht ▸ c.mem i t
    simp only [P, projIcc_left, projIcc_right, sub_zero, sub_self,
      zero_smul, one_smul, zero_add, add_zero] at h1 h2
    simp only [spaceToSphere_torusPoint_zero (hball _ (hmem _ _))] at h2
    simpa only [triangleClosure, ← closure_apply] using h1.trans h2
  · refine continuous_spaceToSphere.comp_continuousOn ?_
    have hg : Continuous fun w : ℝ × ℂ × ℝ => gaugeMix (P w.1) w.2.2 := by
      unfold gaugeMix gauge; fun_prop
    have hd : ∀ w ∈ (univ : Set ℝ) ×ˢ cylinder, gaugeMix (P w.1) w.2.2 ≠ 0 := fun w _ =>
      (gaugeMix_pos (P w.1).2 _).ne'
    have hA : ContinuousOn (fun w : ℝ × ℂ × ℝ => (4 + w.2.1.re) / gaugeMix (P w.1) w.2.2)
        (univ ×ˢ cylinder) :=
      (show Continuous fun w : ℝ × ℂ × ℝ => 4 + w.2.1.re by fun_prop).continuousOn.div
        hg.continuousOn hd
    exact (hA.mul (by fun_prop)).prodMk ((hA.mul (by fun_prop)).prodMk (by fun_prop))
  · intro u i
    simp [torusPoint, gaugeMix]
  · intro u x hx y hy e
    exact torusPoint_eq (P u).2 (hball x hx) (hball y hy) (spaceToSphere_injective e)
  · refine continuous_toSphere.comp_continuousOn (f := fun w : ℝ × ℂ × ℝ =>
      ((1 - (P w.1 : ℝ)) • w.2.1 + (P w.1 : ℝ) • roundCoord w.2.1, w.2.2)) ?_
    have h0 : ∀ w ∈ (univ : Set ℝ) ×ˢ cylinder, 4 + w.2.1.re ≠ 0 := fun w hw => hρ _ hw.2
    have hr : ContinuousOn (fun w : ℝ × ℂ × ℝ => roundCoord w.2.1) (univ ×ˢ cylinder) := by
      have hm : Continuous fun w : ℝ × ℝ => (⟨w.1, w.2⟩ : ℂ) :=
        Complex.equivRealProdCLM.symm.continuous
      refine hm.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
      · exact ContinuousOn.div_const (ContinuousOn.add (by fun_prop)
          (ContinuousOn.div (by fun_prop) (by fun_prop) h0)) _
      · exact ContinuousOn.div (by fun_prop) (by fun_prop) h0
    have hPw : Continuous fun w : ℝ × ℂ × ℝ => (P w.1 : ℝ) := hP.comp continuous_fst
    exact ((((continuous_const.sub hPw).smul (continuous_fst.comp continuous_snd)).continuousOn).add
      (hPw.continuousOn.smul hr)).prodMk (by fun_prop)
  · intro u i
    exact toSphere_eq_iff.2 ⟨rfl, -1, by simp⟩
  · intro u x hx y hy e
    obtain ⟨ez, hm⟩ := toSphere_eq_iff.1 e
    exact ⟨roundCoord_mix_injOn (P u).2 hx.1 hy.1 ez, hm⟩

end Config

end LinkHomotopy

end
