/-
Positive charts at the crossings of the torus with a finger.
-/
import Canon.Lemmas.FurtherNotions.SolidTorusFinger.Pieces

/-!
# The crossings of the torus with a finger

The graph `y = -cos x` crosses the horizontal circle at `π / 2` and `3π / 2` and the vertical one
at `-1`.  At each crossing a shear of the plane straightens the two curves.

## Main definitions

* `BorderedFloer.FingerTorus.crossingPoint`: the crossings.
* `BorderedFloer.FingerTorus.crossingChart`: the charts.

## Main results

* `BorderedFloer.FingerTorus.isStraightening_crossingChart`: they are positive.
* `BorderedFloer.FingerTorus.crossingChart_quarter`: the regions of their quarters.
-/

noncomputable section

open Set Metric Complex HeegaardFloer HeegaardFloer.AngleTorus BorderedFloer.AnalyticDiagramTest
open scoped Real

namespace BorderedFloer.FingerTorus

/-! ### Straightenings by shears -/

/-- Half the shear of the plane along the graph of a function, turned. -/
def shear (u : Circle) {g : ℝ → ℝ} (hg : Continuous g) : ℂ ≃ₜ ℂ where
  toFun w := u * (((w.re / 2 + g (w.im / 2) : ℝ) : ℂ) + ((w.im / 2 : ℝ) : ℂ) * I)
  invFun z := ((2 * (((u : ℂ)⁻¹ * z).re - g ((u : ℂ)⁻¹ * z).im) : ℝ) : ℂ) +
    ((2 * ((u : ℂ)⁻¹ * z).im : ℝ) : ℂ) * I
  left_inv w := by
    simp only [inv_mul_cancel_left₀ (Circle.coe_ne_zero u)]
    apply Complex.ext <;> simp <;> ring
  right_inv z := by
    refine (congrArg ((u : ℂ) * ·) ?_).trans (mul_inv_cancel_left₀ (Circle.coe_ne_zero u) z)
    beta_reduce
    generalize (u : ℂ)⁻¹ * z = v
    apply Complex.ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {u : Circle} {g : ℝ → ℝ} (hg : Continuous g)

/-- Its value. -/
theorem shear_apply (w : ℂ) : shear u hg w =
    u * (((w.re / 2 + g (w.im / 2) : ℝ) : ℂ) + ((w.im / 2 : ℝ) : ℂ) * I) := rfl

/-- Its coordinates. -/
theorem shear_re_im (w : ℂ) :
    (shear u hg w).re = (u : ℂ).re * (w.re / 2 + g (w.im / 2)) - (u : ℂ).im * (w.im / 2) ∧
      (shear u hg w).im = (u : ℂ).re * (w.im / 2) + (u : ℂ).im * (w.re / 2 + g (w.im / 2)) := by
  rw [shear_apply]
  generalize w.re / 2 + g (w.im / 2) = a
  generalize w.im / 2 = b
  simp

/-- It is smooth with positive determinant where the function is smooth. -/
theorem contDiffOn_shear (hs : ContDiffOn ℝ 1 g (Ioo (-(1 / 2)) (1 / 2))) :
    ContDiffOn ℝ 1 (shear u hg) (ball 0 1) ∧
      ContDiffOn ℝ 1 (shear u hg).symm (shear u hg '' ball 0 1) ∧
      ∀ w ∈ ball (0 : ℂ) 1, 0 < (fderiv ℝ (shear u hg) w).det := by
  have hre : ContDiff ℝ 1 fun w : ℂ => w.re := reCLM.contDiff
  have him : ContDiff ℝ 1 fun w : ℂ => w.im := imCLM.contDiff
  have hof : ContDiff ℝ 1 fun x : ℝ => (x : ℂ) := ofRealCLM.contDiff
  have hI : ∀ w ∈ ball (0 : ℂ) 1, w.im / 2 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := fun w hw => by
    obtain ⟨h1, h2⟩ := abs_lt.1 ((Complex.abs_im_le_norm w).trans_lt (mem_ball_zero_iff.1 hw))
    constructor <;> linarith
  have h1 : ContDiffOn ℝ 1 (fun w : ℂ => g (w.im / 2)) (ball 0 1) :=
    hs.comp (him.div_const 2).contDiffOn hI
  refine ⟨?_, ?_, fun w hw => ?_⟩
  · exact contDiffOn_const.mul ((hof.comp_contDiffOn ((hre.div_const 2).contDiffOn.add h1)).add
      ((hof.comp (him.div_const 2)).contDiffOn.mul contDiffOn_const))
  · have hm : ContDiff ℝ 1 fun z : ℂ => ((u : ℂ)⁻¹ * z) := contDiff_const.mul contDiff_id
    have h2 : ContDiffOn ℝ 1 (fun z : ℂ => g ((u : ℂ)⁻¹ * z).im) (shear u hg '' ball 0 1) := by
      refine hs.comp (him.comp hm).contDiffOn ?_
      rintro _ ⟨w, hw, rfl⟩
      simp only [shear_apply, inv_mul_cancel_left₀ (Circle.coe_ne_zero u)]
      simpa using hI w hw
    exact (hof.comp_contDiffOn (contDiffOn_const.mul ((hre.comp hm).contDiffOn.sub h2))).add
      ((hof.comp_contDiffOn (contDiffOn_const.mul (him.comp hm).contDiffOn)).mul contDiffOn_const)
  · have hg' : HasDerivAt g (deriv g (w.im / 2)) (w.im / 2) :=
      ((hs.differentiableOn one_ne_zero).differentiableAt (Ioo_mem_nhds (hI w hw).1
        (hI w hw).2)).hasDerivAt
    have hd : HasFDerivAt (shear u hg) (reCLM.smulRight ((u : ℂ) * (1 / 2)) +
        imCLM.smulRight ((u : ℂ) * (((deriv g (w.im / 2) : ℝ) : ℂ) / 2 + I / 2))) w := by
      have k1 : HasFDerivAt (fun w : ℂ => w.re / 2) ((2⁻¹ : ℝ) • reCLM) w :=
        reCLM.hasFDerivAt.mul_const _
      have k2 : HasFDerivAt (fun w : ℂ => w.im / 2) ((2⁻¹ : ℝ) • imCLM) w :=
        imCLM.hasFDerivAt.mul_const _
      have k3 := k1.fun_add (hg'.comp_hasFDerivAt w k2)
      refine (((ofRealCLM.hasFDerivAt.comp w k3).fun_add
        ((ofRealCLM.hasFDerivAt.comp w k2).mul_const I)).const_mul (u : ℂ)).congr_fderiv ?_
      ext v
      simp
      ring
    rw [hd.fderiv, FloerAnalysis.det_reCLM_smulRight_add]
    have hu : (starRingEnd ℂ) (u : ℂ) * u = 1 := by
      rw [Complex.conj_mul', Circle.norm_coe]; simp
    rw [map_mul, mul_mul_mul_comm, hu]
    simp

/-- The inverse of a homeomorphism of the plane after the chart at a point, over the unit disc. -/
def straighten (p : AngleTorus) (F : ℂ ≃ₜ ℂ) : OpenPartialHomeomorph AngleTorus ℂ :=
  (((AngleTorus.chart p).transHomeomorph F.symm).symm.restrOpen (ball 0 1) isOpen_ball).symm

variable {p : AngleTorus} {F : ℂ ≃ₜ ℂ}

/-- It is a positive chart if the homeomorphism is smooth with positive determinant there. -/
theorem isStraightening_straighten (h0 : F 0 = 0)
    (hF : ∀ w ∈ ball (0 : ℂ) 1, F w ∈ (AngleTorus.chart p).target)
    (hs : ContDiffOn ℝ 1 F (ball 0 1)) (hs' : ContDiffOn ℝ 1 F.symm (F '' ball 0 1))
    (hdet : ∀ w ∈ ball (0 : ℂ) 1, 0 < (fderiv ℝ F w).det) :
    FloerAnalysis.IsStraightening 1 p (straighten p F) := by
  have hp : p ∈ (AngleTorus.chart p).source := mem_chart_source ℂ p
  have hp0 : AngleTorus.chart p p = 0 := by
    rw [AngleTorus.chart_apply, angleChart_apply, angleChart_apply, div_self', div_self']
    simp
  have hsymm : ∀ w ∈ ball (0 : ℂ) 1, AngleTorus.chart p ((straighten p F).symm w) = F w :=
    fun w hw => (AngleTorus.chart p).right_inv (hF w hw)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact inter_eq_right.2 hF
  · refine ⟨hp, ?_⟩
    show F.symm (AngleTorus.chart p p) ∈ ball (0 : ℂ) 1
    rw [hp0, ← h0, F.symm_apply_apply, h0]
    simp
  · show F.symm (AngleTorus.chart p p) = 0
    rw [hp0, ← h0, F.symm_apply_apply, h0]
  · exact inter_subset_left
  · exact hs.congr hsymm
  · refine (hs'.mono ?_).congr ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨_, hq.2, F.apply_symm_apply _⟩
    · rintro _ ⟨q, hq, rfl⟩
      show F.symm (AngleTorus.chart p ((AngleTorus.chart p).symm (AngleTorus.chart p q))) = _
      rw [(AngleTorus.chart p).left_inv hq.1]
      rfl
  · intro w hw
    have : AngleTorus.chart p ∘ (straighten p F).symm =ᶠ[nhds w] F := by
      filter_upwards [isOpen_ball.mem_nhds hw] with v hv using hsymm v hv
    exact (hdet w hw).trans_eq (congrArg _ this.fderiv_eq.symm)

/-! ### The three crossings -/

/-- The crossings: the first and the last with the horizontal circle, at the angles `π / 2` and
`3π / 2`, and between them the one with the vertical circle, at the angle `-1`. -/
def crossingPoint : Fin 3 → AngleTorus :=
  ![AngleTorus.mk (Circle.exp (π / 2)) 1, AngleTorus.mk 1 (Circle.exp (-1)),
    AngleTorus.mk (Circle.exp (3 * π / 2)) 1]

/-- The point of the plane with given straightened coordinates. -/
def chartPoint (w : ℂ) : Fin 3 → ℂ :=
  ![⟨π / 2 + (w.re / 2 + Real.arcsin (w.im / 2)), w.im / 2⟩,
    ⟨-(w.im / 2), w.re / 2 - Real.cos (w.im / 2)⟩,
    ⟨3 * π / 2 + (w.re / 2 - Real.arcsin (w.im / 2)), w.im / 2⟩]

/-- The charts. -/
def crossingChart : Fin 3 → OpenPartialHomeomorph AngleTorus ℂ :=
  ![straighten (crossingPoint 0) (shear 1 Real.continuous_arcsin),
    straighten (crossingPoint 1) (shear (Circle.exp (π / 2))
      (by fun_prop : Continuous fun t => 1 - Real.cos t)),
    straighten (crossingPoint 2) (shear 1 Real.continuous_arcsin.neg)]

/-- The inverse of a chart in the plane. -/
theorem crossingChart_symm (c : Fin 3) (w : ℂ) :
    (crossingChart c).symm w = proj (chartPoint w c) := by
  have key : ∀ (a b : ℝ) (z : ℂ), AngleTorus.mk (Circle.exp a * Circle.exp z.re)
      (Circle.exp b * Circle.exp z.im) = proj ⟨a + z.re, b + z.im⟩ := fun a b z => by
    rw [← Circle.exp_add, ← Circle.exp_add]
    rfl
  have h1 : (1 : Circle) = Circle.exp 0 := Circle.exp_zero.symm
  have hI : ((Circle.exp (π / 2) : Circle) : ℂ) = I := by
    rw [Circle.coe_exp, ofReal_div, ofReal_ofNat, exp_pi_div_two_mul_I]
  fin_cases c
  · refine (congrArg (fun u => AngleTorus.mk _ (u * _)) h1).trans ((key (π / 2) 0 _).trans
      (congrArg proj (Complex.ext ?_ ?_))) <;> simp [shear_re_im, chartPoint]
  · obtain ⟨e1, e2⟩ := shear_re_im (u := Circle.exp (π / 2))
      (show Continuous fun t => 1 - Real.cos t by fun_prop) w
    rw [hI, I_re, I_im, zero_mul, one_mul] at e1 e2
    refine (congrArg (fun u => AngleTorus.mk (u * _) _) h1).trans ((key 0 (-1) _).trans
      (congrArg proj (Complex.ext ((zero_add _).trans (e1.trans (zero_sub _)))
        ((congrArg (-1 + ·) e2).trans ?_))))
    show -1 + (0 + (w.re / 2 + (1 - Real.cos (w.im / 2)))) = w.re / 2 - Real.cos (w.im / 2)
    ring
  · refine (congrArg (fun u => AngleTorus.mk _ (u * _)) h1).trans ((key (3 * π / 2) 0 _).trans
      (congrArg proj (Complex.ext ?_ ?_))) <;> simp [shear_re_im, chartPoint, sub_eq_add_neg]

/-- The chart followed by a shear is a positive chart. -/
theorem isStraightening_shear (p : AngleTorus) (h0 : g 0 = 0) (hb : ∀ t, |g t| ≤ 2)
    (hs : ContDiffOn ℝ 1 g (Ioo (-(1 / 2)) (1 / 2))) :
    FloerAnalysis.IsStraightening 1 p (straighten p (shear u hg)) := by
  obtain ⟨h1, h2, h3⟩ := contDiffOn_shear (u := u) hg hs
  refine isStraightening_straighten (by simp [shear_apply, h0]) (fun w hw => ?_) h1 h2 h3
  rw [mem_ball_zero_iff] at hw
  have hn : ‖shear u hg w‖ < π := by
    rw [shear_apply, norm_mul, Circle.norm_coe, one_mul]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have k1 := abs_add_le (w.re / 2) (g (w.im / 2))
    have k2 := hb (w.im / 2)
    have k3 := Complex.abs_re_le_norm w
    have k4 := Complex.abs_im_le_norm w
    rw [abs_div, abs_two] at *
    linarith [Real.pi_gt_three]
  have k5 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hn)
  have k6 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hn)
  exact ⟨k5, k6⟩

/-- The charts are positive. -/
theorem isStraightening_crossingChart (c : Fin 3) :
    FloerAnalysis.IsStraightening 1 (crossingPoint c) (crossingChart c) := by
  have hπ := Real.pi_lt_four
  have ha : ∀ t, |Real.arcsin t| ≤ 2 := fun t => abs_le.2
    ⟨by linarith [Real.neg_pi_div_two_le_arcsin t], by linarith [Real.arcsin_le_pi_div_two t]⟩
  have hs : ContDiffOn ℝ 1 Real.arcsin (Ioo (-(1 / 2)) (1 / 2)) := fun t ht =>
    (Real.contDiffAt_arcsin (by linarith [ht.1]) (by linarith [ht.2])).contDiffWithinAt
  fin_cases c
  · exact isStraightening_shear _ _ Real.arcsin_zero ha hs
  · exact isStraightening_shear _ _ (by simp) (fun t => abs_le.2
      ⟨by linarith [Real.cos_le_one t], by linarith [Real.neg_one_le_cos t]⟩)
      (contDiff_const.sub Real.contDiff_cos).contDiffOn
  · exact isStraightening_shear _ _ (by simp) (fun t => (abs_neg _).trans_le (ha t)) hs.neg

/-- The sine of the angle of a number, moved a little, is on the side of the move. -/
theorem sine_side {r t : ℝ} (hr : |r| < 1 / 2) (ht : |t| < 1 / 2) :
    |r + Real.arcsin t| < π / 2 ∧ (t < Real.sin (r + Real.arcsin t) ↔ 0 < r) ∧
      (Real.sin (r + Real.arcsin t) < t ↔ r < 0) := by
  have hπ := Real.pi_gt_three
  obtain ⟨r1, r2⟩ := abs_lt.1 hr
  obtain ⟨t1, t2⟩ := abs_lt.1 ht
  have h6 := Real.sin_pi_div_six
  have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1 : Real.arcsin t ≤ π / 6 :=
    (Real.arcsin_le_iff_le_sin ht' ⟨by linarith, by linarith⟩).2 (by linarith)
  have h2 : -(π / 6) ≤ Real.arcsin t :=
    (Real.le_arcsin_iff_sin_le ⟨by linarith, by linarith⟩ ht').2 (by rw [Real.sin_neg]; linarith)
  have m : r + Real.arcsin t ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩,
    (Real.arcsin_lt_iff_lt_sin ht' m).symm.trans (lt_add_iff_pos_left _),
    (Real.lt_arcsin_iff_sin_lt m ht').symm.trans (add_lt_iff_neg_right _)⟩

variable {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
include hw

/-- The point of the plane lies on the side of the graph that its first straightened coordinate
says. -/
theorem chartPoint_side : (∀ c, |(chartPoint w c).im| < 3 / 2) ∧
    ((chartPoint w 0).re ∈ Ioo 0 π ∧ (chartPoint w 2).re ∈ Ioo π (2 * π)) ∧
    ((chartPoint w 0).im < -Real.cos (chartPoint w 0).re ↔ 0 < w.re) ∧
    (-Real.cos (chartPoint w 0).re < (chartPoint w 0).im ↔ w.re < 0) ∧
    ((chartPoint w 1).im < -Real.cos (chartPoint w 1).re ↔ w.re < 0) ∧
    (-Real.cos (chartPoint w 1).re < (chartPoint w 1).im ↔ 0 < w.re) ∧
    ((chartPoint w 2).im < -Real.cos (chartPoint w 2).re ↔ w.re < 0) ∧
    (-Real.cos (chartPoint w 2).re < (chartPoint w 2).im ↔ 0 < w.re) ∧
    (chartPoint w 1).im < 0 := by
  rw [mem_ball_zero_iff] at hw
  have hπ := Real.pi_gt_three
  have hr : |w.re / 2| < 1 / 2 := by
    rw [abs_div, abs_two]
    linarith [Complex.abs_re_le_norm w]
  have hi : |w.im / 2| < 1 / 2 := by
    rw [abs_div, abs_two]
    linarith [Complex.abs_im_le_norm w]
  obtain ⟨a1, a2, a3⟩ := sine_side hr hi
  obtain ⟨b1, b2, b3⟩ := sine_side (r := -(w.re / 2)) (by rwa [abs_neg]) hi
  obtain ⟨a4, a5⟩ := abs_lt.1 a1
  obtain ⟨b4, b5⟩ := abs_lt.1 b1
  obtain ⟨r1, r2⟩ := abs_lt.1 hr
  obtain ⟨i1, i2⟩ := abs_lt.1 hi
  have e0 : -Real.cos (chartPoint w 0).re = Real.sin (w.re / 2 + Real.arcsin (w.im / 2)) := by
    show -Real.cos (π / 2 + _) = _
    rw [add_comm, Real.cos_add_pi_div_two, neg_neg]
  have e2 : -Real.cos (chartPoint w 2).re = Real.sin (-(w.re / 2) + Real.arcsin (w.im / 2)) := by
    show -Real.cos (3 * π / 2 + (w.re / 2 - Real.arcsin (w.im / 2))) = _
    rw [← Real.cos_sub_pi, show 3 * π / 2 + (w.re / 2 - Real.arcsin (w.im / 2)) - π =
      w.re / 2 - Real.arcsin (w.im / 2) + π / 2 by ring, Real.cos_add_pi_div_two, ← Real.sin_neg]
    congr 1
    ring
  have e1 : -Real.cos (chartPoint w 1).re = -Real.cos (w.im / 2) := by
    show -Real.cos (-(w.im / 2)) = _
    rw [Real.cos_neg]
  have hc := Real.one_sub_sq_div_two_le_cos (x := w.im / 2)
  have hc1 := Real.cos_le_one (w.im / 2)
  have hc2 : 7 / 8 ≤ Real.cos (w.im / 2) := by nlinarith
  have f1 : (chartPoint w 1).im = w.re / 2 - Real.cos (w.im / 2) := rfl
  rw [e0, e1, e2, f1]
  refine ⟨fun c => ?_, ⟨⟨?_, ?_⟩, ?_, ?_⟩, a2.trans (by simp), a3.trans (by
    constructor <;> intro h <;> linarith), by constructor <;> intro h <;> linarith,
    by constructor <;> intro h <;> linarith, b2.trans (by constructor <;> intro h <;> linarith),
    b3.trans (by constructor <;> intro h <;> linarith), by linarith⟩
  · fin_cases c
    · exact hi.trans (by norm_num)
    · show |w.re / 2 - Real.cos (w.im / 2)| < 3 / 2
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · exact hi.trans (by norm_num)
  · show 0 < π / 2 + _
    linarith
  · show π / 2 + _ < π
    linarith
  · show π < 3 * π / 2 + _
    linarith
  · show 3 * π / 2 + _ < 2 * π
    linarith

/-- In the plane the curves are the axes of the straightened coordinates. -/
theorem proj_chartPoint_mem (c : Fin 3) :
    (proj (chartPoint w c) ∈ fingerTorus.alphaSet ↔ w.im = 0) ∧
      (proj (chartPoint w c) ∈ fingerTorus.betaSet ↔ w.re = 0) := by
  obtain ⟨h1, h2, a1, a2, b1, b2, c1, c2, h3⟩ := chartPoint_side hw
  have hπ := Real.pi_gt_three
  obtain ⟨i1, i2⟩ := abs_lt.1 (h1 c)
  have k1 := Real.neg_one_le_cos (chartPoint w c).re
  have k2 := Real.cos_le_one (chartPoint w c).re
  have e1 : Circle.exp (chartPoint w c).im = 1 ↔ (chartPoint w c).im = 0 :=
    ⟨fun h => eq_of_exp_eq (h.trans Circle.exp_zero.symm) (abs_lt.2 ⟨by linarith, by linarith⟩),
      fun h => by rw [h, Circle.exp_zero]⟩
  have e2 : Circle.exp (chartPoint w c).im = Circle.exp (-Real.cos (chartPoint w c).re) ↔
      (chartPoint w c).im = -Real.cos (chartPoint w c).re :=
    ⟨fun h => eq_of_exp_eq h (abs_lt.2 ⟨by linarith, by linarith⟩), fun h => by rw [← h]⟩
  have e3 : ∀ {x : ℝ}, 0 < x → x < 2 * π → Circle.exp x ≠ 1 := fun {x} h0 h1 h =>
    h0.ne' (eq_of_exp_eq (h.trans Circle.exp_zero.symm) (abs_lt.2 ⟨by linarith, by linarith⟩))
  have hα : proj (chartPoint w c) ∈ fingerTorus.alphaSet ↔
      Circle.exp (chartPoint w c).re = 1 ∨ (chartPoint w c).im = 0 :=
    (mem_curves _).1.trans (or_congr_right e1)
  have hβ : proj (chartPoint w c) ∈ fingerTorus.betaSet ↔
      (chartPoint w c).im = -Real.cos (chartPoint w c).re := by
    rw [(mem_curves _).2, ← e2]
    show Circle.exp _ = Circle.exp (-((Circle.exp (chartPoint w c).re : Circle) : ℂ).re) ↔ _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hw' := (Complex.abs_im_le_norm w).trans_lt (mem_ball_zero_iff.1 hw)
  have half : w.im / 2 = 0 ↔ w.im = 0 := by simp
  have tri : ∀ {x y r : ℝ}, (x < y ↔ 0 < r) → (y < x ↔ r < 0) → (x = y ↔ r = 0) :=
    fun h h' => ⟨fun e => le_antisymm (not_lt.1 fun k => (h.2 k).ne e)
        (not_lt.1 fun k => (h'.2 k).ne' e), fun e => le_antisymm (not_lt.1 fun k => (h'.1 k).ne e)
          (not_lt.1 fun k => (h.1 k).ne' e)⟩
  rw [hα, hβ]
  fin_cases c
  · exact ⟨(or_iff_right (e3 h2.1.1 (by linarith [h2.1.2]))).trans half, tri a1 a2⟩
  · refine ⟨(or_iff_left h3.ne).trans ⟨fun h => half.1 (neg_eq_zero.1 ?_), fun h => ?_⟩,
      eq_comm.trans (tri b2 b1)⟩
    · exact eq_of_exp_eq ((h : Circle.exp (-(w.im / 2)) = 1).trans Circle.exp_zero.symm) (by
        rw [sub_zero, abs_neg, abs_div, abs_two]
        linarith)
    · show Circle.exp (-(w.im / 2)) = 1
      rw [half.2 h, neg_zero, Circle.exp_zero]
  · exact ⟨(or_iff_right (e3 (by linarith [h2.2.1]) h2.2.2)).trans half, eq_comm.trans (tri c2 c1)⟩

omit hw

/-- The regions near the three curves. -/
theorem proj_mem_piece {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 2 * π) (hz : |z.im| < 3 / 2) :
    (-Real.cos z.re < z.im → z.im < 0 → z.re < π → proj z ∈ proj '' piece (some 0)) ∧
      (-Real.cos z.re < z.im → z.im < 0 → π ≤ z.re → proj z ∈ proj '' piece (some 1)) ∧
      (0 < z.im → z.im < -Real.cos z.re → proj z ∈ proj '' piece (some 2)) ∧
      (0 < z.im → -Real.cos z.re < z.im → proj z ∈ proj '' piece none) ∧
      (z.im < 0 → z.im < -Real.cos z.re → proj z ∈ proj '' piece none) := by
  obtain ⟨k0, k1, k2, k3⟩ := mem_piece_of_lt h0 h1
  have hπ := Real.pi_gt_three
  obtain ⟨i1, i2⟩ := abs_lt.1 hz
  have hm := max_le zero_le_one (Real.cos_le_one z.re)
  refine ⟨fun a b c => ⟨z, k0 a b c, rfl⟩, fun a b c => ⟨z, k1 a b c, rfl⟩,
    fun a b => ⟨z, k2 a b, rfl⟩, fun a b => ⟨z, k3 a b (by linarith), rfl⟩, fun a b => ?_⟩
  refine ⟨⟨z.re, z.im + 2 * π⟩, (mem_piece_of_lt (z := ⟨z.re, z.im + 2 * π⟩) h0 h1).2.2.2
    (by show 0 < z.im + 2 * π; linarith)
    (by show -Real.cos z.re < z.im + 2 * π; linarith [Real.neg_one_le_cos z.re]) ?_,
    Prod.ext rfl (Circle.periodic_exp _)⟩
  show z.im + 2 * π < 2 * π - max 0 (Real.cos z.re)
  linarith [max_lt (show 0 < -z.im by linarith) (show Real.cos z.re < -z.im by linarith)]

/-- The regions of the quarters. -/
def quarter (c : Fin 3) (j : ZMod 4) : Option (Fin 3) :=
  (![![some 2, none, some 0, none], ![some 1, none, none, some 0],
    ![none, some 2, none, some 1]] : Fin 3 → Fin 4 → Option (Fin 3)) c j

/-- The four quarters of a chart are in these regions. -/
theorem proj_chartPoint_mem_piece {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (c : Fin 3) :
    (0 < w.re → 0 < w.im → proj (chartPoint w c) ∈ proj '' piece (quarter c 0)) ∧
      (w.re < 0 → 0 < w.im → proj (chartPoint w c) ∈ proj '' piece (quarter c 1)) ∧
      (w.re < 0 → w.im < 0 → proj (chartPoint w c) ∈ proj '' piece (quarter c 2)) ∧
      (0 < w.re → w.im < 0 → proj (chartPoint w c) ∈ proj '' piece (quarter c 3)) := by
  have hπ := Real.pi_gt_three
  obtain ⟨h1, ⟨⟨h4, h5⟩, h6, h7⟩, a1, a2, b1, b2, c1, c2, h3⟩ := chartPoint_side hw
  fin_cases c
  · obtain ⟨k0, k1, k2, k3, k4⟩ := proj_mem_piece h4 (by linarith) (h1 0)
    have e : (chartPoint w 0).im = w.im / 2 := rfl
    exact ⟨fun r i => k2 (by linarith) (a1.2 r), fun r i => k3 (by linarith) (a2.2 r),
      fun r i => k0 (a2.2 r) (by linarith) h5, fun r i => k4 (by linarith) (a1.2 r)⟩
  · have hi := abs_lt.1 ((Complex.abs_im_le_norm w).trans_lt (mem_ball_zero_iff.1 hw))
    have e : (chartPoint w 1).re = -(w.im / 2) := rfl
    have hs : proj (chartPoint w 1) = proj ⟨(chartPoint w 1).re + 2 * π, (chartPoint w 1).im⟩ :=
      Prod.ext (Circle.periodic_exp _).symm rfl
    have hc : Real.cos ((chartPoint w 1).re + 2 * π) = Real.cos (chartPoint w 1).re :=
      Real.cos_add_two_pi _
    refine ⟨fun r i => ?_, fun r i => ?_, fun r i => ?_, fun r i => ?_⟩
    · exact hs ▸ (proj_mem_piece (z := ⟨(chartPoint w 1).re + 2 * π, (chartPoint w 1).im⟩)
        (by show 0 < _ + _; linarith) (by show _ + _ < _; linarith) (h1 1)).2.1
        (by rw [hc]; exact b2.2 r) h3 (by show _ ≤ _ + _; linarith)
    · exact hs ▸ (proj_mem_piece (z := ⟨(chartPoint w 1).re + 2 * π, (chartPoint w 1).im⟩)
        (by show 0 < _ + _; linarith) (by show _ + _ < _; linarith) (h1 1)).2.2.2.2 h3
        (by rw [hc]; exact b1.2 r)
    · exact (proj_mem_piece (by linarith) (by linarith) (h1 1)).2.2.2.2 h3 (b1.2 r)
    · exact (proj_mem_piece (by linarith) (by linarith) (h1 1)).1 (b2.2 r) h3 (by linarith)
  · obtain ⟨k0, k1, k2, k3, k4⟩ := proj_mem_piece (by linarith) h7 (h1 2)
    have e : (chartPoint w 2).im = w.im / 2 := rfl
    exact ⟨fun r i => k3 (by linarith) (c2.2 r), fun r i => k2 (by linarith) (c1.2 r),
      fun r i => k4 (by linarith) (c1.2 r), fun r i => k1 (c2.2 r) (by linarith) h6.le⟩

/-- The middles of the quarters are in the regions. -/
theorem crossingChart_quarter (c : Fin 3) (j : ZMod 4) :
    (crossingChart c).symm ((1 + I) / 2 * I ^ j.val) ∈ proj '' piece (quarter c j) := by
  have hw := mem_ball_zero_iff.2 (FloerAnalysis.CornerChart.middle_mem_sector j).1
  obtain ⟨k0, k1, k2, k3⟩ := proj_chartPoint_mem_piece hw c
  rw [crossingChart_symm]
  have hj : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  rcases hj j with rfl | rfl | rfl | rfl
  · exact k0 (by simp) (by simp)
  · exact k1 (by simp [h1]) (by simp [h1])
  · exact k2 (by simp [h2, I_sq]) (by simp [h2, I_sq])
  · exact k3 (by simp [h3, I_pow_three]) (by simp [h3, I_pow_three])

end BorderedFloer.FingerTorus
