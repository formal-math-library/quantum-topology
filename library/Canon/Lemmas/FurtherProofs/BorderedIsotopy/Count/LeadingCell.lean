/-
The small bigon of a finger as a cell.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.Cell
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.LeadingIndex

/-!
# The cell of the small bigon

The closed unit disc is mapped onto the small bigon, its lower half circle to the line of the
α-curves and its upper one to the parabola.

## Main definitions

* `BorderedFloer.Isotopy.BirthDisc.IsFinger.cell`: the cell.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer FloerAnalysis FloerTheory.BorderedNice

noncomputable section

namespace BorderedFloer.Isotopy.BirthDisc

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {D : BirthDisc H}

/-- The two generators of a pair differ in the crossings of the finger. -/
theorem IsFinger.swapSet_sdiff (hD : D.IsFinger) (x : D.PairIndex) :
    D.swapSet x.1.1 \ x.1.1 = {D.corner (-1)} ∧ x.1.1 \ D.swapSet x.1.1 = {D.corner 1} := by
  have h1 := hD.corner_notMem x.1.2 x.2
  have h2 : D.corner 1 ∉ D.swapSet x.1.1 := fun h => h1 (corner_mem_swapSet_iff.1.1 h)
  have h3 := (corner_mem_swapSet_iff (D := D)).2.2 x.2
  constructor
  · refine Subset.antisymm (fun a ha => ?_) (singleton_subset_iff.2 ⟨h3, h1⟩)
    by_contra h
    exact ha.2 ((mem_swapSet_iff (by rintro rfl; exact h2 ha.1) h).1 ha.1)
  · refine Subset.antisymm (fun a ha => ?_) (singleton_subset_iff.2 ⟨x.2, h2⟩)
    by_contra h
    exact ha.2 ((mem_swapSet_iff h (by rintro rfl; exact h1 ha.1)).2 ha.1)

/-- The closed disc onto the small bigon, in the plane. -/
def bend (z : ℂ) : ℂ :=
  z.re + ((1 + (1 - z.re ^ 2 + z.im * √(1 - z.re ^ 2)) / 2 : ℝ) : ℂ) * Complex.I

/-- Its coordinates. -/
theorem bend_re_im (z : ℂ) : (bend z).re = z.re ∧
    (bend z).im = 1 + (1 - z.re ^ 2 + z.im * √(1 - z.re ^ 2)) / 2 := by
  have hri : ∀ x y : ℝ, ((x : ℂ) + y * Complex.I).re = x ∧ ((x : ℂ) + y * Complex.I).im = y :=
    fun x y => by simp
  exact hri _ _

/-- It is continuous. -/
theorem continuous_bend : Continuous bend := by
  unfold bend
  fun_prop

/-- It is injective. -/
theorem injOn_bend : InjOn bend (closedBall 0 1) := fun z hz w hw h => by
  have hsq : ∀ v ∈ closedBall (0 : ℂ) 1, v.im ^ 2 ≤ 1 - v.re ^ 2 := fun v hv => by
    have h1 := (sq_le_one_iff₀ (norm_nonneg v)).2 (mem_closedBall_zero_iff.1 hv)
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    nlinarith
  have h1 : z.re = w.re := by rw [← (bend_re_im z).1, h, (bend_re_im w).1]
  have h2 := congrArg Complex.im h
  rw [(bend_re_im z).2, (bend_re_im w).2, ← h1] at h2
  refine Complex.ext h1 ?_
  by_cases h0 : √(1 - z.re ^ 2) = 0
  · have h3 := Real.sqrt_eq_zero'.1 h0
    have h4 := hsq z hz
    have h5 := hsq w hw
    rw [← h1] at h5
    rw [pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (h4.trans h3) (sq_nonneg _)),
      pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (h5.trans h3) (sq_nonneg _))]
  · exact mul_right_cancel₀ h0 (by linarith)

/-- The open disc goes onto the small bigon. -/
theorem bend_image :
    bend '' ball 0 1 = {z | z.re ∈ Ioo (-1 : ℝ) 1 ∧ 1 < z.im ∧ z.im < 2 - z.re ^ 2} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h1 := (sq_lt_one_iff₀ (norm_nonneg z)).2 (mem_ball_zero_iff.1 hz)
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    obtain ⟨h2, h3⟩ := bend_re_im z
    have h4 : 0 < 1 - z.re ^ 2 := by nlinarith [sq_nonneg z.im]
    have h5 := Real.sqrt_pos.2 h4
    have h6 := Real.sq_sqrt h4.le
    have h7 : |z.im| < √(1 - z.re ^ 2) := Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; nlinarith)
    have h8 := abs_lt.1 h7
    refine ⟨?_, ?_, ?_⟩
    · rw [h2]
      exact abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (by linarith))
    · rw [h3]
      nlinarith
    · rw [h3, h2]
      nlinarith
  · rintro ⟨h1, h2, h3⟩
    have h4 : 0 < 1 - w.re ^ 2 := by nlinarith [h1.1, h1.2]
    have h5 := Real.sqrt_pos.2 h4
    have h6 := Real.sq_sqrt h4.le
    set r := √(1 - w.re ^ 2)
    refine ⟨⟨w.re, (2 * (w.im - 1) - r ^ 2) / r⟩, ?_, ?_⟩
    · rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm,
        Complex.normSq_apply]
      have h7 : ((2 * (w.im - 1) - r ^ 2) / r) ^ 2 < r ^ 2 := by
        rw [div_pow, div_lt_iff₀ (by positivity)]
        nlinarith
      nlinarith
    · obtain ⟨h8, h9⟩ := bend_re_im ⟨w.re, (2 * (w.im - 1) - r ^ 2) / r⟩
      refine Complex.ext h8 (h9.trans ?_)
      simp only
      rw [div_mul_cancel₀ _ h5.ne', ← h6]
      ring

/-- The unit circle goes to the line and to the parabola. -/
theorem bend_circlePoint (t : ℝ) : (bend (circlePoint t)).re = Real.cos t ∧
    (bend (circlePoint t)).im = 1 + (Real.sin t ^ 2 + Real.sin t * |Real.sin t|) / 2 := by
  obtain ⟨h1, h2⟩ := bend_re_im (circlePoint t)
  have h3 : (circlePoint t).re = Real.cos t := Complex.exp_ofReal_mul_I_re t
  have h4 : (circlePoint t).im = Real.sin t := Complex.exp_ofReal_mul_I_im t
  rw [h1, h2, h3, h4, show 1 - Real.cos t ^ 2 = Real.sin t ^ 2 by
    linarith [Real.sin_sq_add_cos_sq t], Real.sqrt_sq_eq_abs]
  exact ⟨rfl, rfl⟩

/-- The corners of the circle. -/
theorem symm_bend_eq_corner {t : ℝ} (h : Real.sin t = 0) :
    D.chart.symm (bend (circlePoint t)) = D.corner (Real.cos t) := by
  obtain ⟨h1, h2⟩ := bend_circlePoint t
  refine congrArg D.chart.symm (Complex.ext ?_ ?_)
  · rw [h1, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero]
  · rw [h2, h]
    simp

/-- **The cell.** -/
def IsFinger.cell (hD : D.IsFinger) (x : D.PairIndex) :
    Cell H (hD.unpair (.inr x)) x.1 [] D.bigonDomain where
  sides := 1
  sides_eq := .inl rfl
  param z := D.chart.symm (bend z)
  continuousOn := (D.continuous_symm.comp continuous_bend).continuousOn
  injOn z hz w hw h := injOn_bend hz hw (D.chart.symm.injOn (D.mem_target _) (D.mem_target _) h)
  isOpen_image := by
    have h := hD.isOpen_bigon
    rwa [hD.bigon_eq, ← bend_image, image_image] at h
  domain_eq a _ := by
    rw [bigonDomain, hD.bigon_eq, ← bend_image, image_image]
  corner i := (i + 1) * π
  corner_lt i _ := by
    push_cast
    nlinarith [Real.pi_pos]
  corner_last := by
    push_cast
    ring
  bot_eq := by
    refine Eq.trans ?_ (hD.swapSet_sdiff x).1.symm
    rw [show Iio 1 = ({0} : Set ℕ) by ext; simp, image_singleton, symm_bend_eq_corner (by simp)]
    simp
  top_eq := by
    refine Eq.trans ?_ (hD.swapSet_sdiff x).2.symm
    rw [show Iio 1 = ({0} : Set ℕ) by ext; simp, image_singleton,
      symm_bend_eq_corner (by simp [one_add_one_eq_two])]
    simp [one_add_one_eq_two]
  alpha_arc i hi t ht := by
    obtain rfl : i = 0 := by omega
    obtain ⟨h1, h2⟩ := bend_circlePoint t
    rw [D.symm_mem_alphaSet_iff, h2]
    have h3 : Real.sin t ≤ 0 := by
      push_cast at ht
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1])
    rw [abs_of_nonpos h3]
    ring
  beta_arc i hi t ht := by
    obtain rfl : i = 0 := by omega
    obtain ⟨h1, h2⟩ := bend_circlePoint t
    have h3 : 0 ≤ Real.sin t := by
      push_cast at ht
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
    rw [D.symm_mem_betaSet_iff, h1, h2, hD.profile_eq _ (by nlinarith [Real.sin_sq_add_cos_sq t]),
      abs_of_nonneg h3]
    linarith [Real.sin_sq_add_cos_sq t]
  convex a ha := by
    have h : a = D.corner (-1) ∨ a = D.corner 1 := by
      rw [← mem_singleton_iff, ← mem_singleton_iff (b := D.corner 1), ← (hD.swapSet_sdiff x).1,
        ← (hD.swapSet_sdiff x).2]
      exact ha
    rcases h with rfl | rfl
    exacts [hD.pointMeasureAt_corner (.inr rfl), hD.pointMeasureAt_corner (.inl rfl)]
  common a ha h := by
    have h1 := hD.corner_notMem x.1.2 x.2
    have h2 : a ∈ D.chart.source := by
      obtain ⟨z, -, rfl⟩ := h
      exact D.chart.map_target (D.mem_target _)
    rcases (hD.mem_curves_iff h2).1 ⟨(x.1.2.1 ha.2).1.1, (x.1.2.1 ha.2).2⟩ with rfl | rfl
    exacts [h1 (corner_mem_swapSet_iff.1.1 ha.1), h1 ha.2]
  baseRay a ha := indicator_of_notMem (fun h => disjoint_left.1 D.disjoint_source
    (D.disc_subset (hD.bigon_subset h)) (DomainFiniteness.baseRay_subset H ha).1) 1
  east := .inl ⟨rfl, by
    rintro ⟨z, -, h⟩
    exact D.puncture_notMem (h ▸ D.chart.map_target (D.mem_target _))⟩
  index_eq := hD.embeddedIndex_bigonDomain x

end BorderedFloer.Isotopy.BirthDisc
