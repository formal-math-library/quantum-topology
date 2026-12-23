/-
The weight of the push off the left walls.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Window
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Push.Contraction

/-!
# The weight of the push

The weight is one on a disc but next to the rows outside the holes, where it vanishes, and does
not grow away from the vertical axis.  Shrinking the abscissae by `31/32` of it takes all that is
off the left walls right of the line at `-1/32`.  On the quarter of an oval above or below its
leftmost point the abscissa so shrunk passes `-1/8` once, at a nonzero speed.

## Main definitions

* `HandleCalculus.Calculus.rowBump`, `HandleCalculus.Calculus.pushWeight`,
  `HandleCalculus.Calculus.pushSupport`.

## Main results

* `HandleCalculus.Calculus.pushWeight_target`
* `HandleCalculus.Calculus.exists_oval_crossing`
-/

noncomputable section

open Set Metric Function Real
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Calculus

variable {k : ℕ} {ρ δ ε e : ℝ}

/-- One next to a row and zero further than `δ` from all. -/
def rowBump (k : ℕ) (δ : ℝ) (y : ℝ) : ℝ :=
  ∑ l : Fin k, fallStep ((δ / 2) ^ 2) (δ ^ 2) ((y - rowHeight k l) ^ 2)

/-- The weight: one on the disc of radius `ρ` but next to the rows outside the holes. -/
def pushWeight (k : ℕ) (ρ δ : ℝ) (w : ℂ) : ℝ :=
  fallStep (ρ ^ 2) (((ρ + 1 / 2) / 2) ^ 2) (‖w‖ ^ 2) *
    (1 - rowBump k δ w.im * (1 - fallStep ((1 / 8 - δ) ^ 2) ((1 / 8 - δ / 2) ^ 2) (w.re ^ 2)))

/-- A compact set that holds the support of the weight. -/
def pushSupport (k : ℕ) (ρ δ : ℝ) : Set ℂ :=
  {w | ‖w‖ ≤ (ρ + 1 / 2) / 2 ∧ ∀ l : Fin k, δ / 2 ≤ |w.im - rowHeight k l| ∨ |w.re| ≤ 1 / 8 - δ / 2}

/-- The shrunk abscissa. -/
def pushedRe (k : ℕ) (ρ δ : ℝ) (w : ℂ) : ℝ := w.re * (1 - 31 / 32 * pushWeight k ρ δ w)

section

variable (hρ : ρ ∈ Ico (0 : ℝ) (1 / 2)) (hδ : δ ∈ Ioc (0 : ℝ) (1 / 16)) (hδg : δ ≤ rowGap k / 4)

include hδ

/-- The steps of the weight are proper. -/
theorem sq_step_lt : (δ / 2) ^ 2 < δ ^ 2 ∧ (1 / 8 - δ) ^ 2 < (1 / 8 - δ / 2) ^ 2 :=
  ⟨by nlinarith [hδ.1], by nlinarith [hδ.1, hδ.2]⟩

include hδg

/-- The bumps of two rows do not meet. -/
theorem fallStep_eq_zero_of_ne {l l' : Fin k} (hl : l' ≠ l) {y : ℝ}
    (hy : |y - rowHeight k l| ≤ rowGap k / 2) :
    fallStep ((δ / 2) ^ 2) (δ ^ 2) ((y - rowHeight k l') ^ 2) = 0 := by
  refine fallStep_eq_zero (sq_step_lt hδ).1 ?_
  have h1 := rowGap_le_abs_sub hl.symm
  have h2 := abs_sub_le (rowHeight k l) y (rowHeight k l')
  rw [abs_sub_comm _ y] at h2
  rw [← sq_abs (y - _)]
  exact pow_le_pow_left₀ hδ.1.le (by linarith [(rowGap_mem k).1]) 2

/-- Next to a row only its bump is left. -/
theorem rowBump_eq {l : Fin k} {y : ℝ} (hy : |y - rowHeight k l| ≤ rowGap k / 2) :
    rowBump k δ y = fallStep ((δ / 2) ^ 2) (δ ^ 2) ((y - rowHeight k l) ^ 2) :=
  Finset.sum_eq_single l (fun _ _ hl => fallStep_eq_zero_of_ne hδ hδg hl hy) (by simp)

omit hδg in
/-- Away from all rows there is none. -/
theorem rowBump_eq_zero {y : ℝ} (hy : ∀ l : Fin k, δ ≤ |y - rowHeight k l|) :
    rowBump k δ y = 0 :=
  Finset.sum_eq_zero fun l _ => fallStep_eq_zero (sq_step_lt hδ).1
    (by rw [← sq_abs (y - _)]; exact pow_le_pow_left₀ hδ.1.le (hy l) 2)

/-- The bump lies between zero and one. -/
theorem rowBump_mem (y : ℝ) : rowBump k δ y ∈ Icc (0 : ℝ) 1 := by
  by_cases h : ∃ l : Fin k, |y - rowHeight k l| ≤ rowGap k / 2
  · obtain ⟨l, hl⟩ := h
    rw [rowBump_eq hδ hδg hl]
    exact fallStep_mem _ _ _
  · push Not at h
    rw [rowBump_eq_zero hδ fun l => by linarith [h l, hδ.1]]
    exact ⟨le_rfl, zero_le_one⟩

omit hδ hδg in
/-- The weight is smooth. -/
theorem contDiff_pushWeight : ContDiff ℝ ∞ (pushWeight k ρ δ) :=
  ((contDiff_fallStep _ _).comp (contDiff_id.norm_sq ℝ)).mul (contDiff_const.sub
    ((ContDiff.sum fun _ _ => (contDiff_fallStep _ _).comp
      ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)).mul
        (contDiff_const.sub ((contDiff_fallStep _ _).comp (Complex.reCLM.contDiff.pow 2)))))

/-- The weight lies between zero and one. -/
theorem pushWeight_mem (w : ℂ) : pushWeight k ρ δ w ∈ Icc (0 : ℝ) 1 :=
  unitInterval.mul_mem (fallStep_mem _ _ _) (Icc.mem_iff_one_sub_mem.1
    (unitInterval.mul_mem (rowBump_mem hδ hδg _)
      (Icc.mem_iff_one_sub_mem.1 (fallStep_mem _ _ _))))

include hρ

/-- The weight does not grow away from the axis. -/
theorem pushWeight_anti {w w' : ℂ} (him : w'.im = w.im) (hre : |w.re| ≤ |w'.re|) :
    pushWeight k ρ δ w' ≤ pushWeight k ρ δ w := by
  have hsq : w.re ^ 2 ≤ w'.re ^ 2 := sq_le_sq.2 hre
  have hout : ρ ^ 2 < ((ρ + 1 / 2) / 2) ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hn : ‖w‖ ^ 2 ≤ ‖w'‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, him]
    nlinarith
  unfold pushWeight
  rw [him]
  refine mul_le_mul (antitone_fallStep hout hn) ?_ ?_ (fallStep_mem _ _ _).1
  · have := mul_le_mul_of_nonneg_left (antitone_fallStep (sq_step_lt hδ).2 hsq)
      (rowBump_mem hδ hδg w.im).1
    linarith
  · exact (Icc.mem_iff_one_sub_mem.1
      (unitInterval.mul_mem (rowBump_mem hδ hδg _)
      (Icc.mem_iff_one_sub_mem.1 (fallStep_mem _ _ _)))).1

/-- The weight vanishes off the support. -/
theorem pushWeight_eq_zero {w : ℂ} (hw : w ∉ pushSupport k ρ δ) : pushWeight k ρ δ w = 0 := by
  have hout : ρ ^ 2 < ((ρ + 1 / 2) / 2) ^ 2 := by nlinarith [hρ.1, hρ.2]
  by_cases hn : ‖w‖ ≤ (ρ + 1 / 2) / 2
  · obtain ⟨l, hl⟩ := not_forall.1 fun h => hw ⟨hn, h⟩
    rw [not_or, not_le, not_le] at hl
    unfold pushWeight
    rw [rowBump_eq hδ hδg (hl.1.le.trans (by linarith [(rowGap_mem k).1, hδ.1])),
      fallStep_eq_one (sq_step_lt hδ).1 (sq_le_sq.2 ?_),
      fallStep_eq_zero (sq_step_lt hδ).2 (sq_le_sq.2 ?_)]
    · ring
    · rw [abs_of_nonneg (by linarith [hδ.2] : (0 : ℝ) ≤ 1 / 8 - δ / 2)]
      exact hl.2.le
    · rw [abs_of_nonneg (by linarith [hδ.1] : (0 : ℝ) ≤ δ / 2)]
      exact hl.1.le
  · unfold pushWeight
    rw [fallStep_eq_zero hout (pow_le_pow_left₀ (by linarith [hρ.1]) (le_of_lt (not_le.1 hn)) 2),
      zero_mul]

omit hρ hδ hδg in
/-- The support is compact. -/
theorem isCompact_pushSupport : IsCompact (pushSupport k ρ δ) := by
  refine (isCompact_closedBall (0 : ℂ) ((ρ + 1 / 2) / 2)).of_isClosed_subset ?_
    fun w hw => mem_closedBall_zero_iff.2 hw.1
  simp only [pushSupport, ofPred_and, ofPred_forall, ofPred_or]
  exact (isClosed_le continuous_norm continuous_const).inter (isClosed_iInter fun l =>
    (isClosed_le continuous_const (Complex.continuous_im.sub continuous_const).abs).union
      (isClosed_le Complex.continuous_re.abs continuous_const))

omit hδg in
/-- In the inner disc the weight is one off the rows and next to the axis. -/
theorem pushWeight_eq_one {w : ℂ} (hw : ‖w‖ ≤ ρ)
    (h : |w.re| ≤ 1 / 8 - δ ∨ ∀ l : Fin k, δ ≤ |w.im - rowHeight k l|) :
    pushWeight k ρ δ w = 1 := by
  have hout : ρ ^ 2 < ((ρ + 1 / 2) / 2) ^ 2 := by nlinarith [hρ.1, hρ.2]
  unfold pushWeight
  rw [fallStep_eq_one hout (pow_le_pow_left₀ (norm_nonneg _) hw 2)]
  rcases h with h | h
  · rw [fallStep_eq_one (sq_step_lt hδ).2 (sq_le_sq.2 (h.trans (le_abs_self _)))]
    ring
  · rw [rowBump_eq_zero hδ h]
    ring

/-- Next to a row, outside its holes, the weight is that of the row. -/
theorem pushWeight_eq_row {w : ℂ} (hw : ‖w‖ ≤ ρ) (hre : 1 / 8 - δ / 2 ≤ |w.re|) {l : Fin k}
    (him : |w.im - rowHeight k l| ≤ rowGap k / 2) :
    pushWeight k ρ δ w = 1 - fallStep ((δ / 2) ^ 2) (δ ^ 2) ((w.im - rowHeight k l) ^ 2) := by
  have hout : ρ ^ 2 < ((ρ + 1 / 2) / 2) ^ 2 := by nlinarith [hρ.1, hρ.2]
  unfold pushWeight
  rw [fallStep_eq_one hout (pow_le_pow_left₀ (norm_nonneg _) hw 2), rowBump_eq hδ hδg him,
    fallStep_eq_zero (sq_step_lt hδ).2 (sq_le_sq.2
      ((abs_of_nonneg (by linarith [hδ.2] : (0 : ℝ) ≤ 1 / 8 - δ / 2)).le.trans hre)), one_mul,
    sub_zero, mul_one]

/-- **What is off the left walls gets right of `-1/32`.** -/
theorem pushWeight_target {w : ℂ} (hw : ‖w‖ ≤ ρ)
    (hoff : ∀ l : Fin k, |w.im - rowHeight k l| < δ → -(1 / 8) + δ < w.re) :
    -(1 / 32) < pushedRe k ρ δ w := by
  have h01 := pushWeight_mem (ρ := ρ) hδ hδg w
  rcases le_or_gt 0 w.re with h0 | h0
  · exact lt_of_lt_of_le (by norm_num) (mul_nonneg h0 (by linarith [h01.2]))
  · unfold pushedRe
    rw [pushWeight_eq_one hρ hδ hw]
    · linarith [(abs_le.1 ((Complex.abs_re_le_norm w).trans hw)).1, hρ.2]
    · by_cases hall : ∀ l : Fin k, δ ≤ |w.im - rowHeight k l|
      · exact Or.inr hall
      · obtain ⟨l, hl⟩ := not_forall.1 hall
        exact Or.inl (by rw [abs_of_neg h0]; linarith [hoff l (not_le.1 hl)])

omit hρ hδ hδg in
/-- The part of the shrunk abscissa on the quarters of an oval, as a function of the angle from
the leftmost point. -/
def quarterRe (a δ v : ℝ) : ℝ :=
  9 / 20 * squashReal (cos v) *
    (1 - 31 / 32 * (1 - fallStep ((δ / 2) ^ 2) (δ ^ 2) ((a * squashReal (sin v)) ^ 2)))

omit hρ hδg in
/-- The shrinking on a quarter grows from the leftmost point on. -/
theorem antitoneOn_quarterFactor {a : ℝ} (ha : 0 < a) :
    AntitoneOn (fun v => 1 - 31 / 32 *
      (1 - fallStep ((δ / 2) ^ 2) (δ ^ 2) ((a * squashReal (sin v)) ^ 2))) (Icc 0 (π / 2)) := by
  intro u hu v hv huv
  have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith [hu.1, pi_pos]) hv.2 huv
  have h0 : ∀ x, 0 ≤ x → 0 ≤ squashReal x := fun x hx => div_nonneg hx (Real.sqrt_nonneg _)
  have hsu := sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2, pi_pos])
  have hsq : (a * squashReal (sin u)) ^ 2 ≤ (a * squashReal (sin v)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg ha.le (h0 _ hsu))
      (mul_le_mul_of_nonneg_left (strictMono_squashReal.monotone hs) ha.le) 2
  have := antitone_fallStep (sq_step_lt hδ).1 hsq
  simp only
  linarith

omit hρ hδg in
/-- The quarter is crossed once, at a nonzero speed. -/
theorem exists_quarter_root {a : ℝ} (ha : 0 < a) :
    ∃ v₀ ∈ Ioo 0 (π / 2), quarterRe a δ v₀ = 1 / 8 ∧
      (∀ v ∈ Icc 0 (π / 2), quarterRe a δ v = 1 / 8 → v = v₀) ∧
      deriv (quarterRe a δ) v₀ ≠ 0 := by
  set g : ℝ → ℝ := fun v => 1 - 31 / 32 *
    (1 - fallStep ((δ / 2) ^ 2) (δ ^ 2) ((a * squashReal (sin v)) ^ 2))
  set X : ℝ → ℝ := fun v => 9 / 20 * squashReal (cos v)
  have hR : quarterRe a δ = fun v => X v * g v := rfl
  have hgpos : ∀ v, 0 < g v := fun v => by
    have := fallStep_mem ((δ / 2) ^ 2) (δ ^ 2) ((a * squashReal (sin v)) ^ 2)
    simp only [g]
    linarith [this.1]
  have hg := antitoneOn_quarterFactor hδ ha
  have hXanti : StrictAntiOn X (Icc 0 (π / 2)) := fun u hu v hv huv => mul_lt_mul_of_pos_left
    (strictMono_squashReal (cos_lt_cos_of_nonneg_of_le_pi_div_two hu.1 hv.2 huv)) (by norm_num)
  have hXnn : ∀ v ∈ Icc 0 (π / 2), 0 ≤ X v := fun v hv => mul_nonneg (by norm_num)
    (div_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hv.1, pi_pos], hv.2⟩) (Real.sqrt_nonneg _))
  have hanti : StrictAntiOn (quarterRe a δ) (Icc 0 (π / 2)) := fun u hu v hv huv => by
    rw [hR]
    exact (mul_le_mul_of_nonneg_left (hg hu hv huv.le) (hXnn v hv)).trans_lt
      (mul_lt_mul_of_pos_right (hXanti hu hv huv) (hgpos u))
  have hXs : ContDiff ℝ ∞ X := contDiff_const.mul (contDiff_squashReal.comp contDiff_cos)
  have hgs : ContDiff ℝ ∞ g := contDiff_const.sub (contDiff_const.mul (contDiff_const.sub
    ((contDiff_fallStep _ _).comp ((contDiff_const.mul
      (contDiff_squashReal.comp contDiff_sin)).pow 2))))
  have hRc : Continuous (quarterRe a δ) := (hXs.mul hgs).continuous
  have hh : (0 : ℝ) ≤ π / 2 := by linarith [pi_pos]
  have h0 : 1 / 8 < quarterRe a δ 0 := by
    have hb : fallStep ((δ / 2) ^ 2) (δ ^ 2) ((a * squashReal (sin 0)) ^ 2) = 1 :=
      fallStep_eq_one (sq_step_lt hδ).1 (by simp [squashReal]; positivity)
    rw [quarterRe, hb, cos_zero, squashReal, sub_self, mul_zero, sub_zero, mul_one,
      one_pow, one_add_one_eq_two, mul_div, mul_one, lt_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have h1 : quarterRe a δ (π / 2) = 0 := by simp [quarterRe, squashReal]
  obtain ⟨v₀, hv₀, hv₀R⟩ := intermediate_value_Ioo' hh hRc.continuousOn
    (show (1 / 8 : ℝ) ∈ Ioo (quarterRe a δ (π / 2)) (quarterRe a δ 0) from
      ⟨by rw [h1]; norm_num, h0⟩)
  refine ⟨v₀, hv₀, hv₀R, fun v hv e => hanti.injOn hv (Ioo_subset_Icc_self hv₀)
    (e.trans hv₀R.symm), ?_⟩
  have hn : Icc 0 (π / 2) ∈ 𝓝 v₀ := Icc_mem_nhds hv₀.1 hv₀.2
  have hXd : HasDerivAt X (9 / 20 * (deriv squashReal (cos v₀) * -sin v₀)) v₀ :=
    ((contDiff_squashReal.differentiable (by simp) _).hasDerivAt.comp v₀
      (hasDerivAt_cos v₀)).const_mul _
  have hgd := (hgs.differentiable (by simp) v₀).hasDerivAt
  rw [hR, show (fun v => X v * g v) = X * g from rfl, (hXd.mul hgd).deriv]
  have hg' : deriv g v₀ ≤ 0 := by
    rw [← derivWithin_of_mem_nhds hn]
    exact hg.derivWithin_nonpos
  have hsin : 0 < sin v₀ := sin_pos_of_pos_of_lt_pi hv₀.1 (by linarith [hv₀.2, pi_pos])
  have hsd : 0 < deriv squashReal (cos v₀) := by
    have h1 := ((contDiffAt_unsquashReal (abs_squashReal_lt_one (cos v₀))).differentiableAt
      (by simp)).hasDerivAt.comp (cos v₀)
        (contDiff_squashReal.differentiable (by simp) (cos v₀)).hasDerivAt
    rw [show unsquashReal ∘ squashReal = id from funext unsquashReal_squashReal] at h1
    refine lt_of_le_of_ne strictMono_squashReal.monotone.deriv_nonneg fun h0 => ?_
    rw [← h0, mul_zero] at h1
    exact zero_ne_one (h1.unique (hasDerivAt_id _))
  have hX0 := hXnn v₀ (Ioo_subset_Icc_self hv₀)
  have hlt : 9 / 20 * (deriv squashReal (cos v₀) * -sin v₀) * g v₀ < 0 :=
    mul_neg_of_neg_of_pos (by nlinarith [mul_pos hsd hsin]) (hgpos v₀)
  have := mul_nonpos_of_nonneg_of_nonpos hX0 hg'
  intro he
  linarith

/-- **The crossing of an oval.** On the side `e` of its row the shrunk abscissa of the oval is
`-1/8` at one time in a period, at a nonzero speed. -/
theorem exists_oval_crossing (hε : ε ∈ Ioc (0 : ℝ) 1) (l : Fin k) (he : e = 1 ∨ e = -1)
    (hnorm : ∀ t, ‖ovalPoint k ε l (Circle.exp t)‖ ≤ ρ) :
    ∃ t₀, (∀ t, (pushedRe k ρ δ (ovalPoint k ε l (Circle.exp t)) = -(1 / 8) ∧ 0 ≤ e * cos t) ↔
        ∃ z : ℤ, t = t₀ + z * (2 * π)) ∧
      deriv (fun t => pushedRe k ρ δ (ovalPoint k ε l (Circle.exp t))) t₀ ≠ 0 := by
  set a := ε * (rowGap k / 4)
  have ha : 0 < a := mul_pos hε.1 (div_pos (rowGap_mem k).1 four_pos)
  obtain ⟨v₀, hv₀, hv₀R, huniq, hd⟩ := exists_quarter_root (δ := δ) hδ ha
  set R := quarterRe a δ
  set F := fun t => pushedRe k ρ δ (ovalPoint k ε l (Circle.exp t))
  have hre : ∀ t, (ovalPoint k ε l (Circle.exp t)).re = 9 / 20 * squashReal (sin t) := fun t => by
    simp [ovalPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have him : ∀ t, (ovalPoint k ε l (Circle.exp t)).im - rowHeight k l = a * squashReal (cos t) :=
    fun t => by simp [ovalPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, a]
  have hneg : ∀ x, squashReal (-x) = -squashReal x := fun x => by simp [squashReal, neg_div]
  have hform : ∀ t, 9 / 20 * squashReal (sin t) ≤ -(1 / 8 - δ / 2) → F t = -R (t + π / 2) := by
    intro t ht
    have hband := (abs_im_ovalPoint_sub_le hε l (Circle.exp t : ℂ)).trans
      (show ε * (rowGap k / 4) ≤ rowGap k / 2 by nlinarith [(rowGap_mem k).1, hε.1, hε.2])
    simp only [F, pushedRe, R, quarterRe]
    rw [pushWeight_eq_row hρ hδ hδg (hnorm t) (le_trans (by rw [hre]; linarith) (neg_le_abs _))
      hband, hre, him, cos_add_pi_div_two, sin_add_pi_div_two, hneg]
    ring
  have heven : ∀ v, R (e * v) = R v := fun v => by
    rcases he with rfl | rfl
    · rw [one_mul]
    · simp [R, quarterRe, hneg]
  have hper : ∀ (v : ℝ) (z : ℤ), R (v + z * (2 * π)) = R v := fun v z => by
    simp only [R, quarterRe, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  have hfac : ∀ v, R v ≤ 9 / 20 * squashReal (cos v) ∨ 9 / 20 * squashReal (cos v) < 0 :=
      fun v => by
    rcases le_or_gt 0 (9 / 20 * squashReal (cos v)) with h | h
    · refine Or.inl (mul_le_of_le_one_right h ?_)
      linarith [(fallStep_mem ((δ / 2) ^ 2) (δ ^ 2) ((a * squashReal (sin v)) ^ 2)).2]
    · exact Or.inr h
  have hFeq : ∀ t, F t = -(1 / 8) ↔ R (t + π / 2) = 1 / 8 := by
    intro t
    have hsin : sin t = -cos (t + π / 2) := by rw [cos_add_pi_div_two, neg_neg]
    constructor
    · intro h
      have hw := pushWeight_mem (ρ := ρ) hδ hδg (ovalPoint k ε l (Circle.exp t))
      have hx : 9 / 20 * squashReal (sin t) ≤ -(1 / 8) := by
        simp only [F, pushedRe, hre] at h
        rcases le_or_gt 0 (squashReal (sin t)) with h0 | h0
        · nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 20) h0)
            (by linarith [hw.2] : 0 ≤ 1 - 31 / 32 * pushWeight k ρ δ
              (ovalPoint k ε l (Circle.exp t)))]
        · nlinarith [hw.1]
      have := hform t (by linarith [hδ.1])
      linarith
    · intro h
      have hX : 1 / 8 ≤ 9 / 20 * squashReal (cos (t + π / 2)) := by
        rcases hfac (t + π / 2) with h' | h'
        · linarith
        · have : R (t + π / 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h'.le
            (by linarith [(fallStep_mem ((δ / 2) ^ 2) (δ ^ 2)
              ((a * squashReal (sin (t + π / 2))) ^ 2)).1])
          linarith
      rw [hform t (by rw [hsin, hneg]; linarith [hδ.1]), h]
  have hside : ∀ v, R v = 1 / 8 → 0 ≤ e * sin v → ∃ z : ℤ, v = e * v₀ + z * (2 * π) := by
    intro v hv hs
    obtain ⟨z, hz⟩ : ∃ z : ℤ, v + z * (2 * π) ∈ Ico (-π) (-π + 2 * π) :=
      ⟨-⌊(v + π) / (2 * π)⌋, by
        have h1 := Int.floor_le ((v + π) / (2 * π))
        have h2 := Int.lt_floor_add_one ((v + π) / (2 * π))
        rw [le_div_iff₀ two_pi_pos] at h1
        rw [div_lt_iff₀ two_pi_pos] at h2
        push_cast
        constructor <;> linarith⟩
    set u := v + z * (2 * π) with hu
    have hRu : R u = 1 / 8 := (hper v z).trans hv
    have hsu : 0 ≤ e * sin u := by rwa [hu, sin_add_int_mul_two_pi]
    have hc : 0 < cos u := by
      by_contra hcu
      have hX : 9 / 20 * squashReal (cos u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hcu) (Real.sqrt_nonneg _))
      rcases hfac u with h' | h'
      · linarith
      · have : R u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hX
          (by linarith [(fallStep_mem ((δ / 2) ^ 2) (δ ^ 2) ((a * squashReal (sin u)) ^ 2)).1])
        linarith
    have hlow : -(π / 2) < u := by
      by_contra hu'
      have := cos_nonpos_of_pi_div_two_le_of_le (x := -u) (by linarith [not_lt.1 hu'])
        (by linarith [hz.1, pi_pos])
      rw [cos_neg] at this
      linarith
    have hhigh : u < π / 2 := by
      by_contra hu'
      linarith [cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hu') (by linarith [hz.2, pi_pos])]
    have heu : e * u ∈ Icc 0 (π / 2) := by
      rcases he with rfl | rfl
      · rw [one_mul] at hsu ⊢
        exact ⟨not_lt.1 fun hn => absurd hsu (not_le.2 (sin_neg_of_neg_of_neg_pi_lt hn
          (by linarith [pi_pos]))), hhigh.le⟩
      · rw [neg_one_mul] at hsu ⊢
        exact ⟨neg_nonneg.2 (not_lt.1 fun hn => absurd hsu (by
          linarith [sin_pos_of_pos_of_lt_pi hn (by linarith [pi_pos] : u < π)])), by linarith⟩
    have := huniq _ heu (by rw [heven, hRu])
    refine ⟨-z, ?_⟩
    have hee : e * (e * u) = u := by rcases he with rfl | rfl <;> ring
    rw [this] at hee
    push_cast
    linarith [hu]
  refine ⟨e * v₀ - π / 2, fun t => ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩, ?_⟩
  · obtain ⟨z, hz⟩ := hside _ ((hFeq t).1 h1) (by rw [sin_add_pi_div_two]; exact h2)
    exact ⟨z, by linarith⟩
  · rintro ⟨z, rfl⟩
    refine ⟨(hFeq _).2 ?_, ?_⟩
    · rw [show e * v₀ - π / 2 + z * (2 * π) + π / 2 = e * v₀ + z * (2 * π) by ring, hper, heven,
        hv₀R]
    · rw [cos_add_int_mul_two_pi, cos_sub_pi_div_two]
      rcases he with rfl | rfl
      · simpa using (sin_pos_of_pos_of_lt_pi hv₀.1 (by linarith [hv₀.2, pi_pos])).le
      · simpa using (sin_pos_of_pos_of_lt_pi hv₀.1 (by linarith [hv₀.2, pi_pos])).le
  · have hev : F =ᶠ[𝓝 (e * v₀ - π / 2)] fun t => -R (e * (t + π / 2)) := by
      have hlt : 9 / 20 * squashReal (sin (e * v₀ - π / 2)) < -(1 / 8 - δ / 2) := by
        rcases hfac v₀ with h' | h'
        · rw [sin_sub_pi_div_two, hneg,
            show cos (e * v₀) = cos v₀ by rcases he with rfl | rfl <;> simp]
          linarith [hv₀R, hδ.1]
        · have := mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 20) (div_nonneg
            (cos_nonneg_of_mem_Icc ⟨by linarith [hv₀.1, pi_pos], hv₀.2.le⟩)
            (Real.sqrt_nonneg (1 + cos v₀ ^ 2)))
          exact absurd h' (not_lt.2 this)
      have hc : Continuous fun t => 9 / 20 * squashReal (sin t) :=
        continuous_const.mul (contDiff_squashReal.continuous.comp continuous_sin)
      filter_upwards [(hc.tendsto _).eventually (eventually_lt_nhds hlt)] with t ht
      rw [hform t ht.le, heven]
    have hdR : HasDerivAt (fun t => -R (e * (t + π / 2))) (-(deriv R v₀ * e)) (e * v₀ - π / 2) := by
      have hRd : HasDerivAt R (deriv R v₀) v₀ :=
        (differentiableAt_of_deriv_ne_zero hd).hasDerivAt
      refine (hRd.comp_of_eq _ ?_ ?_).neg
      · simpa using ((hasDerivAt_id (e * v₀ - π / 2)).add_const (π / 2)).const_mul e
      · show v₀ = e * (e * v₀ - π / 2 + π / 2)
        rcases he with rfl | rfl <;> ring
    rw [hev.deriv_eq, hdR.deriv]
    exact neg_ne_zero.2 (mul_ne_zero hd (by rcases he with rfl | rfl <;> norm_num))

end

end HandleCalculus.Calculus

end
