/-
Lemmas only: outside a rounding at one overlap is outside it at every wider one.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.Value
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Finer
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Wider overlaps keep the outside

The logarithm of the smooth transition is concave where it is positive.  So when coordinates
magnified about a vertex shrink by a factor, the weight of an octant stays above the smaller of an
eighth and the weight before.  Hence where the smoothed indicator is at most a value of at least
seven eighths, it is so at every wider overlap: outside a rounding stays outside.

## Main results

* `FloerLinks.Lattice.concaveOn_log_smoothTransition`
* `FloerLinks.Lattice.min_le_octantWeight_of_mul`
* `FloerLinks.Lattice.cellValue_le_of_le`
-/

open Real Finset Grid.Cubical

noncomputable section

namespace FloerLinks.Lattice

/-- The logarithm of the smooth transition is concave where it is positive. -/
theorem concaveOn_log_smoothTransition :
    ConcaveOn ℝ (Set.Ioc 0 1) fun u => log (smoothTransition u) := by
  set h : ℝ → ℝ := fun u => u⁻¹ - (1 - u)⁻¹ with hdef
  set h' : ℝ → ℝ := fun u => -(u⁻¹ ^ 2 + (1 - u)⁻¹ ^ 2) with hdef'
  set h'' : ℝ → ℝ := fun u => 2 * u⁻¹ ^ 3 - 2 * (1 - u)⁻¹ ^ 3
  have hd : ∀ u, 0 < u → u < 1 → HasDerivAt h (h' u) u ∧ HasDerivAt h' (h'' u) u := by
    intro u h0 h1
    have h1' : (1 - u) ≠ 0 := by linarith
    have i₁ := hasDerivAt_inv h0.ne'
    have i₂ := ((hasDerivAt_id u).const_sub 1).inv h1'
    constructor
    · refine (i₁.sub i₂).congr_deriv ?_
      simp only [hdef', id_eq, inv_pow]
      ring
    · refine ((i₁.pow 2).add (i₂.pow 2)).neg.congr_deriv ?_
      simp only [h'', id_eq, Pi.inv_apply, div_eq_mul_inv, ← inv_pow]
      ring
  have heq : ∀ u, 0 < u → u < 1 → log (smoothTransition u) = -log (1 + exp (h u)) := by
    intro u h0 h1
    rw [smoothTransition, expNegInvGlue, expNegInvGlue, if_neg (not_le.2 h0),
      if_neg (not_le.2 (sub_pos.2 h1)), ← log_inv]
    congr 1
    rw [hdef, exp_sub, exp_neg, exp_neg]
    field_simp
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioc 0 1)
    (f' := fun u => -(exp (h u) * h' u / (1 + exp (h u))))
    (f'' := fun u => -(exp (h u) * (h'' u * (1 + exp (h u)) + h' u ^ 2) / (1 + exp (h u)) ^ 2))
    (smoothTransition.continuous.continuousOn.log fun u hu =>
      (smoothTransition.pos_of_pos hu.1).ne') ?_ ?_ ?_ <;> rw [interior_Ioc] <;> intro u hu <;>
    obtain ⟨h0, h1⟩ := hu
  · refine HasDerivAt.hasDerivWithinAt ?_
    refine ((((hd u h0 h1).1.exp.const_add 1).log
      (add_pos one_pos (exp_pos _)).ne').neg).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h0 h1] with w hw using heq w hw.1 hw.2
  · refine HasDerivAt.hasDerivWithinAt ?_
    refine ((((hd u h0 h1).1.exp.mul (hd u h0 h1).2).div ((hd u h0 h1).1.exp.const_add 1)
      (add_pos one_pos (exp_pos _)).ne').neg).congr_deriv ?_
    simp only [Pi.mul_apply]
    ring
  · rw [neg_nonpos]
    refine div_nonneg (mul_nonneg (exp_pos _).le ?_) (sq_nonneg _)
    set a := u⁻¹ with ha
    set b := (1 - u)⁻¹ with hb
    have ha1 : 1 < a := (one_lt_inv₀ h0).2 h1
    have hb1 : 1 < b := (one_lt_inv₀ (sub_pos.2 h1)).2 (by linarith)
    have hab : a + b = a * b := by
      rw [ha, hb]
      field_simp
      ring
    have ea : h' u = -(a ^ 2 + b ^ 2) := rfl
    have eb : h'' u = 2 * a ^ 3 - 2 * b ^ 3 := rfl
    rcases le_or_gt b a with hle | hlt
    · have : 0 ≤ h'' u := by rw [eb]; nlinarith [pow_le_pow_left₀ (by linarith) hle 3]
      positivity
    have hexp : exp (h u) ≤ 1 := exp_le_one_iff.2 (by simp only [hdef, ← ha, ← hb]; linarith)
    have hneg : h'' u ≤ 0 := by rw [eb]; nlinarith [pow_le_pow_left₀ (by linarith) hlt.le 3]
    have key : 0 ≤ 2 * h'' u + h' u ^ 2 := by
      rw [ea, eb]
      rcases le_or_gt 4 b with h4 | h4
      · nlinarith [mul_nonneg (sub_nonneg.2 h4) (pow_nonneg (show (0 : ℝ) ≤ b by linarith) 3)]
      · have ha4 : 4 / 3 ≤ a := by nlinarith
        nlinarith [mul_nonneg (sq_nonneg b) (sq_nonneg (b - 2)), pow_le_pow_left₀
          (by norm_num) ha4 4, pow_le_pow_left₀ (by norm_num) ha4 3,
          mul_nonneg (sq_nonneg b) (show 0 ≤ 2 * a ^ 2 - 32 / 9 by nlinarith),
          mul_le_mul h4.le h4.le (by linarith) (by norm_num)]
    nlinarith [mul_le_mul_of_nonpos_left hexp hneg]

/-- Scaling its argument by a factor at most one keeps the logarithm of a positive step above the
mean with the logarithm of a half. -/
theorem mul_log_step_le {t b : ℝ} (ht : 0 < step t) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    0 < step (b * t) ∧ b * log (step t) + (1 - b) * log (1 / 2) ≤ log (step (b * t)) := by
  have hu : 0 < 2 * t + 1 / 2 := by
    by_contra! h
    exact ht.ne' (smoothTransition.zero_of_nonpos h)
  set u := min (2 * t + 1 / 2) 1
  have hu' : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min hu one_pos, min_le_right _ _⟩
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsu : smoothTransition u = step t := by
    rw [step]
    rcases le_total (2 * t + 1 / 2) 1 with h | h
    · rw [show u = 2 * t + 1 / 2 from min_eq_left h]
    · rw [show u = 1 from min_eq_right h, smoothTransition.one, smoothTransition.one_of_one_le h]
  have hs₀ : smoothTransition (1 / 2) = 1 / 2 := by
    have h := step_neg 0
    simp only [neg_zero, step, mul_zero, zero_add] at h
    linarith
  have hc := concaveOn_log_smoothTransition.2 hu' hhalf hb₀ (sub_nonneg.2 hb₁) (by ring)
  have hmem := concaveOn_log_smoothTransition.1 hu' hhalf hb₀ (sub_nonneg.2 hb₁) (by ring)
  simp only [smul_eq_mul] at hc hmem
  rw [hsu, hs₀] at hc
  have hle : smoothTransition (b * u + (1 - b) * (1 / 2)) ≤ step (b * t) :=
    smoothTransition.monotone (by
      nlinarith [mul_le_mul_of_nonneg_left (min_le_left (2 * t + 1 / 2) 1) hb₀])
  have hpos := smoothTransition.pos_of_pos hmem.1
  exact ⟨hpos.trans_le hle, hc.trans (log_le_log hpos hle)⟩

/-- The weight of an octant stays above the smaller of an eighth and itself when the coordinates
about the vertex shrink by a factor. -/
theorem min_le_octantWeight_of_mul {v : Vertex} {o : Octant} {x y : ℝ × ℝ × ℝ} {b : ℝ}
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (h : ∀ r, pointCoord r y - normalCoord r v = b * (pointCoord r x - normalCoord r v)) :
    min (1 / 8) (octantWeight v o x) ≤ octantWeight v o y := by
  rcases (octantWeight_nonneg v o x).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact (min_le_right _ _).trans (octantWeight_nonneg v o y)
  set s : Plane → ℝ := fun r => sideSgn (o.side r) * (pointCoord r x - normalCoord r v)
  have hx : octantWeight v o x = ∏ r ∈ planes, step (s r) :=
    prod_congr rfl fun r _ => sideWeight_eq_step _ _
  have hy : octantWeight v o y = ∏ r ∈ planes, step (b * s r) :=
    prod_congr rfl fun r _ => by rw [sideWeight_eq_step, h r, mul_left_comm]
  have hs : ∀ r, 0 < step (s r) := fun r => by
    have := octantWeight_pos_iff.1 hpos r
    rwa [sideWeight_eq_step] at this
  have hs' := fun r => mul_log_step_le (hs r) hb₀ hb₁
  have hy₀ : 0 < ∏ r ∈ planes, step (b * s r) := prod_pos fun r _ => (hs' r).1
  rw [hx, hy, ← log_le_log_iff (lt_min (by norm_num) (hx ▸ hpos)) hy₀]
  refine le_trans ?_ ((sum_le_sum fun r _ => (hs' r).2).trans_eq
    (log_prod fun r _ => (hs' r).1.ne').symm)
  rw [sum_add_distrib, ← mul_sum, ← log_prod fun r _ => (hs r).ne', sum_const,
    show planes.card = 3 from rfl, nsmul_eq_mul]
  have e : log (1 / 8 : ℝ) = 3 * log (1 / 2) := by
    rw [show (1 / 8 : ℝ) = (1 / 2) ^ 3 by norm_num, log_pow]
    norm_num
  have h₁ := mul_le_mul_of_nonneg_left (log_le_log (lt_min (by norm_num) (hx ▸ hpos))
    (min_le_right (1 / 8) (∏ r ∈ planes, step (s r)))) hb₀
  have h₂ := mul_le_mul_of_nonneg_left (log_le_log (lt_min (by norm_num) (hx ▸ hpos))
    (min_le_left (1 / 8) (∏ r ∈ planes, step (s r)))) (sub_nonneg.2 hb₁)
  rw [e] at h₂
  push_cast
  linarith

/-- **Outside stays outside at wider overlaps.**  Where the smoothed indicator at the overlap `κ'`
is at most a value of at least seven eighths, so is that at every wider overlap. -/
theorem cellValue_le_of_le {sheets : Set Square} {κ κ' a : ℝ} {p : ℝ × ℝ × ℝ} (hκ' : 0 < κ')
    (hle : κ' ≤ κ) (ha : 7 / 8 ≤ a) (h : cellValue sheets κ' p ≤ a) :
    cellValue sheets κ p ≤ a := by
  classical
  have hκ : 0 < κ := hκ'.trans_le hle
  set v := nearestVertex p
  set x := magnify κ' v p
  set y := magnify κ v p
  have hxy : ∀ r, pointCoord r y - normalCoord r v =
      κ' / κ * (pointCoord r x - normalCoord r v) := fun r => by
    simp only [x, y, pointCoord_magnify]
    field_simp
  set S := sector sheets v (nearOctant p)
  have hout : ∀ z, cellValue sheets z p = 1 - ∑ o ∈ univ \ S, octantWeight v o (magnify z v p) :=
    fun z => by
    have := sum_sdiff (subset_univ S) (f := fun o => octantWeight v o (magnify z v p))
    rw [sum_octantWeight] at this
    simp only [cellValue, sectorFun]
    linarith
  rw [hout] at h ⊢
  have key : min (1 / 8) (∑ o ∈ univ \ S, octantWeight v o x) ≤
      ∑ o ∈ univ \ S, octantWeight v o y := by
    have hnn : ∀ o ∈ univ \ S, 0 ≤ octantWeight v o y := fun o _ => octantWeight_nonneg _ _ _
    have hmin := fun o => min_le_octantWeight_of_mul (o := o) (div_nonneg hκ'.le hκ.le)
      ((div_le_one hκ).2 hle) hxy
    by_cases hbig : ∃ o ∈ univ \ S, 1 / 8 ≤ octantWeight v o x
    · obtain ⟨o, ho, h8⟩ := hbig
      exact (min_le_left _ _).trans (((le_min le_rfl h8).trans (hmin o)).trans
        (single_le_sum hnn ho))
    · push Not at hbig
      refine (min_le_right _ _).trans (sum_le_sum fun o ho => ?_)
      have := hmin o
      rwa [min_eq_right (hbig o ho).le] at this
  rcases min_choice (1 / 8 : ℝ) (∑ o ∈ univ \ S, octantWeight v o x) with e | e <;>
    rw [e] at key <;> linarith

end FloerLinks.Lattice
