/-
The lines of the page with holes at the slits.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PageBend
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.RayLines

/-!
# The lines of the page at the slits

The function `lineGap` which is positive before the lines of the page reach a slit is smooth, and it
increases with the height where it is less than `1`.  The functions which describe the lines are
continuous up to the slits.

## Main results

* `FurtherProofs.KuperbergHennings.contDiff_lineGap`, `fderiv_lineGap_pos`
* `FurtherProofs.KuperbergHennings.continuousAt_linePos`, `continuousAt_lineSpread`
-/

open scoped ContDiff Topology
open Filter Set
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ}

/-- Beside a slit the lines reach it transversally. -/
theorem exists_hasDerivAt_slotGap {ε X η : ℝ} (hε : 0 < ε) (h : slotGap ε X η < 0) :
    ∃ d, 0 < d ∧ HasDerivAt (fun η => slotGap ε X η) d η := by
  have hcut : 0 < slotCut X := (slotCut_nonneg X).lt_of_ne' fun h0 => by
    rw [slotGap, h0, zero_mul] at h
    exact lt_irrefl _ h
  have hη : η < 1 / 2 := by
    by_contra hc
    rw [slotGap, slotWidth_of_ge (not_lt.1 hc), slotSlack_of_ge (by linarith),
      smoothTransition.one_of_one_le (by linarith)] at h
    nlinarith [mul_nonneg hcut.le (sq_nonneg X)]
  have h1 : HasDerivAt (fun η : ℝ => smoothTransition (2 * η)) _ η :=
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) (2 * η)).hasDerivAt.comp η
      ((hasDerivAt_id' η).const_mul 2)
  refine ⟨_, ?_, (((((hasDerivAt_slotWidth η).const_sub (X ^ 2)).sub
    ((hasDerivAt_slotSlack ε η).pow 2)).add (h1.const_mul 2)).sub_const 1).const_mul (slotCut X)⟩
  have h2 : 0 ≤ deriv smoothTransition (2 * η) := smoothTransition.monotone.deriv_nonneg
  have h3 : 0 ≤ smoothTransition (1 - 2 * η) - smoothTransition (-4 / 3 - η) := by
    rcases le_or_gt (-4 / 3) η with h3 | h3
    · rw [smoothTransition.zero_of_nonpos (x := -4 / 3 - η) (by linarith), sub_zero]
      exact smoothTransition.nonneg _
    · rw [smoothTransition.one_of_one_le (x := 1 - 2 * η) (by linarith)]
      exact sub_nonneg.2 (smoothTransition.le_one _)
  have h4 : 0 ≤ slotSlack ε η * (ε * smoothTransition (-1 - η)) :=
    mul_nonneg (mul_nonneg hε.le (ramp_nonneg _)) (mul_nonneg hε.le (smoothTransition.nonneg _))
  refine mul_pos hcut (lt_of_lt_of_eq (b := 3 * (smoothTransition (1 - 2 * η) -
    smoothTransition (-4 / 3 - η)) + 2 * (slotSlack ε η * (ε * smoothTransition (-1 - η))) +
      4 * deriv smoothTransition (2 * η)) ?_ (by push_cast; ring))
  rcases lt_or_ge η (-1) with h5 | h5
  · have := mul_pos (mul_pos hε (ramp_pos (v := -1 - η) (by linarith)))
      (mul_pos hε (smoothTransition.pos_of_pos (x := -1 - η) (by linarith)))
    rw [← slotSlack] at this
    linarith
  · rw [smoothTransition.zero_of_nonpos (x := -4 / 3 - η) (by linarith), sub_zero]
    have := smoothTransition.pos_of_pos (x := 1 - 2 * η) (by linarith)
    linarith

theorem contDiff_slotPos (k : Fin n) : ContDiff ℝ ∞ (slotPos n k) :=
  (contDiff_id.sub contDiff_const).div_const _

theorem contDiff_lineGap : ContDiff ℝ ∞ (lineGap n) := by
  refine contDiff_const.add (ContDiff.sum fun k _ => ?_)
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => slotPos n k (rayPos q) :=
    (contDiff_slotPos k).comp contDiff_rayPos
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 / holeRadius n := contDiff_snd.div_const _
  exact (contDiff_slotCut.comp h1).mul (((((h1.pow 2).sub (contDiff_slotWidth.comp h2)).sub
    (((contDiff_slotSlack _).comp h2).pow 2)).add (contDiff_const.mul
      (smoothTransition.contDiff.comp (contDiff_const.mul h2)))).sub contDiff_const)

/-- Beside a hole the lines are vertical before they are bent. -/
theorem rayPos_eq_of_slotPos_le {k : Fin n} {l y y' : ℝ} (hy : y ≤ 1 / 100) (hy' : y' ≤ 1 / 100)
    (h : |slotPos n k (rayPos (l, y))| ≤ 9) : rayPos (l, y') = rayPos (l, y) := by
  refine rayPos_eq_of_near hy hy' ?_
  have h1 := abs_le.1 h
  have h2 := abs_le.1 (abs_holeCentre_sub_le k)
  have h3 := holeRadius_pos n
  have h4 := holeRadius_le n
  rw [eq_add_slotPos k (rayPos (l, y)), abs_le]
  constructor <;> nlinarith

/-- **The lines reach the slits transversally.** -/
theorem fderiv_lineGap_pos {q : ℝ × ℝ} (h : lineGap n q < 1) :
    0 < fderiv ℝ (lineGap n) q (0, 1) := by
  obtain ⟨k, hk, hy⟩ := (near_or_isStraight n q).resolve_right fun hs => hs.one_le_lineGap.not_gt h
  have hρ := holeRadius_pos n
  rw [lineGap_of_near (hk.trans (by norm_num))] at h
  obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_slotGap hρ (by linarith :
    slotGap (holeRadius n) (slotPos n k (rayPos q)) (q.2 / holeRadius n) < 0)
  have h1 : HasDerivAt (fun y => lineGap n (q.1, y)) (d * (1 / holeRadius n)) q.2 := by
    refine ((hd'.comp q.2 ((hasDerivAt_id' q.2).div_const _)).const_add
      1).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (hy.trans_lt (by norm_num : (1 / 200 : ℝ) < 1 / 100))] with y hy'
    have h2 := rayPos_eq_of_slotPos_le (l := q.1) (hy.trans (by norm_num)) (le_of_lt hy') hk
    rw [lineGap_of_near (k := k) (by rw [h2]; exact hk.trans (by norm_num)), h2]
    rfl
  have h2 : HasDerivAt (fun y => (q.1, y)) ((0 : ℝ), (1 : ℝ)) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  have h3 : HasDerivAt (fun y => lineGap n (q.1, y)) (fderiv ℝ (lineGap n) q (0, 1)) q.2 :=
    HasFDerivAt.comp_hasDerivAt (f := fun y => (q.1, y)) q.2
      ((contDiff_lineGap.differentiable (by simp)) q).hasFDerivAt h2
  rw [h3.unique h1]
  positivity

theorem continuous_slotRoot (ε : ℝ) : Continuous fun z : ℝ × ℝ => slotRoot ε z.1 z.2 := by
  have h1 := contDiff_slotCut.continuous
  have h2 := contDiff_slotWidth.continuous
  have h3 := (contDiff_slotSlack ε).continuous
  unfold slotRoot
  fun_prop

/-- Beside the hole the lines come nearer to the axis. -/
theorem abs_slotBend_le {ε X η : ℝ} (h : -1 ≤ η) : |slotBend ε X η| ≤ |X| := by
  refine sq_le_sq.1 ((slotBend_sq_le ε X η).trans ?_)
  rw [slotRoot, slotSlack_of_ge h, mul_zero, sub_zero]
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (sub_le_self _
    (mul_nonneg (slotCut_nonneg _) (slotWidth_nonneg _)))) 2).trans_eq ?_
  rw [Real.sq_sqrt (sq_nonneg _)]

/-- The lines beside a slit are continuous up to the slit. -/
theorem continuousAt_slotBend {ε X η : ℝ} (h : X = 0 → 0 ≤ 1 + slotGap ε X η) :
    ContinuousAt (fun z : ℝ × ℝ => slotBend ε z.1 z.2) (X, η) := by
  rcases eq_or_ne X 0 with rfl | hX
  · have h1 := h rfl
    rw [slotGap, slotCut_of_le (by norm_num)] at h1
    have hη : 0 < η := by
      by_contra hc
      rw [smoothTransition.zero_of_nonpos (x := 2 * η) (by linarith)] at h1
      nlinarith [slotWidth_pos (η := η) (by linarith), sq_nonneg (slotSlack ε η)]
    have h2 : Tendsto (fun z : ℝ × ℝ => slotBend ε z.1 z.2) (𝓝 (0, η)) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun z : ℝ × ℝ => |z.1|) ?_
        ((continuous_fst.abs.tendsto (0, η)).trans_eq (by simp))
      filter_upwards [continuousAt_snd.eventually (Ioi_mem_nhds hη)] with z hz
      have h3 : (0 : ℝ) < z.2 := hz
      exact abs_slotBend_le (by linarith)
    rw [ContinuousAt, slotBend, sign_zero]
    simpa using h2
  · refine ((continuousAt_const (y := (SignType.sign X : ℝ))).mul
      (continuous_slotRoot ε).continuousAt).congr ?_
    filter_upwards [continuousAt_fst.eventually
      ((continuousAt_sign_of_ne_zero hX).eventually (mem_nhds_discrete.2 rfl))] with z hz
    rw [slotBend, show SignType.sign X = SignType.sign z.1 from hz]
    rfl

/-- The lines are continuous up to the slits. -/
theorem continuousAt_linePos {q : ℝ × ℝ} (h : 0 ≤ lineGap n q) : ContinuousAt (linePos n) q := by
  have h1 := contDiff_rayPos.continuous
  refine h1.continuousAt.add (continuousAt_const.mul (tendsto_finsetSum _ fun k _ => ?_))
  have h2 : Continuous fun q : ℝ × ℝ => slotPos n k (rayPos q) :=
    (contDiff_slotPos k).continuous.comp h1
  refine ContinuousAt.sub (ContinuousAt.comp (f := fun q : ℝ × ℝ =>
    (slotPos n k (rayPos q), q.2 / holeRadius n)) (g := fun z : ℝ × ℝ =>
      slotBend (holeRadius n) z.1 z.2) (continuousAt_slotBend fun h0 => ?_) (by fun_prop))
    h2.continuousAt
  rwa [lineGap_of_near (k := k) (by rw [h0]; norm_num)] at h

theorem continuousAt_lineSpread (κ : ℝ) {q : ℝ × ℝ} (h : 0 ≤ lineGap n q) :
    ContinuousAt (lineSpread κ n) q := by
  have h1 := continuousAt_linePos h
  have h2 : ContinuousAt (fun q => discScale ⟨linePos n q, q.2⟩) q :=
    contDiff_discScale.continuous.continuousAt.comp
      (Complex.equivRealProdCLM.symm.continuous.continuousAt.comp (h1.prodMk continuousAt_snd))
  have h3 : Continuous (lineDrop n) := by
    refine continuous_finsetSum _ fun k _ => ?_
    have h4 : Continuous fun q : ℝ × ℝ => slotPos n k (rayPos q) :=
      (contDiff_slotPos k).continuous.comp contDiff_rayPos.continuous
    exact h4.abs.sub ((continuous_slotRoot _).comp (h4.prodMk (by fun_prop)))
  exact (h2.sqrt.mul (by fun_prop)).mul (by fun_prop)

end FurtherProofs.KuperbergHennings

end
