/-
A tetrahedron shrunk near its centre.
-/
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Line
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Push
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The shrinking of a tetrahedron near its centre

A tetrahedron is carried onto itself along the rays from its centre by a map that fixes its boundary
and is a homothety on the part where all coordinates are at least `l`.  Along the line dual to a
face it preserves the directions of the face up to a factor, and so it carries the dual lines that
leave a large coupon to those that leave a small one.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.shrinkCell`: the map.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.isCellMove_shrinkCell`.
-/

open DefectTQFT Function FurtherNotions.DualGraph RibbonGraphB Set FieldTheoryResults.Orbifold.Dual
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

section Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {a : E} {c : ℝ}

/-- A map along the rays from a point is bijective when its factor increases along the rays. -/
private theorem bijective_radial (hf : Continuous f) (hc : 0 < c) (hcf : ∀ z, c ≤ f z)
    (hm : ∀ v, MonotoneOn (fun s : ℝ => f (a + s • v)) (Ici 0)) :
    Bijective fun z => a + f z • (z - a) := by
  have hs (v : E) : StrictMonoOn (fun s : ℝ => s * f (a + s • v)) (Ici 0) := fun s hs t ht hst =>
    (mul_le_mul_of_nonneg_left (hm v hs ht hst.le) hs).trans_lt
      (mul_lt_mul_of_pos_right hst (hc.trans_le (hcf _)))
  refine ⟨fun z w h => ?_, fun y => ?_⟩
  · have hw : 0 < f w := hc.trans_le (hcf w)
    have h1 : w - a = (f z / f w) • (z - a) := by
      rw [div_eq_inv_mul, mul_smul, add_left_cancel h, inv_smul_smul₀ hw.ne']
    have hq : 0 < f z / f w := div_pos (hc.trans_le (hcf z)) hw
    have e : f z / f w = 1 := by
      refine (hs (z - a)).injOn (mem_Ici.2 hq.le) (mem_Ici.2 zero_le_one) ?_
      show f z / f w * f (a + (f z / f w) • (z - a)) = 1 * f (a + (1 : ℝ) • (z - a))
      rw [← h1, one_smul, add_sub_cancel, add_sub_cancel, one_mul, div_mul_cancel₀ _ hw.ne']
    rw [e, one_smul] at h1
    exact (sub_left_injective h1).symm
  · have hcont : ContinuousOn (fun s : ℝ => s * f (a + s • (y - a))) (Icc 0 c⁻¹) := by fun_prop
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (inv_pos.2 hc).le hcont
      (show (1 : ℝ) ∈ Icc _ _ from ⟨by simp, by
        rw [← inv_mul_cancel₀ hc.ne']
        exact mul_le_mul_of_nonneg_left (hcf _) (inv_pos.2 hc).le⟩)
    refine ⟨a + s • (y - a), ?_⟩
    show a + f (a + s • (y - a)) • (a + s • (y - a) - a) = y
    rw [add_sub_cancel_left, smul_smul, mul_comm, show s * f (a + s • (y - a)) = 1 from hs,
      one_smul, add_sub_cancel]

/-- The differential of such a map is injective. -/
private theorem injective_radial {z : E} {f' : E →L[ℝ] ℝ} (hf : HasFDerivAt f f' z) (h0 : 0 < f z)
    (hm : MonotoneOn (fun s : ℝ => f (a + s • (z - a))) (Ici 0)) :
    Injective (f z • ContinuousLinearMap.id ℝ E + f'.smulRight (z - a)) := by
  have hd : 0 ≤ f' (z - a) := by
    have h1 : HasDerivAt (fun s : ℝ => a + s • (z - a)) (z - a) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).smul_const (z - a)).const_add a
    have e : a + (1 : ℝ) • (z - a) = z := by rw [one_smul, add_sub_cancel]
    have h2 := (e.symm ▸ hf : HasFDerivAt f f' (a + (1 : ℝ) • (z - a))).comp_hasDerivAt 1 h1
    exact (hm.derivWithin_nonneg (x := 1)).trans_eq
      (h2.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 1 (mem_Ici.2 zero_le_one)))
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv1 : f z • v + f' v • (z - a) = 0 := hv
  have hv2 : (f z + f' (z - a)) * f' v = 0 := by
    have h := congrArg f' hv1
    rw [map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul] at h
    linarith
  rw [(mul_eq_zero.1 hv2).resolve_left (by linarith), zero_smul, add_zero] at hv1
  exact (smul_eq_zero.1 hv1).resolve_left h0.ne'

end Radial

/-- The factor at a point, `c` where all coordinates are at least `l` and `1` off the
tetrahedron. -/
private def factor (c l : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  1 - (1 - c) * ∏ j, Real.smoothTransition (bary z j / l)

/-- The tetrahedron shrunk by `c` where all coordinates are at least `l`. -/
def shrinkCell (c l : ℝ) (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  centre + factor c l z • (z - centre)

variable {c l : ℝ}

private theorem contDiff_factor (c l : ℝ) : ContDiff ℝ 1 (factor c l) := by
  have h (j : Fin 4) : ContDiff ℝ 1 fun z => Real.smoothTransition (bary z j / l) :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_apply ℝ ℝ j).comp (contDiff_const.add rate.contDiff)).div_const l)
  exact contDiff_const.sub (contDiff_const.mul (contDiff_prod fun j _ => h j))

private theorem factor_mem (hc1 : c ≤ 1) (z : ℝ × ℝ × ℝ) : factor c l z ∈ Icc c 1 := by
  have h0 : 0 ≤ ∏ j, Real.smoothTransition (bary z j / l) :=
    Finset.prod_nonneg fun j _ => Real.smoothTransition.nonneg _
  have h1 : ∏ j, Real.smoothTransition (bary z j / l) ≤ 1 :=
    Finset.prod_le_one (fun j _ => Real.smoothTransition.nonneg _)
      fun j _ => Real.smoothTransition.le_one _
  unfold factor
  constructor <;> nlinarith

/-- Near the line to a face only the coordinate opposite to the face counts. -/
private theorem factor_eq (hl : 0 < l) {z : ℝ × ℝ × ℝ} {i : Fin 4} (h : ∀ j ≠ i, l ≤ bary z j) :
    factor c l z = 1 - (1 - c) * Real.smoothTransition (bary z i / l) := by
  rw [factor, Finset.prod_eq_single i (fun j _ hj => Real.smoothTransition.one_of_one_le
    ((one_le_div hl).2 (h j hj))) (by simp)]

private theorem monotoneOn_factor (hc1 : c ≤ 1) (hl : 0 < l) (hl4 : l ≤ 1 / 4) (v : ℝ × ℝ × ℝ) :
    MonotoneOn (fun s : ℝ => factor c l (centre + s • v)) (Ici 0) := by
  intro s hs t ht hst
  have hb (s : ℝ) (j : Fin 4) : bary (centre + s • v) j = 1 / 4 + s * rate v j := by
    fin_cases j <;> simp [bary_apply, rate_apply, centre]
    ring
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left (Finset.prod_le_prod
    (fun j _ => Real.smoothTransition.nonneg _) fun j _ => ?_) (sub_nonneg.2 hc1)) 1
  rw [hb, hb]
  rcases le_or_gt 0 (rate v j) with h | h
  · refine (Real.smoothTransition.le_one _).trans
      (Real.smoothTransition.one_of_one_le ((one_le_div hl).2 ?_)).ge
    linarith [mul_nonneg (mem_Ici.1 hs) h]
  · refine Real.smoothTransition.monotone ((div_le_div_iff_of_pos_right hl).2 ?_)
    linarith [mul_le_mul_of_nonpos_right hst h.le]

private theorem hasFDerivAt_shrinkCell (c l : ℝ) (z : ℝ × ℝ × ℝ) : HasFDerivAt (shrinkCell c l)
    (factor c l z • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) +
      (fderiv ℝ (factor c l) z).smulRight (z - centre)) z :=
  (((contDiff_factor c l).differentiable one_ne_zero z).hasFDerivAt.smul
    ((hasFDerivAt_id z).sub_const centre)).const_add centre

/-- **The shrinking is a move inside the tetrahedron.** -/
theorem isCellMove_shrinkCell (hc : 0 < c) (hc1 : c ≤ 1) (hl : 0 < l) (hl4 : l ≤ 1 / 4) :
    IsCellMove (shrinkCell c l) := by
  have hf := contDiff_factor c l
  refine isCellMove_of_bijective
    (contDiff_const.add (hf.smul (contDiff_id.sub contDiff_const))).contDiffOn
    (bijective_radial hf.continuous hc (fun z => (factor_mem hc1 z).1)
      (monotoneOn_factor hc1 hl hl4)) (fun z hz => ?_) fun z hz => ?_
  · obtain ⟨j, hj⟩ := not_forall.1 (show ¬ ∀ j, 0 < bary z j from hz)
    rw [shrinkCell, factor, Finset.prod_eq_zero (Finset.mem_univ j)
      (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hj) hl.le)),
      mul_zero, sub_zero, one_smul, add_sub_cancel]
  · rw [(hasFDerivAt_shrinkCell c l z).hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_closedCell z hz)]
    exact injective_radial (hf.differentiable one_ne_zero z).hasFDerivAt
      (hc.trans_le (factor_mem hc1 z).1) (monotoneOn_factor hc1 hl hl4 _)

variable {ε : ℤˣ} {r : ℝ} {i : Fin 4}

/-- A dual line runs on the diagonal far from the coupon. -/
private theorem legCurve_eq_smul (hr : 0 < r) {d : ℝ} (hd : 4 * r ≤ d) (a : ℝ × ℝ × ℝ) :
    legCurve r a d = (d / 3) • a := by
  have h : Real.smoothTransition (d / r - 3) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_sub_iff_add_le, le_div_iff₀ hr]
    linarith
  simp only [legCurve, h, sub_self, zero_smul, zero_add, one_mul]

/-- A dual line that leaves a smaller coupon. -/
private theorem legCurve_mul (hr : 0 < r) (hc : 0 < c) {s d : ℝ} (hs : s = c ∨ c ≤ s ∧ 4 * r ≤ d)
    (a : ℝ × ℝ × ℝ) : legCurve (c * r) a (s * d) = s • legCurve r a d := by
  rcases hs with rfl | ⟨hs, hd⟩
  · ext <;> simp [legCurve, mul_div_mul_left _ _ hc.ne'] <;> ring
  · have h : 4 * (c * r) ≤ s * d := by nlinarith [mul_pos hc hr]
    rw [legCurve_eq_smul (mul_pos hc hr) h, legCurve_eq_smul hr hd, smul_smul, mul_div_assoc]

/-- The points of a coupon are far from the faces. -/
theorem le_bary_rectangle (hr : 0 < r) (hr4 : r < 1 / 4) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (j : Fin 4) : (1 - 4 * r) / 8 ≤ bary (rectangle r ((ε : ℤ) : ℝ) q) j := by
  have h1 := mul_nonneg hr.le hq.1.1
  have h2 := mul_le_mul_of_nonneg_left hq.1.2 hr.le
  have h3 := mul_nonneg hr.le hq.2.1
  have h4 := mul_le_mul_of_nonneg_left hq.2.2 hr.le
  rw [bary_rectangle]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases j <;> simp <;> linarith

/-- The shrinking makes coupons smaller. -/
theorem shrinkCell_rectangle (hr : 0 < r) (hr4 : r < 1 / 4) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    shrinkCell c ((1 - 4 * r) / 8) (rectangle r ((ε : ℤ) : ℝ) q) =
      rectangle (c * r) ((ε : ℤ) : ℝ) q := by
  have hl : 0 < (1 - 4 * r) / 8 := by linarith
  rw [shrinkCell, factor_eq hl (i := 0) fun j _ => le_bary_rectangle hr hr4 hq j,
    Real.smoothTransition.one_of_one_le ((one_le_div hl).2 (le_bary_rectangle hr hr4 hq 0))]
  ext <;> simp [rectangle, rectangleRate_apply, centre] <;> ring

/-- The points of a dual line are far from the other faces. -/
private theorem lt_bary_dualLine (hr : 0 < r) (hr4 : r < 1 / 4) {y : ℝ}
    (hy : y ∈ Icc 0 ((1 - 2 * r) / 4)) {j : Fin 4} (hj : j ≠ i) :
    (1 - 4 * r) / 8 < bary (dualLine ε r i y) j := by
  rcases le_total (4 * r) (1 - 4 * y) with h | h
  · rw [dualLine, legCurve_eq_smul hr h]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hj | (simp [inCube, bary_apply, ofCube]; linarith)
  · obtain ⟨A, B, C, hd, he, hABC⟩ := exists_legCurve_eq r (1 - 4 * y)
    obtain ⟨hA, -, hB, -, hC, -⟩ := hABC hr hr4 (by linarith [hy.2]) (by linarith [hy.1])
    rw [dualLine, he]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hj | (simp [inCube, bary_apply, ofCube]; linarith)

/-- The factor at a point of a dual line. -/
private theorem factor_dualLine (hr : 0 < r) (hr4 : r < 1 / 4) {y : ℝ}
    (hy : y ∈ Icc 0 ((1 - 2 * r) / 4)) : factor c ((1 - 4 * r) / 8) (dualLine ε r i y) =
      1 - (1 - c) * Real.smoothTransition (y / ((1 - 4 * r) / 8)) := by
  rw [factor_eq (i := i) (by linarith) fun j hj => (lt_bary_dualLine hr hr4 hy hj).le,
    bary_dualLine]

/-- **The shrinking carries dual lines to dual lines.** -/
theorem exists_shrinkCell_dualLine (hc : 0 < c) (hc1 : c ≤ 1) (hr : 0 < r) (hr4 : r < 1 / 4)
    {x : ℝ} (hx : x ∈ Icc 0 ((1 - 2 * (c * r)) / 4)) : ∃ y ∈ Icc 0 ((1 - 2 * r) / 4),
      shrinkCell c ((1 - 4 * r) / 8) (dualLine ε r i y) = dualLine ε (c * r) i x := by
  have hl : 0 < (1 - 4 * r) / 8 := by linarith
  let ρ (y : ℝ) : ℝ := 1 - (1 - c) * Real.smoothTransition (y / ((1 - 4 * r) / 8))
  have hρ : Continuous ρ := by fun_prop
  have h0 : ρ 0 = 1 := by simp [ρ]
  have h1 {y : ℝ} (hy : (1 - 4 * r) / 8 ≤ y) : ρ y = c := by
    simp only [ρ, Real.smoothTransition.one_of_one_le ((one_le_div hl).2 hy)]
    ring
  have h2 : ContinuousOn (fun y => (1 - ρ y * (1 - 4 * y)) / 4) (Icc 0 ((1 - 2 * r) / 4)) := by
    fun_prop
  obtain ⟨y, hy, e⟩ := intermediate_value_Icc (by linarith) h2 (show x ∈ Icc _ _ by
    rw [h0, h1 (by linarith)]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  refine ⟨y, hy, ?_⟩
  have e1 : 1 - 4 * x = ρ y * (1 - 4 * y) := by linarith [e]
  have h3 : ρ y = c ∨ c ≤ ρ y ∧ 4 * r ≤ 1 - 4 * y := by
    rcases le_total ((1 - 4 * r) / 8) y with h | h
    · exact .inl (h1 h)
    · exact .inr ⟨le_sub_comm.1 (mul_le_of_le_one_right (sub_nonneg.2 hc1)
        (Real.smoothTransition.le_one _)), by linarith⟩
  rw [shrinkCell, factor_dualLine hr hr4 hy, dualLine, dualLine, e1, legCurve_mul hr hc h3]
  ext <;> simp [ofCube, centre, ρ] <;> ring

/-- **The differential of the shrinking along a dual line** stretches the directions of the face. -/
theorem exists_hasFDerivAt_shrinkCell (hc : 0 < c) (hc1 : c ≤ 1) (hr : 0 < r) (hr4 : r < 1 / 4)
    {y : ℝ} (hy : y ∈ Icc 0 ((1 - 2 * r) / 4)) :
    ∃ L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ,
      HasFDerivAt (shrinkCell c ((1 - 4 * r) / 8)) L (dualLine ε r i y) ∧ Injective L ∧
      ∃ s > (0 : ℝ), ∀ v, rate v i = 0 → L v = s • v := by
  have hl : 0 < (1 - 4 * r) / 8 := by linarith
  set z := dualLine ε r i y
  have h0 := hc.trans_le (factor_mem (l := (1 - 4 * r) / 8) hc1 z).1
  have h1 := ((contDiff_factor c ((1 - 4 * r) / 8)).differentiable one_ne_zero z).hasFDerivAt
  refine ⟨_, hasFDerivAt_shrinkCell _ _ _, injective_radial h1 h0
    (monotoneOn_factor hc1 hl (by linarith) _), _, h0, fun v hv => ?_⟩
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, ∀ j ≠ i, (1 - 4 * r) / 8 < bary (z + t • v) j := by
    refine Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun hj => ?_
    have h3 : Continuous fun t : ℝ => bary (z + t • v) j :=
      (continuous_apply j).comp (continuous_const.add (rate.continuous.comp (by fun_prop)))
    refine h3.continuousAt.eventually (lt_mem_nhds ?_)
    simpa using lt_bary_dualLine hr hr4 hy hj
  have h4 : HasDerivAt (fun t : ℝ => factor c ((1 - 4 * r) / 8) (z + t • v)) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (factor c ((1 - 4 * r) / 8) z)).congr_of_eventuallyEq
      (h2.mono fun t ht => ?_)
    show factor c _ (z + t • v) = factor c _ z
    rw [factor_eq hl fun j hj => (ht j hj).le, bary_add_smul_apply hv,
      factor_eq hl fun j hj => (lt_bary_dualLine hr hr4 hy hj).le]
  have h5 := (h1.hasLineDerivAt v).unique h4
  rw [add_apply, ContinuousLinearMap.smulRight_apply, h5, zero_smul, add_zero]
  rfl

end FurtherTheorems.GeneralisedOrbifolds

end
