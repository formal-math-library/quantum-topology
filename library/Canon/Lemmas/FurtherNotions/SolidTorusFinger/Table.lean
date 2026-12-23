/-
The table of the regions of the torus with a finger.
-/
import Canon.Lemmas.BorderedFloer.DiagonalTorus.Cells
import Canon.Lemmas.FloerAnalysis.HS.RegionTable
import Canon.Lemmas.FurtherNotions.SolidTorusFinger.Faces
import Canon.Lemmas.SingularHomology.EulerBands

/-!
# The table of the regions

Near the puncture the two triangles are the quadrants below the horizontal circle, so the basepoint
and all other sectors are in the large region.

## Main definitions

* `BorderedFloer.FingerTorus.table`: the table.
-/

noncomputable section

open Set Metric Complex HeegaardFloer HeegaardFloer.AngleTorus BorderedFloer.AnalyticDiagramTest
open FloerTheory.BorderedNice (circlePoint)
open scoped Real

namespace BorderedFloer.FingerTorus

/-- Near the puncture the triangles are the quadrants below the horizontal circle. -/
theorem proj_mem_piece_near {z : ℂ} (hz : ‖z‖ < 1) :
    (0 < z.im → z.re ≠ 0 → proj z ∈ proj '' piece none) ∧
      (‖z‖ ≤ 1 / 2 → z.im < 0 → 0 < z.re → proj z ∈ proj '' piece (some 0)) ∧
      (‖z‖ ≤ 1 / 2 → z.im < 0 → z.re < 0 → proj z ∈ proj '' piece (some 1)) := by
  have hπ := Real.pi_gt_three
  have hr := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)
  have hi := abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt hz)
  have hi' : |z.im| < 3 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hc : 1 / 2 ≤ Real.cos z.re := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := z.re)]
  have hs : proj z = proj ⟨z.re + 2 * π, z.im⟩ := Prod.ext (Circle.periodic_exp _).symm rfl
  have hc' : Real.cos (z.re + 2 * π) = Real.cos z.re := Real.cos_add_two_pi _
  have hlow : ‖z‖ ≤ 1 / 2 → z.re ≠ 0 → -Real.cos z.re < z.im := fun h h0 => by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := z.re)
    have h2 := Complex.sq_norm z
    rw [Complex.normSq_apply] at h2
    have h3 := abs_le.1 ((Complex.abs_re_le_norm z).trans h)
    have h4 := abs_le.1 ((Complex.abs_im_le_norm z).trans h)
    nlinarith
  refine ⟨fun h h0 => ?_, fun h h0 h1 => ?_, fun h h0 h1 => ?_⟩
  · rcases lt_or_gt_of_ne h0 with h1 | h1
    · exact hs ▸ (proj_mem_piece (z := ⟨z.re + 2 * π, z.im⟩) (by show 0 < _ + _; linarith)
        (by show _ + _ < _; linarith) hi').2.2.2.1 h (by rw [hc']; linarith)
    · exact (proj_mem_piece h1 (by linarith) hi').2.2.2.1 h (by linarith)
  · exact (proj_mem_piece h1 (by linarith) hi').1 (hlow h h1.ne') h0 (by linarith)
  · exact hs ▸ (proj_mem_piece (z := ⟨z.re + 2 * π, z.im⟩) (by show 0 < _ + _; linarith)
      (by show _ + _ < _; linarith) hi').2.1 (by rw [hc']; exact hlow h h1.ne) h0
      (by show _ ≤ _ + _; linarith)

/-- The inverse of the chart at the puncture in polar coordinates. -/
theorem endChart_symm_polar (r t : ℝ) : fingerTorus.endChart.symm ((r : ℂ) * circlePoint t) =
    proj ((r : ℂ) * circlePoint (t + π / 4)) :=
  (DiagonalCells.endChart_symm _).trans (congrArg proj (DiagonalCells.rotation_symm_mul r t))

/-- Polar coordinates. -/
theorem polar_spec {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ((r : ℂ) * circlePoint t).re = r * Real.cos t ∧
    ((r : ℂ) * circlePoint t).im = r * Real.sin t ∧ ‖(r : ℂ) * circlePoint t‖ = r := by
  refine ⟨?_, ?_, ?_⟩
  · rw [re_ofReal_mul, circlePoint, exp_ofReal_mul_I_re]
  · rw [im_ofReal_mul, circlePoint, exp_ofReal_mul_I_im]
  · rw [norm_mul, norm_real, Real.norm_of_nonneg hr, FloerTheory.BorderedNice.norm_circlePoint,
      mul_one]

/-- The sectors at the puncture in polar coordinates. -/
theorem endChart_symm_mem {r t : ℝ} (hr : r ∈ Ioo 0 1) :
    (0 < Real.sin (t + π / 4) → Real.cos (t + π / 4) ≠ 0 →
      fingerTorus.endChart.symm ((r : ℂ) * circlePoint t) ∈ proj '' piece none) ∧
    (r ≤ 1 / 2 → Real.sin (t + π / 4) < 0 → 0 < Real.cos (t + π / 4) →
      fingerTorus.endChart.symm ((r : ℂ) * circlePoint t) ∈ proj '' piece (some 0)) ∧
    (r ≤ 1 / 2 → Real.sin (t + π / 4) < 0 → Real.cos (t + π / 4) < 0 →
      fingerTorus.endChart.symm ((r : ℂ) * circlePoint t) ∈ proj '' piece (some 1)) := by
  obtain ⟨h1, h2, h3⟩ := polar_spec hr.1.le (t + π / 4)
  obtain ⟨k1, k2, k3⟩ := proj_mem_piece_near (h3.trans_lt hr.2)
  rw [endChart_symm_polar]
  exact ⟨fun a b => k1 (h2 ▸ mul_pos hr.1 a) (h1 ▸ mul_ne_zero hr.1.ne' b),
    fun a b c => k2 (h3.trans_le a) (h2 ▸ mul_neg_of_pos_of_neg hr.1 b) (h1 ▸ mul_pos hr.1 c),
    fun a b c => k3 (h3.trans_le a) (h2 ▸ mul_neg_of_pos_of_neg hr.1 b)
      (h1 ▸ mul_neg_of_pos_of_neg hr.1 c)⟩

/-- The direction of the basepoint is in the large region. -/
theorem baseRay_subset : fingerTorus.baseRay ⊆ proj '' piece none := by
  rintro _ ⟨t, ht, rfl⟩
  have h := (endChart_symm_mem (t := 0) ht).1
  rw [zero_add, Real.sin_pi_div_four, Real.cos_pi_div_four,
    show circlePoint 0 = 1 by simp [circlePoint], mul_one] at h
  exact h (by positivity) (by positivity)

/-- The regions of the sectors at the puncture. -/
def sector : Fin 5 → Option (Fin 3) := ![none, some 0, some 1, none, none]

/-- The middles of the sectors at the puncture. -/
theorem sectorPoint_eq (j : Fin (4 * 1 + 1)) : fingerTorus.sectorPoint j =
    fingerTorus.endChart.symm (((1 / 2 : ℝ) : ℂ) * circlePoint
      ((![-(π / 8), -(π / 2), -π, -(3 * π / 2), -(15 * π / 8)] : Fin 5 → ℝ) j)) := by
  have hh : (((1 / 2 : ℝ)) : ℂ) = 1 / 2 := by push_cast; rfl
  rw [hh]
  refine congrArg (fun t : ℝ => fingerTorus.endChart.symm ((1 / 2 : ℂ) * circlePoint t)) ?_
  fin_cases j <;> simp [fingerTorus, directions] <;> ring

/-- The sectors at the puncture are in these regions. -/
theorem sectorPoint_mem (j : Fin (4 * 1 + 1)) :
    fingerTorus.sectorPoint j ∈ proj '' piece (sector j) := by
  have hπ := Real.pi_pos
  have key := fun t => endChart_symm_mem (t := t) (r := 1 / 2) (by norm_num)
  rw [sectorPoint_eq]
  fin_cases j
  · refine (key (-(π / 8))).1 ?_ (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  · exact (key (-(π / 2))).2.1 le_rfl (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  · refine (key (-π)).2.2 le_rfl (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)) ?_
    rw [← Real.cos_neg]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  · have e : -(3 * π / 2) + π / 4 = 3 * π / 4 - 2 * π := by ring
    refine (key (-(3 * π / 2))).1 ?_ ?_
    · rw [e, Real.sin_sub_two_pi]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    · rw [e, Real.cos_sub_two_pi]
      exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)).ne
  · have e : -(15 * π / 8) + π / 4 = 3 * π / 8 - 2 * π := by ring
    refine (key (-(15 * π / 8))).1 ?_ ?_
    · rw [e, Real.sin_sub_two_pi]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    · rw [e, Real.cos_sub_two_pi]
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'

/-- The crossings are all. -/
theorem mem_inter_iff (q : AngleTorus) :
    q ∈ fingerTorus.alphaSet ∩ fingerTorus.betaSet ↔ ∃ c, crossingPoint c = q := by
  have hπ := Real.pi_gt_three
  constructor
  · rintro ⟨hA, hB⟩
    have hB' := (mem_curves q).2.1 hB
    rcases (mem_curves q).1.1 hA with h | h
    · refine ⟨1, Prod.ext h.symm ?_⟩
      rw [hB', h, Circle.coe_one, one_re]
      rfl
    · obtain ⟨x, ⟨h0, h1⟩, hx⟩ := exists_angle 0 q.1
      rw [h, ← hx, Circle.coe_exp, exp_ofReal_mul_I_re, ← Circle.exp_zero] at hB'
      have hc := eq_of_exp_eq hB' (abs_lt.2 ⟨by linarith [Real.neg_one_le_cos x],
        by linarith [Real.cos_le_one x]⟩)
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 (neg_eq_zero.1 hc.symm)
      have k0 : (-1 : ℝ) < k := by nlinarith
      have k1 : (k : ℝ) < 2 := by nlinarith
      have k0' : -1 < k := by exact_mod_cast k0
      have k1' : k < 2 := by exact_mod_cast k1
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact ⟨0, Prod.ext ((congrArg Circle.exp (by rw [hk]; push_cast; ring)).trans hx) h.symm⟩
      · exact ⟨2, Prod.ext ((congrArg Circle.exp (by rw [hk]; push_cast; ring)).trans hx) h.symm⟩
  · rintro ⟨c, rfl⟩
    have h := isStraightening_crossingChart c
    have h0 := proj_chartPoint_mem (mem_ball_self one_pos) c
    rw [← crossingChart_symm, ← h.map_self, (crossingChart c).left_inv h.mem_source, h.map_self]
      at h0
    exact ⟨h0.1.2 rfl, h0.2.2 rfl⟩

/-- The crossings differ. -/
theorem crossingPoint_injective : Function.Injective crossingPoint := by
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_four
  have h0 : ∀ {x y : ℝ}, |x - y| < 2 * π → x ≠ y → Circle.exp x ≠ Circle.exp y :=
    fun h hne e => hne (eq_of_exp_eq e h)
  have h1 : Circle.exp (π / 2) ≠ 1 := Circle.exp_zero ▸ h0 (abs_lt.2 ⟨by linarith, by linarith⟩)
    (by linarith)
  have h2 : Circle.exp (3 * π / 2) ≠ 1 := Circle.exp_zero ▸
    h0 (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith)
  have h3 : Circle.exp (π / 2) ≠ Circle.exp (3 * π / 2) :=
    h0 (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith)
  intro c d h
  have e : (crossingPoint c).1 = (crossingPoint d).1 := congrArg Prod.fst h
  fin_cases c <;> fin_cases d
  exacts [rfl, absurd e h1, absurd e h3, absurd e.symm h1, rfl, absurd e.symm h2, absurd e.symm h3,
    absurd e h2, rfl]

/-- The pieces are not empty. -/
theorem piece_nonempty (o : Option (Fin 3)) : (piece o).Nonempty := by
  have h : ∀ c j, (piece (quarter c j)).Nonempty := fun c j =>
    image_nonempty.1 ⟨_, crossingChart_quarter c j⟩
  match o with
  | none => exact h 0 1
  | some 0 => exact h 0 2
  | some 1 => exact h 1 0
  | some 2 => exact h 0 0

/-- The basepoint has a direction. -/
theorem baseRay_nonempty : fingerTorus.baseRay.Nonempty :=
  ⟨_, 1 / 2, by norm_num, rfl⟩

/-- In the plane the curves are the axes of the charts. -/
theorem crossingChart_axes (c : Fin 3) (q : AngleTorus) (hq : q ∈ (crossingChart c).source) :
    (q ∈ fingerTorus.alphaSet ↔ (crossingChart c q).im = 0) ∧
      (q ∈ fingerTorus.betaSet ↔ (crossingChart c q).re = 0) := by
  have h := proj_chartPoint_mem (w := crossingChart c q)
    ((isStraightening_crossingChart c).target_eq ▸ (crossingChart c).map_source hq) c
  rwa [← crossingChart_symm, (crossingChart c).left_inv hq] at h

/-- **The table of the regions.** -/
def table : FloerAnalysis.RegionTable (fun _ : Fin 1 => fingerTorus.alphaSet)
    (fun _ : Fin 1 => fingerTorus.betaSet) fingerTorus.baseRay (Fin 3) (Fin 3) where
  region n := proj '' piece (some n)
  region_mem n := by
    obtain ⟨z, hz⟩ := piece_nonempty (some n)
    have h : proj z ∈ proj '' piece (some n) := ⟨z, hz, rfl⟩
    refine ⟨proj z, ?_, ?_⟩ <;> rw [BorderedFloer.offCurves_eq]
    · exact compl_curves ▸ mem_iUnion.2 ⟨_, h⟩
    · exact connectedComponentIn_eq h
  region_injective n m h := by
    obtain ⟨z, hz⟩ := piece_nonempty (some n)
    have h' : proj z ∈ proj '' piece (some m) :=
      (show proj '' piece (some n) = proj '' piece (some m) from h) ▸ ⟨z, hz, rfl⟩
    exact Option.some_injective _ (eq_of_mem_image ⟨z, hz, rfl⟩ h')
  disc n := by
    obtain ⟨Φ, hc, hi, -, hb, -⟩ := exists_face n
    have e : proj '' piece (some n) = (proj ∘ Φ) '' ball 0 1 := by rw [← hb, image_comp]
    exact (AlgebraicTopology.nonempty_homeomorph_image_of_isCompact (isCompact_closedBall 0 1)
      (continuous_proj.comp_continuousOn hc) hi ball_subset_closedBall).map
        fun f => (Homeomorph.setCongr e).trans f.symm
  disjoint_marked n := disjoint_left.2 fun q hq hq' =>
    Option.some_ne_none n (eq_of_mem_image hq (baseRay_subset hq'))
  exists_region p hp hd := by
    rw [BorderedFloer.offCurves_eq] at hp hd
    obtain ⟨o, ho⟩ := mem_iUnion.1 (compl_curves ▸ hp)
    cases o with
    | some n => exact ⟨n, ho⟩
    | none =>
      obtain ⟨w, hw⟩ := baseRay_nonempty
      exact absurd hw (disjoint_left.1 hd ((connectedComponentIn_eq ho).ge (baseRay_subset hw)))
  crossing := Equiv.ofBijective (fun c => ⟨crossingPoint c, by
      rw [(EmbeddedDomain.curveUnion_curves fingerTorus).1,
        (EmbeddedDomain.curveUnion_curves fingerTorus).2]
      exact (mem_inter_iff _).2 ⟨c, rfl⟩⟩)
    ⟨fun c d h => crossingPoint_injective (congrArg Subtype.val h), fun ⟨q, hq⟩ => by
      rw [(EmbeddedDomain.curveUnion_curves fingerTorus).1,
        (EmbeddedDomain.curveUnion_curves fingerTorus).2] at hq
      obtain ⟨c, hc⟩ := (mem_inter_iff q).1 hq
      exact ⟨c, Subtype.ext hc⟩⟩
  chart := crossingChart
  straightening c := isStraightening_crossingChart c
  axes c q hq := by
    rw [(EmbeddedDomain.curveUnion_curves fingerTorus).1,
      (EmbeddedDomain.curveUnion_curves fingerTorus).2]
    exact crossingChart_axes c q hq
  quarter := quarter
  quarter_some c j n h := h ▸ crossingChart_quarter c j
  quarter_none c j h := by
    obtain ⟨w, hw⟩ := baseRay_nonempty
    refine ⟨w, hw, ?_⟩
    rw [BorderedFloer.offCurves_eq]
    exact (connectedComponentIn_eq (h ▸ crossingChart_quarter c j)).ge (baseRay_subset hw)

end BorderedFloer.FingerTorus
