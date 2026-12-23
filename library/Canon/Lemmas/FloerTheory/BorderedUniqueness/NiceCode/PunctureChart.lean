/-
The chart at the puncture in which the two loops of a torus diagram are the two axes.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Neck
import Canon.Lemmas.BorderedFloer.Gluing.NiceBordered
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Loops
import Canon.Lemmas.FloerTheory.BorderedUniqueness.NiceCode.AngleMap
import Canon.Lemmas.FloerAnalysis.LSP.DiscFamilies

/-!
# The chart at the puncture

The holomorphic chart at the puncture, followed by a change of the angle, sends the four ends to
the four half axes: the end of the direction `j` is `endOf j`.  The chart is joined to a standard
disc through embedded discs, so it keeps the orientation.

## Main definitions

* `FloerTheory.BorderedUniqueness.NiceCode.endOf`: the end of a half axis.
* `FloerTheory.BorderedUniqueness.NiceCode.punctureChart`: the chart.
-/

open Set Filter Topology Metric HeegaardFloer BorderedFloer BorderedFloer.AnalyticDiagramTest
  BorderedFloer.Gluing
open FloerAnalysis FloerAnalysis.Cells
open scoped Real ComplexConjugate Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.NiceCode

/-- The end on the half axis in the direction `j`. -/
def endOf (j : ZMod 4) : Fin (4 * 1) := (![0, 3, 2, 1] : Fin 4 → Fin 4) j

theorem endOf_bijective : Function.Bijective endOf := by decide

/-- The half axes of the real axis carry the first arc. -/
theorem matching_endOf (j : ZMod 4) :
    torusCircle.matching (endOf j) = if j = 0 ∨ j = 2 then 0 else 1 := by
  revert j; decide

/-- Consecutive ends are the two sides of a quarter other than the first. -/
theorem exists_endOf_pair {q q' : Fin (4 * 1)} (h : q'.val = q.val + 1) :
    ∃ j : ZMod 4, j ≠ 0 ∧ endOf j = q' ∧ endOf (j + 1) = q := by
  revert q q'; decide

variable (H : AnalyticBorderedDiagram torusCircle)

/-- The ends counterclockwise from the first. -/
def endAngle : ℕ → ℝ
  | 0 => H.angle 0
  | 1 => H.angle 3 + 2 * π
  | 2 => H.angle 2 + 2 * π
  | 3 => H.angle 1 + 2 * π
  | _ => H.angle 0 + 2 * π

theorem endAngle_lt : ∀ i < 4, endAngle H i < endAngle H (i + 1) := by
  intro i hi
  have h := H.angle_spec.2
  have ha := H.angle_spec.1
  interval_cases i <;> simp only [endAngle]
  · linarith [(h 0).2, (h 3).1]
  · linarith [ha (show (2 : Fin (4 * 1)) < 3 by decide)]
  · linarith [ha (show (1 : Fin (4 * 1)) < 2 by decide)]
  · linarith [ha (show (0 : Fin (4 * 1)) < 1 by decide)]

/-- The change of the angle that takes the quarter turns to the ends. -/
def angleMap : ℝ ≃ₜ ℝ := (exists_angleMap (endAngle_lt H) rfl).choose

theorem angleMap_strictMono : StrictMono (angleMap H) :=
  (exists_angleMap (endAngle_lt H) rfl).choose_spec.1

theorem angleMap_equivariant : IsTurnEquivariant (angleMap H) :=
  (exists_angleMap (endAngle_lt H) rfl).choose_spec.2.1

theorem angleMap_quarter {i : ℕ} (hi : i ≤ 4) : angleMap H (i * (π / 2)) = endAngle H i :=
  (exists_angleMap (endAngle_lt H) rfl).choose_spec.2.2 i hi

/-- A quarter turn goes to its end. -/
theorem polar_angleMap (r : ℝ) (i : ℤ) :
    polar r (angleMap H (i * (π / 2))) = polar r (H.angle (endOf (i : ZMod 4))) := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, i = ((i : ZMod 4).val : ℤ) + 4 * k :=
    ⟨i / 4, by rw [ZMod.val_intCast]; omega⟩
  have hv : ∀ j : ZMod 4,
      polar r (angleMap H (j.val * (π / 2))) = polar r (H.angle (endOf j)) := by
    intro j
    have hj : j.val ≤ 4 := (ZMod.val_lt j).le
    rw [angleMap_quarter H hj]
    have hadd : ∀ a : ℝ, polar r (a + 2 * π) = polar r a := fun a => by
      simpa using polar_add_int r a 1
    rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl
    · rfl
    all_goals exact hadd _
  rw [show (i : ℝ) * (π / 2) = (((i : ZMod 4).val : ℕ) : ℝ) * (π / 2) + k * (2 * π) by
    conv_lhs => rw [hk]
    push_cast
    ring, (angleMap_equivariant H).add_int, polar_add_int, hv]

/-- The plane map that takes the half axes to the ends. -/
def endMap : ℂ ≃ₜ ℂ := coneHomeomorph (angleMap H) (angleMap_equivariant H)

theorem norm_endMap (z : ℂ) : ‖endMap H z‖ = ‖z‖ := norm_coneMap _ z

theorem endMap_polar {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) :
    endMap H (polar r φ) = polar r (angleMap H φ) :=
  coneMap_polar (angleMap_equivariant H) hr φ

/-- A point of a half axis goes to the point of its end. -/
theorem endMap_dir {r : ℝ} (hr : 0 ≤ r) (j : ZMod 4) :
    endMap H ((r : ℂ) * dir j) = polar r (H.angle (endOf j)) := by
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective j
  have h : (r : ℂ) * dir (i : ZMod 4) = polar r (i * (π / 2)) := by simp [dir_eq_polar, polar]
  rw [h, endMap_polar H hr, polar_angleMap]

/-- The chart at the puncture with the loops on the axes. -/
def punctureChart : OpenPartialHomeomorph H.Surface ℂ :=
  H.endChart.transHomeomorph (endMap H).symm

theorem punctureChart_target : (punctureChart H).target = ball 0 1 := by
  ext z
  simp [punctureChart, H.endChart_spec.2.2.1, norm_endMap]

theorem punctureChart_symm (z : ℂ) :
    (punctureChart H).symm z = H.endChart.symm (endMap H z) := rfl

theorem punctureChart_symm_zero : (punctureChart H).symm 0 = H.puncture := by
  rw [punctureChart_symm, show endMap H 0 = 0 from norm_eq_zero.1 (by rw [norm_endMap, norm_zero]),
    ← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]

/-- A point of a half axis is the point of its ray. -/
theorem punctureChart_symm_dir {r : ℝ} (hr : 0 ≤ r) (j : ZMod 4) :
    (punctureChart H).symm ((r : ℂ) * dir j) = rayPoint H (endOf j) r := by
  rw [punctureChart_symm, endMap_dir H hr]
  rfl

/-- In the chart an arc is one of the axes. -/
theorem mem_arc_iff {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (s : Fin 2) :
    (punctureChart H).symm z ∈ range (H.arc s) ↔ if s = 0 then z.im = 0 else z.re = 0 := by
  have hG : endMap H z ∈ ball (0 : ℂ) 1 := by simpa [norm_endMap] using hz
  rw [punctureChart_symm, H.arc_rays s _ hG]
  have hn := norm_nonneg z
  constructor
  · rintro (h | ⟨q, hq, hz'⟩)
    · have : z = 0 := norm_eq_zero.1 (by rw [← norm_endMap H z, h, norm_zero])
      subst this
      split_ifs <;> rfl
    · obtain ⟨j, rfl⟩ := endOf_bijective.2 q
      rw [norm_endMap] at hz'
      rw [show z = (‖z‖ : ℂ) * dir j from (endMap H).injective (hz'.trans (endMap_dir H hn j).symm)]
      rw [matching_endOf] at hq
      subst hq
      rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
        simp [dir, show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
          show (3 : ZMod 4).val = 3 from rfl, pow_succ,
          show (1 : ZMod 4) ≠ 0 by decide, show (1 : ZMod 4) ≠ 2 by decide,
          show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 2 by decide]
  · intro h
    have key : ∀ j : ZMod 4, z = (‖z‖ : ℂ) * dir j → torusCircle.matching (endOf j) = s →
        endMap H z = 0 ∨ ∃ q, torusCircle.matching q = s ∧
          endMap H z = (‖endMap H z‖ : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I) :=
      fun j he hm => Or.inr ⟨endOf j, hm, by
        rw [norm_endMap]; conv_lhs => rw [he]
        exact endMap_dir H hn j⟩
    obtain ⟨x, y⟩ := z
    fin_cases s <;> simp at h <;> subst h
    · rcases le_total 0 x with hx | hx
      · refine key 0 ?_ rfl
        rw [show (⟨x, 0⟩ : ℂ) = (x : ℂ) from rfl, Complex.norm_real, Real.norm_of_nonneg hx]
        simp [dir]
      · refine key 2 ?_ rfl
        rw [show (⟨x, 0⟩ : ℂ) = (x : ℂ) from rfl, Complex.norm_real, Real.norm_of_nonpos hx]
        simp [dir, show (2 : ZMod 4).val = 2 from rfl]
    · have e : (⟨0, y⟩ : ℂ) = (y : ℂ) * Complex.I := Complex.ext (by simp) (by simp)
      rcases le_total 0 y with hy | hy
      · refine key 1 ?_ rfl
        rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy, Complex.norm_I, mul_one]
        simp [dir, show (1 : ZMod 4).val = 1 from rfl]
      · refine key 3 ?_ rfl
        rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonpos hy, Complex.norm_I, mul_one]
        simp [dir, show (3 : ZMod 4).val = 3 from rfl, pow_succ]

/-- In the chart the α-curves are the two axes. -/
theorem mem_alphaSet_iff {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (punctureChart H).symm z ∈ H.alphaSet ↔ z.im = 0 ∨ z.re = 0 := by
  have hsrc : (punctureChart H).symm z ∈ H.endChart.source :=
    (punctureChart H).map_target ((punctureChart_target H).symm ▸ hz)
  have h0 := mem_arc_iff H hz 0
  have h1 := mem_arc_iff H hz 1
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at h0 h1
  rw [← h0, ← h1]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl (by rw [mem_singleton_iff.1 h]; exact ⟨1, (H.arc_spec.1 0).2.1⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact absurd hsrc (Set.disjoint_left.1 (H.circle_spec.2.1 i).2 hi)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      fin_cases i
      exacts [Or.inl hi, Or.inr hi]
  · rintro (h | h) <;> exact Or.inr (mem_iUnion.2 ⟨_, h⟩)

theorem notMem_betaSet_of_mem_source {x : H.Surface} (hx : x ∈ H.endChart.source) :
    x ∉ H.betaSet := fun h => by
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  exact Set.disjoint_left.1 (H.circle_spec.1 j).2 hj hx

/-- The corner `i` at the puncture, in polar coordinates of the holomorphic chart. -/
theorem mem_punctureCorner_iff (i : ℤ) {x : H.Surface} :
    x ∈ (punctureChart H).symm '' sector (i : ZMod 4) ↔ ∃ r ∈ Ioo (0 : ℝ) 1,
      ∃ φ ∈ Ioo (angleMap H (i * (π / 2))) (angleMap H ((i + 1) * (π / 2))),
        x = H.endChart.symm (polar r φ) := by
  have hm := angleMap_strictMono H
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨r, hr, φ, hφ, rfl⟩ := exists_polar_of_mem_sector hz
    exact ⟨r, hr, _, ⟨hm hφ.1, hm hφ.2⟩, by rw [punctureChart_symm, endMap_polar H hr.1.le]⟩
  · rintro ⟨r, hr, φ, hφ, rfl⟩
    refine ⟨polar r ((angleMap H).symm φ), polar_mem_sector hr ⟨?_, ?_⟩, ?_⟩
    · rw [← hm.lt_iff_lt, (angleMap H).apply_symm_apply]; exact hφ.1
    · rw [← hm.lt_iff_lt, (angleMap H).apply_symm_apply]; exact hφ.2
    · rw [punctureChart_symm, endMap_polar H hr.1.le, (angleMap H).apply_symm_apply]

/-- The corners at the puncture are apart. -/
theorem eq_of_mem_punctureCorner {j j' : ZMod 4} {x : H.Surface}
    (h : x ∈ (punctureChart H).symm '' sector j) (h' : x ∈ (punctureChart H).symm '' sector j') :
    j = j' := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨w, hw, he⟩ := h'
  have hb : ∀ {k : ZMod 4} {v : ℂ}, v ∈ sector k → v ∈ (punctureChart H).target := fun hv =>
    (punctureChart_target H).symm ▸ Manifold3.sector_subset_ball _ hv
  rw [(punctureChart H).symm.injOn (hb hw) (hb hz) he] at hw
  exact Manifold3.sector_eq_of_mem hz hw

/-- A point of the chart off the α-curves is in a corner at the puncture. -/
theorem exists_mem_punctureCorner {x : H.Surface} (hx : x ∈ H.endChart.source)
    (ha : x ∉ H.alphaSet) : ∃ j, x ∈ (punctureChart H).symm '' sector j := by
  set z := punctureChart H x
  have hz : z ∈ ball (0 : ℂ) 1 := punctureChart_target H ▸ (punctureChart H).map_source hx
  have hinv : (punctureChart H).symm z = x := (punctureChart H).left_inv hx
  have h := (mem_alphaSet_iff H hz).not.1 (hinv.symm ▸ ha)
  push Not at h
  obtain ⟨j, hj⟩ := Manifold3.exists_mem_sector (mem_ball_zero_iff.1 hz) h.2 h.1
  exact ⟨j, z, hj, hinv⟩

/-- A corner at the puncture misses the curves. -/
theorem punctureCorner_subset (j : ZMod 4) :
    (punctureChart H).symm '' sector j ⊆
      H.endChart.source \ (H.alphaSet ∪ H.betaSet) := by
  rintro _ ⟨z, hz, rfl⟩
  have hb := Manifold3.sector_subset_ball j hz
  have hs : (punctureChart H).symm z ∈ H.endChart.source :=
    (punctureChart H).map_target ((punctureChart_target H).symm ▸ hb)
  refine ⟨hs, fun h => h.elim (fun ha => ?_) (notMem_betaSet_of_mem_source H hs)⟩
  rcases (mem_alphaSet_iff H hb).1 ha with h | h
  · exact Manifold3.im_ne_zero_of_mem_sector hz h
  · exact Manifold3.re_ne_zero_of_mem_sector hz h

/-- Beside the end of a half axis, near it, are its two corners. -/
theorem exists_wedge (i : ℤ) (v : Bool) : ∃ K > (0 : ℝ), ∀ z : ℂ, ‖z‖ < 1 →
    0 < sgn v * (conj (polar 1 (angleMap H (i * (π / 2)))) * z).im →
    sgn v * (conj (polar 1 (angleMap H (i * (π / 2)))) * z).im <
        K * (conj (polar 1 (angleMap H (i * (π / 2)))) * z).re →
    H.endChart.symm z ∈
      (punctureChart H).symm '' sector ((if v then i else i - 1 : ℤ) : ZMod 4) := by
  set θ := angleMap H (i * (π / 2)) with hθ
  have hm := angleMap_strictMono H
  set d := min (angleMap H (((i : ℝ) + 1) * (π / 2)) - θ) (θ - angleMap H (((i : ℝ) - 1) * (π / 2)))
  have hd : 0 < d := lt_min (sub_pos.2 (hm (by linarith [Real.pi_pos])))
    (sub_pos.2 (hm (by linarith [Real.pi_pos])))
  set g := min (π / 4) d
  have hg : g ∈ Ioo 0 (π / 2) :=
    ⟨lt_min (by positivity) hd, (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])⟩
  refine ⟨Real.tan g, Real.tan_pos_of_pos_of_lt_pi_div_two hg.1 hg.2, fun z hz h1 h2 => ?_⟩
  set w := conj (polar 1 θ) * z with hw
  have hre : 0 < w.re := by
    by_contra hle
    nlinarith [Real.tan_pos_of_pos_of_lt_pi_div_two hg.1 hg.2, not_lt.1 hle]
  have hu : polar 1 θ * conj (polar 1 θ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_polar zero_le_one]; simp
  have hzw : z = polar ‖w‖ (θ + w.arg) := by
    calc z = polar 1 θ * polar ‖w‖ w.arg := by rw [polar_norm_arg, hw, ← mul_assoc, hu, one_mul]
      _ = _ := by
        simp only [polar, Complex.ofReal_one, one_mul, Complex.ofReal_add, add_mul,
          Complex.exp_add]
        ring
  have hn : ‖w‖ = ‖z‖ := by rw [hw, norm_mul, Complex.norm_conj, norm_polar zero_le_one, one_mul]
  have ha := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
  have habs : 0 < sgn v * w.arg ∧ sgn v * w.arg < g := by
    have htan : Real.tan (sgn v * w.arg) = sgn v * w.im / w.re := by
      cases v <;> simp [Real.tan_neg, Complex.tan_arg, neg_div]
    have hI : sgn v * w.arg ∈ Ioo (-(π / 2)) (π / 2) := by
      cases v <;> constructor <;> simp <;> linarith [ha.1, ha.2]
    refine ⟨(Real.strictMonoOn_tan.lt_iff_lt ⟨by linarith [Real.pi_pos], by
      linarith [Real.pi_pos]⟩ hI).1 (by rw [Real.tan_zero, htan]; positivity), ?_⟩
    exact (Real.strictMonoOn_tan.lt_iff_lt hI ⟨by linarith [hg.1, Real.pi_pos], hg.2⟩).1
      (by rw [htan, div_lt_iff₀ hre]; exact h2)
  have hgd : g ≤ d := min_le_right _ _
  refine (mem_punctureCorner_iff H _).2 ⟨‖w‖, ⟨norm_pos_iff.2 fun h => by simp [h] at hre,
    hn ▸ hz⟩, θ + w.arg, ?_, by rw [← hzw]⟩
  have hd1 : d ≤ angleMap H (((i : ℝ) + 1) * (π / 2)) - θ := min_le_left _ _
  have hd2 : d ≤ θ - angleMap H (((i : ℝ) - 1) * (π / 2)) := min_le_right _ _
  cases v
  · simp only [sgn_false, neg_one_mul] at habs
    simp only [Bool.false_eq_true, if_false]
    push_cast
    rw [show (i : ℝ) - 1 + 1 = i by ring]
    exact ⟨by linarith [habs.2], by linarith [habs.1]⟩
  · simp only [sgn_true, one_mul] at habs
    simp only [↓reduceIte]
    exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-- The holomorphic chart at the puncture is positive. -/
theorem isPositive_endChart : IsPositive H.endChart := fun q hq =>
  ⟨_, (ChartChange.hasStrictDerivAt (IsManifold.chart_mem_maximalAtlas q)
      (endChart_mem_maximalAtlas H) (mem_chart_source ℂ q)
      hq).hasDerivAt.hasFDerivAt.restrictScalars ℝ,
    area_mul_pos (ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas q)
      (endChart_mem_maximalAtlas H) (mem_chart_source ℂ q) hq)⟩

/-- The chart is joined to a standard disc. -/
theorem joinedDiscs_punctureChart :
    LSP.JoinedDiscs (punctureChart H).symm (LSP.smallDisc H.puncture) := by
  set F : ℝ → ℝ → ℝ := fun t x => (1 - t) * angleMap H x + t * x
  have hF : ∀ t, IsTurnEquivariant (F t) := fun t x => by
    simp only [F, angleMap_equivariant H x]; ring
  have hFm : ∀ t ∈ Icc (0 : ℝ) 1, StrictMono (F t) := fun t ht x y hxy => by
    have := angleMap_strictMono H hxy
    simp only [F]
    rcases ht.1.eq_or_lt with rfl | h
    · linarith
    · nlinarith [ht.2]
  have h1 : LSP.JoinedDiscs (punctureChart H).symm H.endChart.symm := by
    refine LSP.JoinedDiscs.of_chart (χ := H.endChart) (G := fun t z => coneMap (F t) z)
      (continuous_coneMap (by simp only [F]; fun_prop) hF).continuousOn
      (fun t ht => (coneMap_injective (hFm t ht) (hF t)).injOn) (fun t _ z hz => ?_)
      (fun z _ => ?_) fun z _ => ?_
    · rw [H.endChart_spec.2.2.1, mem_ball_zero_iff, norm_coneMap]
      exact mem_ball_zero_iff.1 hz
    · simp [F, punctureChart_symm, endMap, coneHomeomorph, coneMap]
    · simp [F, coneMap, polar_norm_arg]
  have h2 := LSP.joinedDiscs_round_smallDisc (isPositive_endChart H) one_pos (a := 0)
    (by rw [H.endChart_spec.2.2.1])
  have he : LSP.round H.endChart 0 1 = H.endChart.symm := funext fun z => by simp [LSP.round]
  have h0 : H.endChart.symm 0 = H.puncture := by
    rw [← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]
  rw [he, h0] at h2
  exact h1.trans h2

end FloerTheory.BorderedUniqueness.NiceCode
