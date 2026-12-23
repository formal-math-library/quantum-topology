/-
The marked circles of a thin triple.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelMarks
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ThinPolygons
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TripleSetup
import Canon.Lemmas.FurtherProofs.NeckTriangles.ThinRegions

/-!
# The marked circles of a thin triple

The lower circle, a thin circle and the upper one with one marked point in each thin region are
marked circles.  The triangles at the crossing over `-π / 2` have index zero, those at the other
crossing index `-1`; the discs from the first to the second have index one.

## Main definitions

* `FurtherProofs.NeckTriangles.IsThinMarking`: marked points in the thin regions.
* `FurtherProofs.NeckTriangles.thinCircles`: the marked circles.

## Main results

* `FurtherProofs.NeckTriangles.eventually_isThinMarking`: marked points over given angles.
* `FurtherProofs.NeckTriangles.isTriangle_thinCircles_iff`: their triangles are the thin ones.
-/

open Set Metric Topology HeegaardFloer

open scoped Real

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.OneHandle AngleTorus

variable {h R : ℝ} {q : Fin 3 → ℂ}

/-- Points over the three thin regions of the thin triple of height `h`, in which they lie with
discs of radius `2 * R`. -/
structure IsThinMarking (h : ℝ) (q : Fin 3 → ℂ) (R : ℝ) : Prop where
  /-- The discs have positive radius. -/
  pos : 0 < R
  /-- The first one lies over the fourth quarter of the lower circle. -/
  re_zero : ∀ z, ‖z - q 0‖ ≤ 2 * R → z.re ∈ Ioo (-(π / 2)) 0
  /-- The second one lies over the first quarter. -/
  re_one : ∀ z, ‖z - q 1‖ ≤ 2 * R → z.re ∈ Ioo 0 (π / 2)
  /-- The third one lies over the other half. -/
  re_two : ∀ z, ‖z - q 2‖ ≤ 2 * R → z.re ∈ Ioo (π / 2) (3 * π / 2)
  /-- They lie between the lower circle and the thin one. -/
  im_eq : ∀ i z, ‖z - q i‖ ≤ 2 * R → ∃ s ∈ Ioo (0 : ℝ) 1, z.im = s * (h * thinHeight z.re)

/-- A property near a point holds on all small closed discs about it. -/
theorem eventually_forall_norm_sub_le {P : ℂ → Prop} {a : ℂ} (hP : ∀ᶠ z in 𝓝 a, P z) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ z, ‖z - a‖ ≤ 2 * R → P z := by
  have h2 : Filter.Tendsto (fun R : ℝ => 2 * R) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const_mul 2).tendsto' 0 0 (mul_zero 2)).mono_left nhdsWithin_le_nhds
  exact (h2.eventually (eventually_closedBall_subset hP)).mono fun R hR z hz =>
    hR (mem_closedBall_iff_norm.2 hz)

/-- **Marked points exist** over given angles, one in each quarter, at a given part of the
height. -/
theorem eventually_isThinMarking (h0 : 0 < h) {x : Fin 3 → ℝ} (hx0 : x 0 ∈ Ioo (-(π / 2)) 0)
    (hx1 : x 1 ∈ Ioo 0 (π / 2)) (hx2 : x 2 ∈ Ioo (π / 2) (3 * π / 2)) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), IsThinMarking h (fun i => ⟨x i, s * (h * thinHeight (x i))⟩) R := by
  have hcos : ∀ i, Real.cos (x i) ≠ 0 := fun i => by
    fin_cases i
    · exact (Real.cos_pos_of_mem_Ioo ⟨hx0.1, hx0.2.trans_le
        (div_nonneg Real.pi_pos.le zero_le_two)⟩).ne'
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx1.1, Real.pi_pos], hx1.2⟩).ne'
    · exact (Real.cos_neg_of_pi_div_two_lt_of_lt hx2.1 (by linarith [hx2.2])).ne
  have hne : ∀ i, h * thinHeight (x i) ≠ 0 := fun i =>
    mul_ne_zero h0.ne' fun h' => hcos i (thinHeight_eq_zero_iff.1 h')
  set q : Fin 3 → ℂ := fun i => ⟨x i, s * (h * thinHeight (x i))⟩
  have key : ∀ i, ∀ᶠ z in 𝓝 (q i), ∃ s ∈ Ioo (0 : ℝ) 1, z.im = s * (h * thinHeight z.re) := by
    intro i
    have hc : ContinuousAt (fun z : ℂ => h * thinHeight z.re) (q i) := (continuous_const.mul
      (contDiff_thinHeight.continuous.comp Complex.continuous_re)).continuousAt
    have hd : ContinuousAt (fun z : ℂ => z.im / (h * thinHeight z.re)) (q i) :=
      Complex.continuous_im.continuousAt.div hc (hne i)
    have hv : (q i).im / (h * thinHeight (q i).re) = s := mul_div_cancel_right₀ _ (hne i)
    filter_upwards [hd.eventually (isOpen_Ioo.mem_nhds (hv ▸ hs :
      (q i).im / (h * thinHeight (q i).re) ∈ Ioo (0 : ℝ) 1)), hc.eventually_ne (hne i)] with z h1 h2
    exact ⟨_, h1, (div_mul_cancel₀ _ h2).symm⟩
  have hre : ∀ i {a b : ℝ}, x i ∈ Ioo a b → ∀ᶠ z in 𝓝 (q i), z.re ∈ Ioo a b := fun i a b hi =>
    Complex.continuous_re.continuousAt.eventually (isOpen_Ioo.mem_nhds hi)
  filter_upwards [eventually_forall_norm_sub_le (hre 0 hx0),
    eventually_forall_norm_sub_le (hre 1 hx1), eventually_forall_norm_sub_le (hre 2 hx2),
    Filter.eventually_all.2 fun i => eventually_forall_norm_sub_le (key i),
    self_mem_nhdsWithin] with R h1 h2 h3 h4 h5
  exact ⟨h5, h1, h2, h3, h4⟩

namespace IsThinMarking

/-- The points over the regions. -/
theorem facts (hq : IsThinMarking h q R) {i : Fin 3} {z : ℂ} (hz : ‖z - q i‖ ≤ 2 * R) :
    Real.cos z.re ≠ 0 ∧ ∀ n : ℤ, z.re ≠ 2 * π * n := by
  have hpi := Real.pi_pos
  obtain ⟨hcos, h0, hlt, hgt⟩ : Real.cos z.re ≠ 0 ∧ z.re ≠ 0 ∧ -(2 * π) < z.re ∧
      z.re < 2 * π := by
    fin_cases i
    · have h := hq.re_zero z hz
      exact ⟨(Real.cos_pos_of_mem_Ioo ⟨h.1, h.2.trans_le (div_nonneg hpi.le zero_le_two)⟩).ne',
          h.2.ne,
        by linarith [h.1], h.2.trans_le (mul_nonneg zero_le_two hpi.le)⟩
    · have h := hq.re_one z hz
      exact ⟨(Real.cos_pos_of_mem_Ioo
          ⟨neg_lt_iff_pos_add.2 (add_pos h.1 (div_pos hpi zero_lt_two)), h.2⟩).ne', h.1.ne',
        neg_lt_iff_pos_add.2 (add_pos h.1 (mul_pos zero_lt_two hpi)), by linarith [h.2]⟩
    · have h := hq.re_two z hz
      exact ⟨(Real.cos_neg_of_pi_div_two_lt_of_lt h.1 (by linarith [h.2])).ne,
        ((div_nonneg hpi.le zero_le_two).trans_lt h.1).ne', by linarith [h.1], by linarith [h.2]⟩
  refine ⟨hcos, fun n hn => h0 ?_⟩
  have hn1 : (-1 : ℝ) < n := by nlinarith
  have hn2 : (n : ℝ) < 1 := by nlinarith
  have hn0 : n = 0 := by
    have h1 : -1 < n := by exact_mod_cast hn1
    have h2 : n < 1 := by exact_mod_cast hn2
    omega
  rw [hn, hn0]
  simp

end IsThinMarking

open Classical in
/-- **The marked circles of a thin triple.** -/
def thinCircles (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R) : MarkedCircles where
  circle := thinTriple h
  isTorusSystem := isTorusSystem_thinTriple h0.ne' (abs_le.2 ⟨by linarith, by linarith⟩)
  size := 3
  mark := q
  radius := R
  radius_pos := hq.pos
  markDiscs_subset := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    obtain ⟨s, hs, hzs⟩ := hq.im_eq i z (mem_closedBall_iff_norm.1 hi)
    exact proj_mem_crossNbhd_of_im_eq h0 hs hzs (h1.trans (by norm_num))
  markDiscs_disjoint i := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    have hj' := mem_closedBall_iff_norm.1 hj
    obtain ⟨s, hs, hzs⟩ := hq.im_eq j z hj'
    exact proj_notMem_thinTriple h0 (h1.trans (by norm_num)) hs hzs (hq.facts hj').1
      (hq.facts hj').2 i
  exists_mem_component e he := by
    have hself : ∀ i, ‖q i - q i‖ ≤ 2 * R := fun i => by
      rw [sub_self, norm_zero]
      linarith [hq.pos]
    exact exists_mem_thin_component h0 h1 (hq.re_zero _ (hself 0)) (hq.re_one _ (hself 1))
      (hq.re_two _ (hself 2)) (fun i => hq.im_eq i _ (hself i)) he
  triangleIndex x _ _ := if x = proj (π / 2 : ℝ) then -1 else 0
  discIndex i j x y := if i = 0 ∧ j = 1 then
    (if y = proj (π / 2 : ℝ) then 1 else 0) - (if x = proj (π / 2 : ℝ) then 1 else 0) else 0

/-- **The crossings of the circles of a thin triple.** -/
theorem thinTriple_crossings (h0 : h ≠ 0) (hh : |h| ≤ 1) {p : AngleTorus} :
    (p ∈ range (thinTriple h 0) → p ∈ range (thinTriple h 1) →
      p = proj (-(π / 2 : ℝ)) ∨ p = proj (π / 2 : ℝ)) ∧
    (p ∈ range (thinTriple h 1) → p ∈ range (thinTriple h 2) → p = proj (h * Complex.I)) ∧
    (p ∈ range (thinTriple h 0) → p ∈ range (thinTriple h 2) → p = proj 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, rfl⟩ ⟨t, ht⟩
    obtain ⟨rfl, hc⟩ := cos_arg_eq_zero_of_mem h0 hh ht.symm
    have h2 : |(s : ℂ).arg| = π / 2 := by
      refine Real.injOn_cos ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
      rw [Real.cos_abs, hc, Real.cos_pi_div_two]
    have h3 : thinTriple h 0 s = proj ((s : ℂ).arg : ℝ) := by
      refine Prod.ext ?_ ?_
      · show s = Circle.exp (((s : ℂ).arg : ℝ) : ℂ).re
        rw [Complex.ofReal_re, Circle.exp_arg]
      · show (1 : Circle) = Circle.exp (((s : ℂ).arg : ℝ) : ℂ).im
        rw [Complex.ofReal_im, Circle.exp_zero]
    rw [h3]
    rcases eq_or_eq_neg_of_abs_eq h2 with h4 | h4
    · exact Or.inr (by rw [h4])
    · exact Or.inl (by rw [h4]; push_cast; rfl)
  · rintro ⟨s, rfl⟩ ⟨t, ht⟩
    have hs : (1 : Circle) = s := congrArg Prod.fst ht
    have h2 := thinLower_exp h 0
    rw [Circle.exp_zero, hs, thinHeight_zero] at h2
    refine h2.trans ?_
    simp
  · rintro ⟨s, rfl⟩ ⟨t, ht⟩
    have hs : (1 : Circle) = s := congrArg Prod.fst ht
    rw [← hs]
    exact Prod.ext (by show (1 : Circle) = Circle.exp (0 : ℂ).re; simp)
      (by show (1 : Circle) = Circle.exp (0 : ℂ).im; simp)

/-- **The triangles of the marked circles of a thin triple.** -/
theorem isTriangle_thinCircles_iff (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R)
    {e : C(closedBall (0 : ℂ) 1, AngleTorus)} :
    (thinCircles h0 h1 hq).IsTriangle e ↔ IsThinTriangle h e := by
  have hh : |h| ≤ 1 := abs_le.2 ⟨le_trans (by norm_num) h0.le, h1.trans (by norm_num)⟩
  refine ⟨fun ⟨⟨x, y, v, _, he⟩, hol⟩ => ?_, fun he => ⟨⟨_, _, _, ?_, he.1⟩, he.2⟩⟩
  · obtain ⟨w0, w1, w2, t0, t1, t2⟩ := id he
    obtain rfl : y = proj (h * Complex.I) := by
      rw [← w1 ⟨-1, by simp⟩ rfl]
      exact (thinTriple_crossings h0.ne' hh).2.1 (t1 _ (by simp) (by simp) (by simp))
        (t2 _ (by simp) (by simp) (by simp))
    obtain rfl : v = proj 0 := by
      rw [← w2 ⟨Complex.I, by simp⟩ rfl]
      exact (thinTriple_crossings h0.ne' hh).2.2 (t0 _ (by simp) (by simp))
        (t2 _ (by simp) (by simp) (by simp))
    have hx : x = proj (-(π / 2 : ℝ)) ∨ x = proj (π / 2 : ℝ) := by
      rw [← w0 ⟨-Complex.I, by simp⟩ rfl]
      exact (thinTriple_crossings h0.ne' hh).1 (t0 _ (by simp) (by simp))
        (t1 _ (by simp) (by simp) (by simp))
    rcases hx with rfl | rfl
    · exact ⟨he, hol⟩
    · exact absurd hol (not_holomorphic_of_pi_div_two h0 he)
  · unfold thinCircles
    dsimp only
    split_ifs <;> norm_num

end FurtherProofs.NeckTriangles

end
