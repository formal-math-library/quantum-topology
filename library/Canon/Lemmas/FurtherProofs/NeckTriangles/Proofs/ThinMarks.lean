/-
Marked points of a thin triple near the lower circle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEnds
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ThinCircles

/-!
# Marked points near the lower circle

On a thin triple let the marked points be close to the lower circle.  The triangle and the discs of
the triple then pass them close to the edge on this circle, where the strip coordinate is near one.
The point over the fourth quarter can be chosen so that the triangle passes it at a time near its
first corner.

## Main results

* `FurtherProofs.NeckTriangles.exists_thinMarks`: the marked points.
-/

open Set Metric Topology Filter HeegaardFloer FloerAnalysis FloerAnalysis.OneHandle AngleTorus
  HeegaardFloer.ModelDisk

open scoped Real

noncomputable section

namespace FurtherProofs.NeckTriangles

/-- On the open right half of the circle the strip coordinate is one. -/
theorem stripCoordinate_eq_one {z : ℂ} (hz : ‖z‖ = 1) (hre : 0 < z.re) :
    stripCoordinate z = 1 := by
  have h₁ : z ≠ -Complex.I := fun h => by simp [h] at hre
  have h₂ : z ≠ Complex.I := fun h => by simp [h] at hre
  have hd : (1 : ℂ) - Complex.I * z ≠ 0 := fun h =>
    h₁ (by linear_combination Complex.I * h + z * Complex.I_mul_I)
  have hn : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  have harg : ((1 + Complex.I * z) / (1 - Complex.I * z)).arg = π / 2 := by
    rw [Complex.normSq_apply] at hn
    rw [Complex.arg_eq_pi_div_two_iff, Complex.div_re, Complex.div_im, ← add_div, ← sub_div]
    refine ⟨div_eq_zero_iff.2 (Or.inl ?_), div_pos ?_ (Complex.normSq_pos.2 hd)⟩
    · simp
      linarith
    · simp
      nlinarith
  rw [stripCoordinate_eq_of_norm_le hz.le h₁ h₂, harg]
  field_simp
  norm_num

variable {h : ℝ}

/-- A point of the torus over the lower circle is the projection of its angle. -/
theorem eq_proj_of_mem_lower {q : AngleTorus} (hq : q ∈ range (thinTriple h 0)) {w : ℂ}
    (hw : q = proj w) : q = proj w.re := by
  obtain ⟨t, rfl⟩ := hq
  refine Prod.ext ((congrArg Prod.fst hw).trans ?_) ?_
  · show Circle.exp w.re = Circle.exp (w.re : ℂ).re
    rw [Complex.ofReal_re]
  · show (1 : Circle) = Circle.exp (w.re : ℂ).im
    rw [Complex.ofReal_im, Circle.exp_zero]

/-- Points of the axis over one point of the torus have one cosine. -/
theorem cos_eq_of_proj_eq {x y : ℝ} (hxy : proj x = proj y) : Real.cos x = Real.cos y := by
  have h2 := congrArg (fun q : AngleTorus => ((q.1 : Circle) : ℂ).re) hxy
  have h3 : ∀ x : ℝ, ((proj x).1 : ℂ).re = Real.cos x := fun x => by
    show (Circle.exp (x : ℂ).re : ℂ).re = _
    rw [Complex.ofReal_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  rwa [h3, h3] at h2

/-- **A disc of a thin triple meets the lower circle along its right edge**, except at the
corners. -/
theorem re_pos_of_eq_proj {e : C(closedBall (0 : ℂ) 1, AngleTorus)} {b : ℝ}
    (hb : b = π / 2 ∨ b = -(3 * π / 2))
    (he : IsWhitneyDisk (range (thinTriple h 0)) (range (thinTriple h 1)) (proj (-(π / 2 : ℝ)))
      (proj (π / 2 : ℝ)) e) (hinj : Function.Injective e)
    (hr : range e = proj '' graphRegion (fun x => h * thinHeight x) (-(π / 2)) b) {x : ℝ}
    (hx : Real.cos x ≠ 0) {z : closedBall (0 : ℂ) 1} (hz : e z = proj x) :
    ‖(z : ℂ)‖ = 1 ∧ 0 < (z : ℂ).re := by
  have hπ := Real.pi_pos
  set c : ℝ := (b - π / 2) / 2 with hc
  have hcb : c = 0 ∨ c = -π := by
    rcases hb with rfl | rfl
    · exact Or.inl (by rw [hc]; ring)
    · exact Or.inr (by rw [hc]; ring)
  -- the angle along the right edge
  let g : ℝ → Circle := fun t => (e (circlePt t)).1 * Circle.exp (-c)
  have hgc : Continuous g :=
    ((_root_.continuous_fst (X := Circle) (Y := Circle)).comp
      (e.continuous.comp continuous_circlePt)).mul continuous_const
  have hreg : ∀ z, ∃ w ∈ graphRegion (fun x => h * thinHeight x) (-(π / 2)) b,
      e z = proj w ∧ |w.re - c| ≤ π / 2 := fun z => by
    obtain ⟨w, hw, hwz⟩ := hr.subset (mem_range_self z)
    refine ⟨w, hw, hwz.symm, ?_⟩
    have h2 := hw.1
    rw [mem_uIcc] at h2
    rw [abs_le]
    rcases hb with rfl | rfl <;> rcases h2 with h2 | h2 <;> constructor <;>
      linarith [h2.1, h2.2]
  have harg : ∀ {t w : _}, e (circlePt t) = proj w → |w.re - c| ≤ π / 2 →
      (g t : ℂ).arg = w.re - c := fun {t w} hw hwc => by
    have h2 : g t = Circle.exp (w.re - c) := by
      show (e (circlePt t)).1 * Circle.exp (-c) = _
      rw [hw, sub_eq_add_neg, Circle.exp_add]
      rfl
    obtain ⟨h3, h4⟩ := abs_le.1 hwc
    rw [h2, Circle.arg_exp (by linarith) (by linarith)]
  have hfc : ContinuousOn (fun t => (g t : ℂ).arg) (uIcc (-(π / 2)) (π / 2)) := fun t _ => by
    obtain ⟨w, -, hw, hwc⟩ := hreg (circlePt t)
    refine (ContinuousAt.comp (f := fun t => (g t : ℂ)) (g := Complex.arg)
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2 ⟨?_, Circle.coe_ne_zero _⟩))
        (continuous_subtype_val.comp hgc).continuousAt).continuousWithinAt
    rw [harg hw hwc]
    linarith [(abs_le.1 hwc).2]
  obtain ⟨w, hw, hzw, -⟩ := hreg z
  have hex : Circle.exp x = Circle.exp w.re := by
    have h2 := congrArg Prod.fst (hz.symm.trans hzw)
    exact (congrArg Circle.exp (Complex.ofReal_re x)).symm.trans h2
  have hm : e (circlePt (-(π / 2))) = proj (-(π / 2) : ℝ) := by
    rw [he.1 _ coe_circlePt_neg_pi_div_two]
    push_cast
    rfl
  have hp : e (circlePt (π / 2)) = proj (b : ℝ) := by
    rw [he.2.1 _ coe_circlePt_pi_div_two]
    rcases hb with rfl | rfl
    · rfl
    · refine Prod.ext ?_ (congrArg Circle.exp (by rw [Complex.ofReal_im, Complex.ofReal_im]))
      show Circle.exp ((π / 2 : ℝ) : ℂ).re = Circle.exp ((-(3 * π / 2) : ℝ) : ℂ).re
      rw [Complex.ofReal_re, Complex.ofReal_re, ← Circle.exp_add_two_pi (-(3 * π / 2))]
      congr 1
      ring
  obtain ⟨t, ht, hft⟩ : w.re - c ∈ (fun t => (g t : ℂ).arg) '' uIcc (-(π / 2)) (π / 2) := by
    refine intermediate_value_uIcc hfc ?_
    rw [harg hm, harg hp, Complex.ofReal_re, Complex.ofReal_re]
    · have h2 := hw.1
      rw [mem_uIcc] at h2 ⊢
      exact h2.imp (fun h2 => ⟨by linarith [h2.1], by linarith [h2.2]⟩)
        fun h2 => ⟨by linarith [h2.1], by linarith [h2.2]⟩
    · rw [Complex.ofReal_re, abs_le]
      rcases hb with rfl | rfl <;> constructor <;> linarith
    · rw [Complex.ofReal_re, abs_le]
      rcases hb with rfl | rfl <;> constructor <;> linarith
  rw [uIcc_of_le (by linarith)] at ht
  have hcos := Real.cos_nonneg_of_mem_Icc ht
  -- the point of the edge with this angle
  have hzt : z = circlePt t := hinj <| by
    obtain ⟨w', -, hw', hwc'⟩ := hreg (circlePt t)
    have h2 : w'.re = w.re := by linarith [(harg hw' hwc').symm.trans hft]
    rw [eq_proj_of_mem_lower (h := h) (he.2.2.1 _ (norm_circlePt t) (by rwa [re_circlePt])) hw',
      h2, hz]
    refine Prod.ext ?_ (congrArg Circle.exp (by rw [Complex.ofReal_im, Complex.ofReal_im]))
    show Circle.exp (x : ℂ).re = Circle.exp (w.re : ℂ).re
    rwa [Complex.ofReal_re, Complex.ofReal_re]
  subst hzt
  refine ⟨norm_circlePt t, ?_⟩
  rw [re_circlePt]
  refine lt_of_le_of_ne hcos fun h0 => hx ?_
  rcases ht.1.eq_or_lt with rfl | h1
  · rw [cos_eq_of_proj_eq (hz.symm.trans hm), Real.cos_neg, Real.cos_pi_div_two]
  rcases ht.2.eq_or_lt with rfl | h2
  · rw [cos_eq_of_proj_eq (hz.symm.trans hp)]
    rcases hb with rfl | rfl
    · exact Real.cos_pi_div_two
    · rw [Real.cos_neg, show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two,
        neg_zero]
  · exact absurd h0.symm (Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩).ne'

/-- The strip coordinate is continuous on the closed disc away from `±i`. -/
theorem continuousAt_stripCoordinate {z : closedBall (0 : ℂ) 1} (h₁ : (z : ℂ) ≠ -Complex.I)
    (h₂ : (z : ℂ) ≠ Complex.I) :
    ContinuousAt (fun z : closedBall (0 : ℂ) 1 => stripCoordinate z) z := by
  have hz : (z : ℂ) ∈ {z : ℂ | ‖z‖ ≤ 1 ∧ z ≠ -Complex.I ∧ z ≠ Complex.I} :=
    ⟨mem_closedBall_zero_iff.1 z.2, h₁, h₂⟩
  refine (contDiffOn_stripCoordinate.continuousOn z hz).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.continuousAt, ?_⟩)
  filter_upwards [continuous_subtype_val.continuousAt.eventually_ne h₁,
    continuous_subtype_val.continuousAt.eventually_ne h₂] with w h3 h4
  exact ⟨mem_closedBall_zero_iff.1 w.2, h3, h4⟩

/-- Near a point of the open right half of the circle the strip coordinate is near one. -/
theorem eventually_lt_stripCoordinate {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1)
    (hre : 0 < (z : ℂ).re) : ∀ᶠ w : closedBall (0 : ℂ) 1 in 𝓝 z, 3 / 4 < stripCoordinate w := by
  refine (continuousAt_stripCoordinate (fun h => ?_) fun h => ?_).eventually_const_lt ?_
  · simp [h] at hre
  · simp [h] at hre
  · dsimp only
    rw [stripCoordinate_eq_one hz hre]
    norm_num

/-- **Marked points near the lower circle.**  The triangle passes the first of them near one time
`z₀` and the others not at all, and its discs pass them where the strip coordinate is near one. -/
theorem exists_thinMarks (h0 : 0 < h) (h1 : h ≤ 1 / 8) (τ : ℝ) :
    ∃ (q : Fin 3 → ℂ) (z₀ : closedBall (0 : ℂ) 1), ∀ U ∈ 𝓝 z₀, ∀ᶠ R in 𝓝[>] (0 : ℝ),
      IsThinMarking h q R ∧
      (∀ e, IsThinTriangle h e → ∀ z, e z ∈ markDiscs q (2 * R) → z ∈ U ∧
        (z : ℂ) ∈ puncturedTriangle ∧ (z : ℂ) ∈ incomingEnd τ ∧ 3 / 4 < stripCoordinate z) ∧
      ∀ e, IsThinDisc h e → ∀ z, e z ∈ markDiscs q (2 * R) → 3 / 4 < stripCoordinate z := by
  have hπ := Real.pi_pos
  have h1' : h ≤ 1 := h1.trans (by norm_num)
  obtain ⟨e₀, ⟨hW, -⟩, hinj, hr, hu⟩ := exists_thinTriangle h0 h1'
  obtain ⟨d, hd, hdu⟩ := exists_thinDiscs h0 h1'
  -- a time on the right edge near the first corner
  have ho : IsOpen (incomingEnd τ) := isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨t, ht, htτ⟩ : ∃ t ∈ Ioo (-(π / 2)) (π / 2), (circlePt t : ℂ) ∈ incomingEnd τ := by
    have hev : ∀ᶠ t in 𝓝[>] (-(π / 2)), (circlePt t : ℂ) ∈ incomingEnd τ := by
      refine ((continuous_subtype_val.comp continuous_circlePt).continuousAt.eventually
        (ho.mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
      show (circlePt (-(π / 2)) : ℂ) ∈ incomingEnd τ
      rw [coe_circlePt_neg_pi_div_two]
      simp [incomingEnd]
    obtain ⟨t, h2, h3⟩ := (hev.and (Ioo_mem_nhdsGT (show -(π / 2) < π / 2 by linarith))).exists
    exact ⟨t, h3, h2⟩
  have hre : 0 < (circlePt t : ℂ).re := by
    rw [re_circlePt]
    exact Real.cos_pos_of_mem_Ioo ht
  have hne : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ).re = 0 → e₀ (circlePt t) ≠ e₀ z := fun z hz h' =>
    hre.ne' (hinj h' ▸ hz)
  -- its angle
  obtain ⟨w, hw, hwt⟩ := hr.subset (mem_range_self (circlePt t))
  have hxt : e₀ (circlePt t) = proj w.re :=
    eq_proj_of_mem_lower (hW.2.2.2.1 _ (norm_circlePt t) hre.le) hwt.symm
  have hx0 : w.re ∈ Ioo (-(π / 2)) 0 := by
    have h2 := hw.1
    rw [uIcc_of_le (by linarith)] at h2
    refine ⟨lt_of_le_of_ne h2.1 fun h3 => hne (circlePt (-(π / 2))) (by simp [re_circlePt]) ?_,
      lt_of_le_of_ne h2.2 fun h3 => hne (circlePt (π / 2)) (by simp [re_circlePt]) ?_⟩
    · rw [hxt, ← h3, hW.1 _ coe_circlePt_neg_pi_div_two]
      push_cast
      rfl
    · rw [hxt, h3, hW.2.2.1 _ coe_circlePt_pi_div_two, Complex.ofReal_zero]
  set x : Fin 3 → ℝ := ![w.re, π / 4, π] with hx
  have hx1 : x 1 ∈ Ioo 0 (π / 2) := ⟨by show 0 < π / 4; linarith, by show π / 4 < _; linarith⟩
  have hx2 : x 2 ∈ Ioo (π / 2) (3 * π / 2) :=
    ⟨by show _ < π; linarith, by show π < _; linarith⟩
  have hcos : ∀ j, Real.cos (x j) ≠ 0 := fun j => by
    fin_cases j
    · exact (Real.cos_pos_of_mem_Ioo ⟨hx0.1, by linarith [hx0.2]⟩).ne'
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx1.1], hx1.2⟩).ne'
    · exact (Real.cos_neg_of_pi_div_two_lt_of_lt hx2.1 (by linarith [hx2.2])).ne
  -- the triangle is over the fourth quarter
  have hoff : ∀ j ≠ 0, ∀ (y : ℝ) (z : closedBall (0 : ℂ) 1), e₀ z ≠ proj ⟨x j, y⟩ :=
      fun j hj y z hz => by
    obtain ⟨w', hw', hwz⟩ := hr.subset (mem_range_self z)
    have h2 := hw'.1
    rw [uIcc_of_le (by linarith)] at h2
    have hxj : 0 < x j ∧ x j < 3 * π / 2 := by
      fin_cases j
      · exact absurd rfl hj
      · exact ⟨hx1.1, hx1.2.trans (by linarith)⟩
      · exact ⟨(half_pos hπ).trans hx2.1, hx2.2⟩
    have h3 : Circle.exp w'.re = Circle.exp (x j) := congrArg Prod.fst (hwz.trans hz)
    have h4 : w'.re - x j = 0 := eq_zero_of_exp_eq_one (by rw [Circle.exp_sub, h3, div_self'])
      (abs_lt.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩)
    linarith [h2.2]
  have hD : ∀ j, ∀ᶠ a in 𝓝 (proj (x j)), ∀ i z, d i z = a → 3 / 4 < stripCoordinate z :=
    fun j => eventually_all.2 fun i => (d i).continuous.isClosedMap.eventually_nhds_fiber _
      fun z hz => by
        obtain ⟨h2, h3⟩ := re_pos_of_eq_proj (by fin_cases i <;> simp) (hd i).1 (hd i).2.2.1
          (hd i).2.2.2 (hcos j) hz
        exact eventually_lt_stripCoordinate h2 h3
  have hT : ∀ j, ∀ᶠ a in 𝓝 (proj (x j)), ∀ z, e₀ z = a → (z : ℂ) ∈ puncturedTriangle ∧
      (z : ℂ) ∈ incomingEnd τ ∧ 3 / 4 < stripCoordinate z :=
    fun j => e₀.continuous.isClosedMap.eventually_nhds_fiber _ fun z hz => by
      by_cases hj : j = 0
      · subst hj
        obtain rfl : z = circlePt t := hinj (hz.trans hxt.symm)
        filter_upwards [continuous_subtype_val.continuousAt.eventually (ho.mem_nhds htτ),
          eventually_lt_stripCoordinate (norm_circlePt t) hre,
          (Complex.continuous_re.comp continuous_subtype_val).continuousAt.eventually_const_lt hre]
          with z h2 h3 h4
        refine ⟨⟨z.2, fun h5 => ?_⟩, h2, h3⟩
        simp only [mem_insert_iff, mem_singleton_iff] at h5
        rcases h5 with h5 | h5 | h5 <;> simp [h5] at h4
        linarith
      · exact absurd hz (hoff j hj 0 z)
  -- the height of the marked points
  obtain ⟨s, hs, hsQ⟩ : ∃ s ∈ Ioo (0 : ℝ) 1, ∀ j,
      ∀ᶠ a in 𝓝 (proj ⟨x j, s * (h * thinHeight (x j))⟩),
        (∀ i z, d i z = a → 3 / 4 < stripCoordinate z) ∧ ∀ z, e₀ z = a →
          (z : ℂ) ∈ puncturedTriangle ∧ (z : ℂ) ∈ incomingEnd τ ∧ 3 / 4 < stripCoordinate z := by
    have h2 : ∀ j, Tendsto (fun s : ℝ => proj ⟨x j, s * (h * thinHeight (x j))⟩) (𝓝 0)
        (𝓝 (proj (x j))) := fun j =>
      (continuous_proj.comp (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_const.prodMk (continuous_id.mul continuous_const)))).tendsto' 0 _ <|
          congrArg proj (Complex.ext rfl (zero_mul _))
    have h3 : ∀ᶠ s : ℝ in 𝓝 0, ∀ j, ∀ᶠ a in 𝓝 (proj ⟨x j, s * (h * thinHeight (x j))⟩),
        (∀ i z, d i z = a → 3 / 4 < stripCoordinate z) ∧ ∀ z, e₀ z = a →
          (z : ℂ) ∈ puncturedTriangle ∧ (z : ℂ) ∈ incomingEnd τ ∧ 3 / 4 < stripCoordinate z :=
      eventually_all.2 fun j =>
        (h2 j).eventually (eventually_eventually_nhds.2 ((hD j).and (hT j)))
    obtain ⟨s, h4, h5⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT one_pos)).exists
    exact ⟨s, h5, h4⟩
  set q : Fin 3 → ℂ := fun j => ⟨x j, s * (h * thinHeight (x j))⟩
  -- the time at which the triangle passes the first one
  obtain ⟨z₀, hz₀⟩ : proj (q 0) ∈ range e₀ := by
    have h2 : 0 < h * thinHeight (x 0) :=
      mul_pos h0 ((thinHeight_facts _).1
        (Real.cos_pos_of_mem_Ioo ⟨hx0.1, hx0.2.trans (half_pos hπ)⟩))
    rw [hr]
    refine mem_image_of_mem _ ⟨?_, ?_⟩
    · rw [uIcc_of_le (by linarith)]
      exact Ioo_subset_Icc_self hx0
    · rw [uIcc_of_le h2.le]
      exact ⟨mul_nonneg hs.1.le h2.le, mul_le_of_le_one_left h2.le hs.2.le⟩
  refine ⟨q, z₀, fun U hU => ?_⟩
  have hU' : ∀ j, ∀ᶠ a in 𝓝 (proj (q j)), ∀ z, e₀ z = a → z ∈ U := fun j =>
    e₀.continuous.isClosedMap.eventually_nhds_fiber _ fun z hz => by
      by_cases hj : j = 0
      · subst hj
        exact hinj (hz.trans hz₀.symm) ▸ hU
      · exact absurd hz (hoff j hj _ z)
  filter_upwards [eventually_isThinMarking h0 hx0 hx1 hx2 hs, eventually_all.2 fun j =>
    eventually_forall_norm_sub_le (continuous_proj.continuousAt.eventually ((hsQ j).and (hU' j)))]
    with R hq hR
  have hR' : ∀ a ∈ markDiscs q (2 * R), ((∀ i z, d i z = a → 3 / 4 < stripCoordinate z) ∧
      ∀ z, e₀ z = a → (z : ℂ) ∈ puncturedTriangle ∧ (z : ℂ) ∈ incomingEnd τ ∧
        3 / 4 < stripCoordinate z) ∧ ∀ z, e₀ z = a → z ∈ U := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hw
    exact hR j w (mem_closedBall_iff_norm.1 hj)
  refine ⟨hq, fun e he z hz => ?_, fun e he z hz => ?_⟩
  · obtain rfl := hu e he
    exact ⟨(hR' _ hz).2 z rfl, (hR' _ hz).1.2 z rfl⟩
  · rcases hdu e he with hc | ⟨i, hi⟩
    · obtain ⟨⟨_, _, -, -, t0, -⟩, -⟩ := he
      refine absurd ?_ (disjoint_left.1 ((thinCircles h0 h1 hq).markDiscs_disjoint 0) hz)
      rw [hc z ⟨1, by simp⟩]
      exact t0 _ (by simp) (by simp)
    · obtain ⟨c, hc, rfl⟩ := hi.exists_eq_comp_diskTranslation
      have h2 := (hR' _ hz).1.1 i (diskTranslation c hc z) rfl
      have h3 : stripCoordinate (diskTranslation c hc z) = stripCoordinate z :=
        congrArg (· / π) (arg_diskTranslationFun hc (mem_closedBall_zero_iff.1 z.2))
      rwa [h3] at h2

end FurtherProofs.NeckTriangles

end
