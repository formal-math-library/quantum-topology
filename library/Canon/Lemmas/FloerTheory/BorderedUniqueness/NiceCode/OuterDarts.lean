/-
The edges of the auxiliary pair outside the disc of radius three quarters about the puncture.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.NiceCode.AuxPair
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.FloerAnalysis.LSP.EdgeStrip

/-!
# Outer darts

The crossings of an auxiliary pair are those of the α- and β-curves and the four points where
the rays leave the rim.  A dart is outer when its edge stays off the disc bounded by the rim.
Every dart at a β-crossing is outer, and one dart at each point of the rim: the one out along the
ray.  So the outer darts are the darts of the bordered code, the puncture standing for the four
points of the rim.

## Main definitions

* `FloerTheory.BorderedUniqueness.NiceCode.IsOuter`: outer darts.
* `FloerTheory.BorderedUniqueness.NiceCode.codeDart`: the outer dart of a dart of the code.
* `FloerTheory.BorderedUniqueness.NiceCode.codeEdge`: the edges of the code.
-/

open Set Filter Topology Metric HeegaardFloer BorderedFloer BorderedFloer.AnalyticDiagramTest
  BorderedFloer.Gluing
open FloerAnalysis FloerAnalysis.Cells
open scoped Real ComplexConjugate Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.NiceCode

/-- The change between two positive charts has positive area at each point. -/
theorem exists_change_area_pos {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {χ χ' : OpenPartialHomeomorph S ℂ} (hχ : IsPositive χ)
    (hχ' : IsPositive χ') {a : ℂ} (ha : a ∈ χ.target) (ha' : χ.symm a ∈ χ'.source) :
    ∃ L : ℂ →L[ℝ] ℂ, 0 < area L ∧ HasFDerivAt (χ' ∘ χ.symm) L a := by
  set q := χ.symm a with hq
  obtain ⟨L, hL, hLpos⟩ := hχ q (χ.map_target ha)
  obtain ⟨E, rfl⟩ := exists_equiv_of_area_ne_zero hLpos.ne'
  obtain ⟨L', hL', hLpos'⟩ := hχ' q ha'
  set κ := chartAt ℂ q
  have hκq : κ.symm (κ q) = q := κ.left_inv (mem_chart_source ℂ q)
  have hsrc : κ q ∈ (κ.symm.trans χ).source :=
    ⟨κ.map_source (mem_chart_source ℂ q), show κ.symm (κ q) ∈ χ.source by
      rw [hκq]; exact χ.map_target ha⟩
  have hea : (κ.symm.trans χ) (κ q) = a := by
    show χ (κ.symm (κ q)) = a
    rw [hκq]; exact χ.right_inv ha
  have hsymm : (κ.symm.trans χ).symm a = κ q := hea ▸ (κ.symm.trans χ).left_inv hsrc
  have hinv : HasFDerivAt (κ.symm.trans χ).symm (E.symm : ℂ →L[ℝ] ℂ) a :=
    (κ.symm.trans χ).hasFDerivAt_symm (hea ▸ (κ.symm.trans χ).map_source hsrc)
      (by rw [hsymm]; exact hL)
  have hEpos : 0 < area (E.symm : ℂ →L[ℝ] ℂ) := by
    have h1 : area ((E : ℂ →L[ℝ] ℂ).comp (E.symm : ℂ →L[ℝ] ℂ)) = 1 := by
      rw [ContinuousLinearEquiv.coe_comp_coe_symm, area_id]
    rw [area_comp] at h1
    exact pos_of_mul_pos_right (h1.symm ▸ one_pos) hLpos.le
  refine ⟨L'.comp (E.symm : ℂ →L[ℝ] ℂ), by rw [area_comp]; exact mul_pos hLpos' hEpos, ?_⟩
  refine (HasFDerivAt.comp a (g := χ' ∘ κ.symm) (hsymm.symm ▸ hL') hinv).congr_of_eventuallyEq ?_
  filter_upwards [(χ.continuousAt_symm ha).preimage_mem_nhds
    (κ.open_source.mem_nhds (mem_chart_source ℂ q))] with z hz
  show χ' (χ.symm z) = χ' (κ.symm (κ (χ.symm z)))
  rw [κ.left_inv hz]

variable (H : AnalyticBorderedDiagram torusCircle)

/-! ### The rim and its four points on the α-curves -/

theorem mem_rim_iff {x : H.Surface} :
    x ∈ rim H ↔ x ∈ H.endChart.source ∧ ‖H.endChart x‖ = 3 / 4 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    have hz' := mem_endChart_target H (by rw [hz]; norm_num : ‖z‖ < 1)
    exact ⟨H.endChart.map_target hz', by rw [H.endChart.right_inv hz', hz]⟩
  · rintro ⟨hs, hn⟩
    exact ⟨_, mem_sphere_zero_iff_norm.2 hn, H.endChart.left_inv hs⟩

theorem rim_subset_disc : rim H ⊆ disc H (3 / 4) := image_mono sphere_subset_closedBall

theorem isClosed_rim : IsClosed (rim H) :=
  ((isCompact_sphere (0 : ℂ) (3 / 4)).image_of_continuousOn
    (H.endChart.continuousOn_symm.mono fun _ hz =>
      mem_endChart_target H ((mem_sphere_zero_iff_norm.1 hz).trans_lt (by norm_num)))).isClosed

theorem notMem_disc_of_mem_betaSet {ρ : ℝ} (hρ : ρ < 1) {x : H.Surface} (hx : x ∈ H.betaSet) :
    x ∉ disc H ρ := fun h => notMem_betaSet_of_mem_source H (disc_subset_source H hρ h) hx

theorem notMem_smallDisc_of_mem_rim {x : H.Surface} (hx : x ∈ rim H) : x ∉ disc H (1 / 4) :=
  fun h => by
    have h1 := ((mem_disc_iff H (by norm_num)).1 h).2
    rw [((mem_rim_iff H).1 hx).2] at h1
    norm_num at h1

theorem disjoint_betaSet_rim : Disjoint H.betaSet (rim H) := disjoint_left.2 fun _ hx hr =>
  notMem_disc_of_mem_betaSet H (by norm_num : (3 / 4 : ℝ) < 1) hx (rim_subset_disc H hr)

/-- A connected set without a point of the rim is on one side of it. -/
theorem disjoint_disc_of_isPreconnected {C : Set H.Surface} (hC : IsPreconnected C)
    (hrim : Disjoint C (rim H)) {x : H.Surface} (hx : x ∈ C) (hxd : x ∉ disc H (3 / 4)) :
    Disjoint C (disc H (3 / 4)) := by
  set U := H.endChart.source ∩ H.endChart ⁻¹' ball 0 (3 / 4)
  have hcover : C ⊆ (disc H (3 / 4))ᶜ ∪ U := fun y hy => by
    by_cases h : y ∈ disc H (3 / 4)
    · obtain ⟨hs, hn⟩ := (mem_disc_iff H (by norm_num)).1 h
      refine Or.inr ⟨hs, mem_ball_zero_iff.2 (hn.lt_of_ne fun e => ?_)⟩
      exact disjoint_left.1 hrim hy ((mem_rim_iff H).2 ⟨hs, e⟩)
    · exact Or.inl h
  have h := hC.subset_left_of_subset_union (isClosed_disc H (by norm_num)).isOpen_compl
    (H.endChart.isOpen_inter_preimage isOpen_ball)
    (disjoint_left.2 fun y hy hy' => hy ((mem_disc_iff H (by norm_num)).2
      ⟨hy'.1, (mem_ball_zero_iff.1 hy'.2).le⟩)) hcover ⟨x, hx, hxd⟩
  exact disjoint_left.2 fun y hy hy' => h hy hy'

/-- The direction of the ray in the direction `j` of the code. -/
def ray (j : ZMod 4) : ℂ := polar 1 (H.angle (endOf j))

theorem conj_ray_mul_ray (j : ZMod 4) : conj (ray H j) * ray H j = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ray,
    norm_polar zero_le_one]
  simp

/-- The point where the ray in the direction `j` meets the rim. -/
def rimPoint (j : ZMod 4) : H.Surface := (punctureChart H).symm (((3 / 4 : ℝ) : ℂ) * dir j)

theorem rimPoint_eq (j : ZMod 4) :
    rimPoint H j = H.endChart.symm (((3 / 4 : ℝ) : ℂ) * ray H j) := by
  rw [rimPoint, punctureChart_symm, endMap_dir H (by norm_num)]
  simp [ray, polar]

theorem norm_three_quarters_mul_ray (j : ZMod 4) : ‖((3 / 4 : ℝ) : ℂ) * ray H j‖ = 3 / 4 := by
  rw [norm_mul, ray, norm_polar zero_le_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by norm_num)]

theorem endChart_rimPoint (j : ZMod 4) :
    rimPoint H j ∈ H.endChart.source ∧
      H.endChart (rimPoint H j) = ((3 / 4 : ℝ) : ℂ) * ray H j := by
  have h := mem_endChart_target H
    (by rw [norm_three_quarters_mul_ray H j]; norm_num : ‖((3 / 4 : ℝ) : ℂ) * ray H j‖ < 1)
  exact rimPoint_eq H j ▸ ⟨H.endChart.map_target h, H.endChart.right_inv h⟩

theorem rimPoint_mem_rim (j : ZMod 4) : rimPoint H j ∈ rim H :=
  (mem_rim_iff H).2 ⟨(endChart_rimPoint H j).1, by
    rw [(endChart_rimPoint H j).2, norm_three_quarters_mul_ray]⟩

theorem three_quarters_dir_mem_ball (j : ZMod 4) :
    ((3 / 4 : ℝ) : ℂ) * dir j ∈ ball (0 : ℂ) 1 := by
  simp [dir]
  norm_num

theorem rimPoint_mem_alphaSet (j : ZMod 4) : rimPoint H j ∈ H.alphaSet := by
  refine (mem_alphaSet_iff H (three_quarters_dir_mem_ball j)).2 ?_
  rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
    simp [dir, show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
      show (3 : ZMod 4).val = 3 from rfl, pow_succ]

theorem rimPoint_injective : Function.Injective (rimPoint H) := by
  intro i j h
  have hb : ∀ k, ((3 / 4 : ℝ) : ℂ) * dir k ∈ (punctureChart H).target := fun k =>
    (punctureChart_target H).symm ▸ three_quarters_dir_mem_ball k
  have h2 := mul_left_cancel₀ (by norm_num) ((punctureChart H).symm.injOn (hb i) (hb j) h)
  revert h2
  rcases Manifold3.quarter_cases i with rfl | rfl | rfl | rfl <;>
    rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
      simp [dir, Complex.ext_iff, show (1 : ZMod 4).val = 1 from rfl,
        show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl, pow_succ] <;>
      norm_num

/-- A point of an axis on the side of a direction is on that half axis. -/
theorem eq_norm_mul_dir {z : ℂ} {j : ZMod 4} (h : z.im = 0 ∨ z.re = 0)
    (hre : 0 < (conj (dir j) * z).re) : z = (‖z‖ : ℂ) * dir j := by
  obtain ⟨x, y⟩ := z
  rcases h with h | h <;> simp only at h <;> subst h <;>
    rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
      simp [dir, show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
        show (3 : ZMod 4).val = 3 from rfl, pow_succ] at hre ⊢ <;>
      simp [Complex.ext_iff, Complex.norm_def, Complex.normSq_apply, Real.sqrt_mul_self_eq_abs,
        abs_of_pos, abs_of_neg, hre]

/-- A point of the rim on an α-curve is one of the four. -/
theorem exists_rimPoint_eq {x : H.Surface} (hx : x ∈ rim H) (ha : x ∈ H.alphaSet) :
    ∃ j, rimPoint H j = x := by
  obtain ⟨hs, hn⟩ := (mem_rim_iff H).1 hx
  set z := punctureChart H x with hzdef
  have hz : z ∈ ball (0 : ℂ) 1 := punctureChart_target H ▸ (punctureChart H).map_source hs
  have hinv : (punctureChart H).symm z = x := (punctureChart H).left_inv hs
  have h := (mem_alphaSet_iff H hz).1 (hinv.symm ▸ ha)
  have hnz : ‖z‖ = 3 / 4 := by
    rw [← hn, ← hinv, punctureChart_symm,
      H.endChart.right_inv (mem_endChart_target H (by
        rw [norm_endMap]; exact mem_ball_zero_iff.1 hz)), norm_endMap]
  have hj : ∃ j, 0 < (conj (dir j) * z).re := by
    by_contra hcon
    push Not at hcon
    have h0 := hcon 0
    have h1 := hcon 1
    have h2 := hcon 2
    have h3 := hcon 3
    simp [dir, show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
      show (3 : ZMod 4).val = 3 from rfl, pow_succ] at h0 h1 h2 h3
    have : z = 0 := Complex.ext (le_antisymm h0 h2) (le_antisymm h1 h3)
    rw [this, norm_zero] at hnz
    norm_num at hnz
  obtain ⟨j, hj⟩ := hj
  refine ⟨j, ?_⟩
  rw [rimPoint, ← hnz, ← eq_norm_mul_dir h hj, hinv]

/-! ### The crossings of an auxiliary pair -/

variable {H} {d : ℕ} {P : CurvePair H.Surface d} (hP : IsAuxPair H P)

include hP

theorem mem_crossings_iff {x : H.Surface} :
    x ∈ P.crossings ↔ x ∈ H.alphaSet ∧ (x ∈ H.betaSet ∨ x ∈ rim H) := by
  show x ∈ P.union false ∧ x ∈ P.union true ↔ _
  rw [hP.union_true]
  refine and_congr_left fun h => hP.union_false_iff x ?_
  exact h.elim (notMem_disc_of_mem_betaSet H (by norm_num)) (notMem_smallDisc_of_mem_rim H)

/-- The crossing of the pair at a crossing of the α- and β-curves. -/
def betaCrossing (x : ↥(H.alphaSet ∩ H.betaSet)) : P.Crossing :=
  ⟨x, (mem_crossings_iff hP).2 ⟨x.2.1, Or.inl x.2.2⟩⟩

/-- The crossing of the pair at a point of the rim. -/
def rimCrossing (j : ZMod 4) : P.Crossing :=
  ⟨rimPoint H j, (mem_crossings_iff hP).2
    ⟨rimPoint_mem_alphaSet H j, Or.inr (rimPoint_mem_rim H j)⟩⟩

theorem crossing_cases (p : P.Crossing) :
    (∃ x, betaCrossing hP x = p) ∨ ∃ j, rimCrossing hP j = p := by
  obtain ⟨ha, hb | hr⟩ := (mem_crossings_iff hP).1 p.2
  · exact Or.inl ⟨⟨p, ha, hb⟩, rfl⟩
  · obtain ⟨j, hj⟩ := exists_rimPoint_eq H hr ha
    exact Or.inr ⟨j, Subtype.ext hj⟩

/-- The crossings of the α- and β-curves are finitely many. -/
theorem finite_alphaBeta : Finite ↥(H.alphaSet ∩ H.betaSet) :=
  Finite.of_injective (betaCrossing hP) fun _ _ h => Subtype.ext (congrArg (Subtype.val) h :)

omit hP in
/-- A dart is outer when its edge avoids the disc bounded by the rim. -/
def IsOuter (e : P.Dart) : Prop := ∀ t ∈ Ioo (0 : ℝ) 1, P.edgePath e t ∉ disc H (3 / 4)

omit hP in
theorem IsOuter.flipDart {e : P.Dart} (h : IsOuter e) : IsOuter (P.flipDart e) := fun t ht => by
  rw [P.edgePath_flipDart]
  exact h _ ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- An edge without a point of the rim that starts outside the disc is outer. -/
theorem isOuter_of_eventually {e : P.Dart} (hf : P.family e = false)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), P.edgePath e t ∉ disc H (3 / 4)) : IsOuter e := by
  obtain ⟨t₀, ht₀, ht₀'⟩ := (h.and (Ioo_mem_nhdsGT one_pos)).exists
  have hrim : Disjoint (P.edgePath e '' Ioo (0 : ℝ) 1) (rim H) := by
    rw [disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hr
    refine P.edgePath_not_mem_crossings e ht ⟨hf ▸ P.edgePath_mem_union e t, ?_⟩
    rw [hP.union_true]
    exact Or.inr hr
  exact fun t ht => disjoint_left.1 (disjoint_disc_of_isPreconnected H
    (isPreconnected_Ioo.image _ (P.continuous_edgePath e).continuousOn) hrim
    (mem_image_of_mem _ ht₀') ht₀) (mem_image_of_mem _ ht)

/-- An edge of the upper family stays in the β-circles or in the rim. -/
theorem edgePath_mem_of_family_true {e : P.Dart} (hf : P.family e = true) (t : ℝ) :
    P.edgePath e t ∈ H.betaSet ↔ (e.1 : H.Surface) ∈ H.betaSet := by
  have hsub : ∀ x ∈ range (P.edgePath e), x ∈ H.betaSet ∪ rim H := by
    rintro _ ⟨t, rfl⟩
    exact hP.union_true ▸ hf ▸ P.edgePath_mem_union e t
  have hd := disjoint_iff_inter_eq_empty.1 (disjoint_betaSet_rim H)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1
    (isPreconnected_range (P.continuous_edgePath e)) _ _
    (isClosed_iUnion_of_finite fun j =>
      (isCompact_range (H.circle_spec.1 j).1.isEmbedding.continuous).isClosed)
    (isClosed_rim H) hsub (by
      rw [show (⋃ j, range (H.beta j)) ∩ rim H = ∅ from hd, inter_empty]) with h | h
  · exact iff_of_true (h (mem_range_self t)) (P.edgePath_zero e ▸ h (mem_range_self 0))
  · exact iff_of_false (disjoint_right.1 (disjoint_betaSet_rim H) (h (mem_range_self t)))
      (disjoint_right.1 (disjoint_betaSet_rim H) (P.edgePath_zero e ▸ h (mem_range_self 0)))

/-- All darts at a β-crossing are outer. -/
theorem isOuter_of_mem_betaSet {e : P.Dart} (hb : (e.1 : H.Surface) ∈ H.betaSet) :
    IsOuter e := by
  cases hf : P.family e
  · refine isOuter_of_eventually hP hf ((((P.continuous_edgePath e).tendsto 0).mono_left
      nhdsWithin_le_nhds).eventually ((isClosed_disc H (by norm_num)).isOpen_compl.mem_nhds ?_))
    rw [P.edgePath_zero]
    exact notMem_disc_of_mem_betaSet H (by norm_num) hb
  · exact fun t _ => notMem_disc_of_mem_betaSet H (by norm_num)
      ((edgePath_mem_of_family_true hP hf t).2 hb)

/-- At a point of the rim exactly one dart is outer, and beside it the frame keeps the sides of
the ray. -/
theorem exists_outerEnd (j : ZMod 4) :
    ∃ k : ZMod 4, (∀ k', IsOuter ((rimCrossing hP j, k') : P.Dart) ↔ k' = k) ∧
      ∀ v : Bool, ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ sector (if v then k else k - 1) →
        0 < sgn v * (conj (ray H j) *
          H.endChart ((P.frame (rimCrossing hP j)).chart.symm z)).im := by
  set p := rimCrossing hP j
  set F := P.frame p
  set u := ray H j with hu
  have hu1 : conj u * u = 1 := conj_ray_mul_ray H j
  obtain ⟨hps, hpu⟩ := endChart_rimPoint H j
  have hF0 : F.chart.symm 0 = rimPoint H j := F.symm_zero
  have ht0 : (0 : ℂ) ∈ F.chart.target := by rw [F.target_eq]; exact mem_ball_self one_pos
  obtain ⟨L, hLpos, hL⟩ := exists_change_area_pos F.isPositive (isPositive_endChart H) ht0
    (hF0.symm ▸ hps)
  set T := fun z => H.endChart (F.chart.symm z) with hT
  have hT0 : T 0 = ((3 / 4 : ℝ) : ℂ) * u := by simp [hT, hF0, hpu, hu]
  have hc : ContinuousAt F.chart.symm 0 := F.chart.continuousAt_symm ht0
  have hg0 : (conj u * T 0).im = 0 := by
    rw [hT0, mul_left_comm, hu1, mul_one, Complex.ofReal_im]
  -- near the centre the frame is in the chart and off the small disc
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) 1 ∧ F.chart.symm z ∈ H.endChart.source ∧
      F.chart.symm z ∉ disc H (1 / 4) ∧ 0 < (conj u * T z).re ∧
      0 < (conj (dir j) * punctureChart H (F.chart.symm z)).re := by
    refine Eventually.and (ball_mem_nhds 0 one_pos)
      ((hc.eventually (H.endChart.open_source.mem_nhds (hF0.symm ▸ hps))).and
      ((hc.eventually ((isClosed_disc H (by norm_num)).isOpen_compl.mem_nhds
        (hF0.symm ▸ notMem_smallDisc_of_mem_rim H (rimPoint_mem_rim H j)))).and
      (Eventually.and ?_ ?_)))
    · refine ((Complex.continuous_re.continuousAt.comp ((continuous_const_mul _).continuousAt.comp
        hL.continuousAt))).eventually (eventually_gt_nhds ?_)
      show 0 < (conj u * T 0).re
      rw [hT0, mul_left_comm, hu1, mul_one, Complex.ofReal_re]
      norm_num
    · refine ((Complex.continuous_re.continuousAt.comp ((continuous_const_mul _).continuousAt.comp
        (((punctureChart H).continuousAt (hF0.symm ▸ hps : F.chart.symm 0 ∈ _)).comp
          hc)))).eventually (eventually_gt_nhds ?_)
      show 0 < (conj (dir j) * punctureChart H (F.chart.symm 0)).re
      rw [hF0, rimPoint, (punctureChart H).right_inv
        ((punctureChart_target H).symm ▸ three_quarters_dir_mem_ball j), mul_left_comm,
        conj_dir_mul_dir, mul_one, Complex.ofReal_re]
      norm_num
  -- the real axis of the frame runs along the ray
  have hray : ∀ᶠ s : ℝ in 𝓝 0, T (s : ℂ) = (‖T (s : ℂ)‖ : ℂ) * u := by
    filter_upwards [(Complex.continuous_ofReal.tendsto' 0 0 rfl).eventually hnear]
      with s ⟨hb, hs, hd, _, hre⟩
    have ha : F.chart.symm (s : ℂ) ∈ H.alphaSet :=
      (hP.union_false_iff _ hd).1 ((F.mem_union_iff _ hb).1.2 (Complex.ofReal_im s))
    set z := punctureChart H (F.chart.symm (s : ℂ))
    have hz : z ∈ ball (0 : ℂ) 1 := punctureChart_target H ▸ (punctureChart H).map_source hs
    have hinv : (punctureChart H).symm z = F.chart.symm (s : ℂ) :=
      (punctureChart H).left_inv hs
    have hax := eq_norm_mul_dir ((mem_alphaSet_iff H hz).1 (hinv.symm ▸ ha)) hre
    have hTs : T (s : ℂ) = polar ‖z‖ (H.angle (endOf j)) := by
      show H.endChart (F.chart.symm (s : ℂ)) = _
      rw [← hinv, punctureChart_symm, H.endChart.right_inv (mem_endChart_target H (by
        rw [norm_endMap]; exact mem_ball_zero_iff.1 hz))]
      conv_lhs => rw [hax]
      exact endMap_dir H (norm_nonneg z) j
    rw [hTs, norm_polar (norm_nonneg z), hu, ray]
    simp [polar]
  have hline : ∀ w : ℂ, HasDerivAt (fun t : ℝ => conj u * T ((t : ℂ) * w)) (conj u * L w) 0 :=
    fun w => by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * w) w 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const w
      exact (hL.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)).const_mul _
  have hre : ∀ w, HasDerivAt (fun t : ℝ => (conj u * T ((t : ℂ) * w)).re) (conj u * L w).re 0 :=
    fun w => Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hline w)
  have him : ∀ w, HasDerivAt (fun t : ℝ => (conj u * T ((t : ℂ) * w)).im) (conj u * L w).im 0 :=
    fun w => Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hline w)
  have hL1 : (conj u * L 1).im = 0 := by
    refine (him 1).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hray] with s hs
    rw [mul_one, hs, mul_left_comm, hu1, mul_one, Complex.ofReal_im]
  have hne : ∀ w : ℂ, w ≠ 0 → L w ≠ 0 := fun w hw h0 => by
    have e1 := im_conj_mul_map L w (Complex.I * w)
    rw [h0, map_zero, zero_mul, Complex.zero_im, mul_left_comm,
      ← Complex.normSq_eq_conj_mul_self] at e1
    simp [hLpos.ne', hw] at e1
  have ha0 : (conj u * L 1).re ≠ 0 := fun h => hne 1 one_ne_zero
    ((mul_eq_zero.1 (Complex.ext h hL1 : conj u * L 1 = 0)).resolve_left fun h0 => by
      simp [h0] at hu1)
  obtain ⟨k, hk, hdk, hapos⟩ : ∃ k : ZMod 4, endFamily k = false ∧ (dir k).im = 0 ∧
      0 < (conj u * L (dir k)).re := by
    rcases lt_or_gt_of_ne ha0 with h | h
    · refine ⟨2, rfl, by simp [dir, show (2 : ZMod 4).val = 2 from rfl], ?_⟩
      rw [show dir 2 = -1 by simp [dir, show (2 : ZMod 4).val = 2 from rfl], map_neg, mul_neg,
        Complex.neg_re]
      exact neg_pos.2 h
    · exact ⟨0, rfl, by simp [dir], by simpa [dir] using h⟩
  have hk0 : (conj u * L (dir k)).im = 0 := by
    rw [show dir k = (dir k).re • (1 : ℂ) from Complex.ext (by simp) (by simp [hdk]),
      map_smul, mul_smul_comm]
    simp [hL1]
  -- the derivative across the ray
  have hIk : 0 < (conj u * L (Complex.I * dir k)).im := by
    have e1 := im_conj_mul_map L (dir k) (Complex.I * dir k)
    rw [mul_left_comm (conj (dir k)), conj_dir_mul_dir, mul_one, Complex.I_im, mul_one] at e1
    have e2 : conj (L (dir k)) * L (Complex.I * dir k) =
        ((conj u * L (dir k)).re : ℂ) * (conj u * L (Complex.I * dir k)) := by
      have e3 : L (dir k) = ((conj u * L (dir k)).re : ℂ) * u := by
        rw [show ((conj u * L (dir k)).re : ℂ) = conj u * L (dir k) from
          Complex.ext rfl (by simp [hk0]), mul_comm (conj u), mul_assoc, hu1, mul_one]
      conv_lhs => rw [e3, map_mul, Complex.conj_ofReal, mul_assoc]
    rw [e2, Complex.im_ofReal_mul] at e1
    exact pos_of_mul_pos_right (e1 ▸ hLpos) hapos.le
  -- the start of the two edges along the ray
  have hsign : ∀ w : ℂ, w.im = 0 → 0 < (conj u * L w).re →
      ∀ᶠ t : ℝ in 𝓝[>] 0, 3 / 4 < ‖T ((t : ℂ) * w)‖ ∧ ‖T (-(t : ℂ) * w)‖ < 3 / 4 := by
    intro w hw hpos
    have hd := hre w
    have h0 : (conj u * T ((0 : ℝ) : ℂ) * 1).re = 3 / 4 := by
      rw [Complex.ofReal_zero, mul_one, hT0, mul_left_comm, hu1, mul_one, Complex.ofReal_re]
    have hev := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (eventually_gt_nhds hpos)
    have hp : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) :=
      tendsto_id.mono_right (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
    have hm : Tendsto (fun t : ℝ => -t) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_neg.tendsto' 0 0 neg_zero),
        eventually_nhdsWithin_of_forall fun t ht => neg_ne_zero.2 (ne_of_gt ht)⟩
    have hrayw : ∀ᶠ t : ℝ in 𝓝 0, T ((t : ℂ) * w) = (‖T ((t : ℂ) * w)‖ : ℂ) * u := by
      filter_upwards [((continuous_id.mul continuous_const).tendsto' (0 : ℝ) 0
        (zero_mul w.re)).eventually hray] with t ht
      rwa [show ((t : ℂ) * w) = ((id t * w.re : ℝ) : ℂ) from
        Complex.ext (by simp) (by simp [hw])]
    filter_upwards [hp.eventually hev, hm.eventually hev,
      (hp.mono_right nhdsWithin_le_nhds).eventually hrayw,
      (hm.mono_right nhdsWithin_le_nhds).eventually hrayw, self_mem_nhdsWithin]
      with t h1 h2 h3 h4 ht
    have ht' : (0 : ℝ) < t := ht
    rw [slope_def_field, h3] at h1
    rw [slope_def_field, h4] at h2
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, mul_left_comm (conj u), hu1, mul_one,
      Complex.ofReal_re, hT0, Complex.ofReal_neg] at h1 h2
    constructor
    · have := mul_pos h1 ht'
      rw [div_mul_cancel₀ _ ht'.ne'] at this
      linarith
    · have := mul_neg_of_pos_of_neg h2 (neg_lt_zero.2 ht')
      rw [div_mul_cancel₀ _ (neg_ne_zero.2 ht'.ne')] at this
      linarith
  have hstart : ∀ k', ∀ᶠ t : ℝ in 𝓝[>] 0, P.edgePath ((p, k') : P.Dart) t =
      F.chart.symm (((P.len ((p, k') : P.Dart) / F.radius * t : ℝ) : ℂ) * dir k') := by
    intro k'
    have hR : 0 < F.radius / P.len ((p, k') : P.Dart) := div_pos F.radius_pos (P.len_spec _).1
    filter_upwards [Ioo_mem_nhdsGT hR] with t ht
    rw [P.edgePath_frameAxis ((p, k') : P.Dart) ht.1.le (by
      have := ht.2
      rwa [lt_div_iff₀ (P.len_spec _).1, mul_comm] at this)]
    rw [mul_div_right_comm]
  have hscale : ∀ k', Tendsto (fun t : ℝ => P.len ((p, k') : P.Dart) / F.radius * t)
      (𝓝[>] 0) (𝓝[>] 0) := fun k' => by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const_mul _).tendsto' 0 0 (mul_zero _)), ?_⟩
    exact eventually_nhdsWithin_of_forall fun t ht =>
      mul_pos (div_pos (P.len_spec _).1 F.radius_pos) ht
  have hsrc : ∀ w : ℂ, ∀ᶠ t : ℝ in 𝓝[>] 0, F.chart.symm ((t : ℂ) * w) ∈ H.endChart.source :=
    fun w => ((((Complex.continuous_ofReal.mul continuous_const).tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds).eventually hnear).mono fun t ht => ht.2.1
  refine ⟨k, fun k' => ⟨fun hout => ?_, ?_⟩, ?_⟩
  · cases hf : endFamily k'
    · -- the other end of the axis runs into the disc
      by_contra hne'
      have hk2 : dir k' = -dir k := by
        revert hf hk hne'
        rcases Manifold3.quarter_cases k with rfl | rfl | rfl | rfl <;>
          rcases Manifold3.quarter_cases k' with rfl | rfl | rfl | rfl <;>
            simp [endFamily, dir, show (2 : ZMod 4).val = 2 from rfl]
      obtain ⟨t, hin, het, hs, ht⟩ :=
        (((hscale k').eventually (hsign _ hdk hapos)).and ((hstart k').and
          (((hscale k').eventually (hsrc (dir k'))).and (Ioo_mem_nhdsGT one_pos)))).exists
      refine hout t ht ?_
      rw [het, mem_disc_iff H (by norm_num)]
      refine ⟨hs, le_of_lt ?_⟩
      show ‖T _‖ < _
      rw [hk2, mul_neg, ← neg_mul]
      exact hin.2
    · have hb : ¬ rimPoint H j ∈ H.betaSet :=
        disjoint_right.1 (disjoint_betaSet_rim H) (rimPoint_mem_rim H j)
      have h := P.edgePath_mem_union ((p, k') : P.Dart) (1 / 2)
      rw [show P.family ((p, k') : P.Dart) = true from hf, hP.union_true] at h
      refine absurd ?_ (hout (1 / 2) ⟨by norm_num, by norm_num⟩)
      exact h.elim
        (fun h => absurd ((edgePath_mem_of_family_true hP (e := ((p, k') : P.Dart)) hf _).1 h) hb)
        fun h => rim_subset_disc H h
  · intro hk'
    subst hk'
    refine isOuter_of_eventually hP hk ?_
    filter_upwards [(hscale k').eventually (hsign _ hdk hapos), hstart k',
      (hscale k').eventually (hsrc (dir k'))] with t h1 h2 h3
    rw [h2, mem_disc_iff H (by norm_num)]
    rintro ⟨-, hn⟩
    exact absurd hn (not_le.2 h1.1)
  · intro v
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
    set G := sector (if v then k else k - 1) ∩ ball 0 δ
    have hG : IsPreconnected G :=
      ((Manifold3.convex_sector _).inter (convex_ball 0 δ)).isPreconnected
    have hf : ContinuousOn (fun z => (conj u * T z).im) G := fun z hz => by
      have h2 : ContinuousAt T z := (H.endChart.continuousAt (hball z hz.2).2.1).comp
        (F.chart.continuousAt_symm (F.target_eq.symm ▸ (hball z hz.2).1))
      exact (Complex.continuous_im.continuousAt.comp
        ((continuous_const_mul _).continuousAt.comp h2)).continuousWithinAt
    have h0 : ∀ z ∈ G, (conj u * T z).im ≠ 0 := fun z hz h => by
      obtain ⟨hb, hs, hd, hpos, -⟩ := hball z hz.2
      set r := (conj u * T z).re
      have hTz : T z = (r : ℂ) * u := by
        rw [show (r : ℂ) = conj u * T z from Complex.ext rfl (by simp [h]),
          mul_comm (conj u), mul_assoc, hu1, mul_one]
      have hr1 : r < 1 := by
        have h1 : ‖T z‖ < 1 := mem_ball_zero_iff.1
          (H.endChart_spec.2.2.1 ▸ H.endChart.map_source hs)
        rwa [hTz, norm_mul, hu, ray, norm_polar zero_le_one, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hpos.le] at h1
      have hrb : (r : ℂ) * dir j ∈ ball (0 : ℂ) 1 := by
        simp [dir, abs_of_pos hpos, hr1]
      have hx : F.chart.symm z = (punctureChart H).symm ((r : ℂ) * dir j) := by
        rw [punctureChart_symm, endMap_dir H hpos.le,
          show polar r (H.angle (endOf j)) = (r : ℂ) * u by simp [hu, ray, polar], ← hTz]
        exact (H.endChart.left_inv hs).symm
      refine Manifold3.im_ne_zero_of_mem_sector hz.1 ((F.mem_union_iff z hb).1.1 ?_)
      refine (hP.union_false_iff _ hd).2 (hx ▸ (mem_alphaSet_iff H hrb).2 ?_)
      rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
        simp [dir, show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
          show (3 : ZMod 4).val = 3 from rfl, pow_succ]
    -- a point just beside the axis on that side
    set w := dir k * (1 + (sgn v : ℂ) * Complex.I) with hw
    have hslope : 0 < sgn v * (conj u * L w).im := by
      rw [hw, mul_add, mul_one, mul_left_comm, mul_comm (dir k), map_add,
        show ((sgn v : ℝ) : ℂ) * (Complex.I * dir k) = sgn v • (Complex.I * dir k) from rfl,
        map_smul, mul_add, mul_smul_comm, Complex.add_im, hk0, zero_add, Complex.smul_im,
        smul_eq_mul, ← mul_assoc, sgn_mul_self, one_mul]
      exact hIk
    have hp : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) :=
      tendsto_id.mono_right (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
    have hto : Tendsto (fun t : ℝ => (t : ℂ) * w) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      ((Complex.continuous_ofReal.mul continuous_const).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    obtain ⟨t, ht, htδ, htb, hts⟩ := (((hasDerivAt_iff_tendsto_slope.1
      ((him w).const_mul (sgn v))).comp hp |>.eventually (eventually_gt_nhds hslope)).and
      ((hto.eventually (ball_mem_nhds 0 hδ)).and
        ((hto.eventually (ball_mem_nhds 0 one_pos)).and self_mem_nhdsWithin))).exists
    have hts' : (0 : ℝ) < t := hts
    have htw : (t : ℂ) * w ∈ G := by
      refine ⟨mem_sector_iff_dir.2 ⟨htb, ?_⟩, htδ⟩
      rw [mul_left_comm (conj _), hw, ← mul_assoc (conj _)]
      cases v
      · rw [show dir k = Complex.I * dir (k - 1) by rw [← dir_add_one, sub_add_cancel],
          mul_left_comm (conj _)]
        simp [conj_dir_mul_dir, hts']
      · simp [conj_dir_mul_dir, hts']
    have htpos : 0 < sgn v * (conj u * T ((t : ℂ) * w)).im := by
      rw [Function.comp_apply, slope_def_field, Complex.ofReal_zero, zero_mul, hg0, mul_zero,
        sub_zero, sub_zero] at ht
      have := mul_pos ht hts'
      rwa [div_mul_cancel₀ _ hts'.ne'] at this
    filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with z hz hzs
    have h := CornerChart.mul_pos_of_isPreconnected hG hf h0 (z := z) ⟨hzs, hz⟩ htw
    cases v
    · simp only [sgn_false, neg_one_mul, Left.neg_pos_iff] at htpos ⊢
      exact neg_of_mul_pos_left (α := ℝ) h htpos.le
    · simp only [sgn_true, one_mul] at htpos ⊢
      exact pos_of_mul_pos_left h htpos.le

/-- The end of the outer dart at a point of the rim. -/
def outerEnd (j : ZMod 4) : ZMod 4 := (exists_outerEnd hP j).choose

/-- The outer dart of a dart of the code. -/
def codeDart : Option ↥(H.alphaSet ∩ H.betaSet) × ZMod 4 → P.Dart
  | (some x, j) => (betaCrossing hP x, j)
  | (none, j) => (rimCrossing hP j, outerEnd hP j)

theorem isOuter_codeDart (c : Option ↥(H.alphaSet ∩ H.betaSet) × ZMod 4) :
    IsOuter (codeDart hP c) := by
  obtain ⟨_ | x, j⟩ := c
  · exact ((exists_outerEnd hP j).choose_spec.1 _).2 rfl
  · exact isOuter_of_mem_betaSet hP x.2.2

theorem codeDart_injective : Function.Injective (codeDart hP) := by
  rintro ⟨_ | x, j⟩ ⟨_ | y, i⟩ h <;> simp only [codeDart, Prod.mk.injEq] at h
  · rw [rimPoint_injective H (congrArg Subtype.val h.1 :)]
  · have e : rimPoint H j = (y : H.Surface) := congrArg Subtype.val h.1
    exact absurd (e ▸ y.2.2)
      (disjoint_right.1 (disjoint_betaSet_rim H) (rimPoint_mem_rim H j))
  · have e : (x : H.Surface) = rimPoint H i := congrArg Subtype.val h.1
    exact absurd (e ▸ x.2.2)
      (disjoint_right.1 (disjoint_betaSet_rim H) (rimPoint_mem_rim H i))
  · rw [h.2, show x = y from Subtype.ext (congrArg Subtype.val h.1 :)]

theorem exists_codeDart_eq {e : P.Dart} (he : IsOuter e) : ∃ c, codeDart hP c = e := by
  obtain ⟨p, k⟩ := e
  rcases crossing_cases hP p with ⟨x, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨(some x, k), rfl⟩
  · exact ⟨(none, j), by rw [codeDart, ((exists_outerEnd hP j).choose_spec.1 k).1 he]; rfl⟩

/-- The edges of the code. -/
def codeEdge (c : Option ↥(H.alphaSet ∩ H.betaSet) × ZMod 4) :
    Option ↥(H.alphaSet ∩ H.betaSet) × ZMod 4 :=
  (exists_codeDart_eq hP (isOuter_codeDart hP c).flipDart).choose

theorem codeDart_codeEdge (c : Option ↥(H.alphaSet ∩ H.betaSet) × ZMod 4) :
    codeDart hP (codeEdge hP c) = P.flipDart (codeDart hP c) :=
  (exists_codeDart_eq hP (isOuter_codeDart hP c).flipDart).choose_spec

theorem codeEdge_codeEdge (c : Option ↥(H.alphaSet ∩ H.betaSet) × ZMod 4) :
    codeEdge hP (codeEdge hP c) = c :=
  codeDart_injective hP (by rw [codeDart_codeEdge, codeDart_codeEdge, P.flipDart_flipDart])

theorem codeEdge_ne (c : Option ↥(H.alphaSet ∩ H.betaSet) × ZMod 4) : codeEdge hP c ≠ c :=
  fun h => P.dartMap.flip_ne (codeDart hP c) ((codeDart_codeEdge hP c).symm.trans
    (congrArg (codeDart hP) h))

end FloerTheory.BorderedUniqueness.NiceCode
