/-
Marked points of the model of a stabilised triple.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathBase
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelMultiDiagram

/-!
# Marked points of a stabilised triple

The lower circle, the thin circle and the upper circle cut the torus into four regions.  Three are
thin, and the fourth holds the disc at which the connected sum is formed.  So the marked points of a
diagram, with one of the neck and one in each thin region, meet every region of the model.

## Main results

* `FurtherProofs.NeckTriangles.exists_mark_mem_component`: the regions of a sum, for curves of the
  torus whose regions off the disc are marked.
* `FurtherProofs.NeckTriangles.exists_mem_thin_component`: the regions of the torus.
* `FurtherProofs.NeckTriangles.exists_mark_mem_model_component`: the regions of the model of a
  stabilised multi-diagram.
-/

open Set Metric Topology HeegaardFloer Complex
open scoped Real

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.PairBlend FloerAnalysis.OneHandle AngleTorus

/-- The centre of the disc at the puncture is the point with both angles `π`. -/
theorem proj_pi_mem_torusCoord_source :
    proj ((π : ℂ) + (π : ℂ) * I) ∈ (torusCoordinates.coord 0).source := by
  have h : (torusCoordinates.coord 0).symm 0 = proj ((π : ℂ) + (π : ℂ) * I) := by
    rw [torusCoord_symm_eq, centredProj]
    simp
  rw [← h]
  exact (torusCoordinates.coord 0).map_target (torusCoordinates_target ▸ mem_ball_self four_pos)

/-! ### The regions of a sum -/

/-- Let `A` be a closed set off the disc of which `B` meets every component of the complement, and
`T` a closed set off the disc of the torus of which `M` meets every component of the complement that
does not meet the disc.  Then the marked points of the model and the images of the points of `M`
meet every component of the complement of the images of `A` and `T`. -/
theorem exists_mark_mem_component {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [CompactSpace X] (c : BoundaryCoordinates X 1)
    (hc : (c.coord 0).target = ball 0 4) {A : Set X} {T : Set AngleTorus} (hA : IsClosed A)
    (hAs : Disjoint (c.coord 0).source A) (hT : IsClosed T)
    (hTs : Disjoint (torusCoordinates.coord 0).source T) {M : Set AngleTorus}
    (hM : ∀ e ∉ T, (∃ y ∈ (torusCoordinates.coord 0).source, y ∈ connectedComponentIn Tᶜ e) ∨
      ∃ y ∈ M, y ∈ connectedComponentIn Tᶜ e)
    {B : Set X} (hB : ∀ x ∉ A, ∃ b ∈ B, b ∈ connectedComponentIn Aᶜ x) {p : ModelSurface c}
    (hp : p ∉ oldMap c '' A ∪ newMap c '' T) :
    ∃ q ∈ modelMarked c B ∪ newMap c '' M,
      q ∈ connectedComponentIn (oldMap c '' A ∪ newMap c '' T)ᶜ p := by
  have : LocallyConnectedSpace AngleTorus := ChartedSpace.locallyConnectedSpace ℂ AngleTorus
  set O := (torusCoordinates.coord 0).source with hO
  obtain ⟨o, ho⟩ : O.Nonempty := ⟨_, proj_pi_mem_torusCoord_source⟩
  set C := connectedComponentIn Tᶜ o with hC
  have hOc : IsPreconnected O := by
    rw [hO, ← (torusCoordinates.coord 0).symm_image_target_eq_source, torusCoordinates_target]
    exact (convex_ball _ _).isPreconnected.image _
      (torusCoordinates_target ▸ (torusCoordinates.coord 0).continuousOn_symm)
  have hOC : O ⊆ C := hOc.subset_connectedComponentIn ho fun y hy h => disjoint_left.1 hTs hy h
  have hTC : T ⊆ Cᶜ := fun y hy h => connectedComponentIn_subset _ _ h hy
  have hsrc : ∀ y ∉ O, y ∈ (newMap c).source := fun y hy => by
    rw [newMap_source c hc]
    exact notMem_small_disc torusCoordinates hy
  by_cases h : p ∈ newMap c '' Cᶜ
  · obtain ⟨y, hy, rfl⟩ := h
    have hyT : y ∉ T := fun h => hp (Or.inr ⟨y, h, rfl⟩)
    have hd : ∀ z ∈ connectedComponentIn Tᶜ y, z ∉ O := fun z hz hzO => hy <| by
      rw [hC, connectedComponentIn_eq (hOC hzO), ← connectedComponentIn_eq hz]
      exact mem_connectedComponentIn hyT
    obtain ⟨m, hm, hmC⟩ := (hM y hyT).resolve_left fun ⟨z, hz, hzC⟩ => hd z hzC hz
    refine ⟨_, Or.inr ⟨m, hm, rfl⟩, (isPreconnected_connectedComponentIn.image _
      ((newMap c).continuousOn.mono fun z hz => hsrc z (hd z hz))).subset_connectedComponentIn
      ⟨y, mem_connectedComponentIn hyT, rfl⟩ ?_ ⟨m, hmC, rfl⟩⟩
    rintro _ ⟨z, hz, rfl⟩ (⟨x, hx, he⟩ | ⟨t, ht, he⟩)
    · refine disjoint_left.1 hAs (coord_of_oldMap_eq_newMap c ?_ (hsrc z (hd z hz)) he).1 hx
      rw [oldMap_source]
      exact notMem_small_disc c fun h => disjoint_left.1 hAs h hx
    · refine connectedComponentIn_subset _ _ hz ((newMap c).injOn (hsrc t fun h => ?_)
        (hsrc z (hd z hz)) he ▸ ht)
      exact disjoint_left.1 hTs h ht
  · obtain ⟨q, hq, hqC⟩ := exists_modelMarked_mem_component c hc hA hAs
      (hT.isOpen_compl.connectedComponentIn (x := o)).isClosed_compl
      (disjoint_left.2 fun y hy h => h (hOC hy))
      (by rw [compl_compl]; exact isPreconnected_connectedComponentIn) hB (p := p)
      fun h' => h'.elim (fun h' => hp (Or.inl h')) h
    exact ⟨q, Or.inl hq, connectedComponentIn_mono _
      (compl_subset_compl.2 (union_subset_union_right _ (image_mono hTC))) hqC⟩

/-! ### The regions of the torus -/

/-- Angles at a distance less than `2 π` give different points of the circle. -/
theorem exp_ne_exp {a b : ℝ} (h : a ≠ b) (hab : |a - b| < 2 * π) : Circle.exp a ≠ Circle.exp b :=
  fun he => h (sub_eq_zero.1 (eq_zero_of_exp_eq_one (by rw [Circle.exp_sub, he, div_self']) hab))

/-- A point of the torus is off the three circles when its first angle is not zero and the second
one is neither zero nor the height. -/
theorem proj_mem_compl_thinTriple {h x y : ℝ} (hx : Circle.exp x ≠ 1) (hy : Circle.exp y ≠ 1)
    (hxy : Circle.exp y ≠ Circle.exp (h * thinHeight x)) :
    proj ((x : ℂ) + (y : ℂ) * I) ∈ (⋃ i, range (thinTriple h i))ᶜ := by
  rw [proj_ofReal_add, mem_compl_iff, mem_iUnion]
  rintro ⟨i, t, ht⟩
  fin_cases i
  · exact hy (congrArg Prod.snd ht).symm
  · obtain rfl : t = Circle.exp x := congrArg Prod.fst ht
    have h' : thinLower h (Circle.exp x) = AngleTorus.mk (Circle.exp x) (Circle.exp y) := ht
    rw [thinLower_exp, proj_ofReal_add] at h'
    exact hxy (congrArg Prod.snd h').symm
  · exact hx (congrArg Prod.fst ht).symm

/-- The thin circle stays near the lower one. -/
theorem abs_mul_thinHeight_le {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 8) (x : ℝ) :
    |h * thinHeight x| ≤ 1 / 8 := by
  rw [abs_mul, abs_of_pos h0]
  nlinarith [abs_thinHeight_le_one x, abs_nonneg (thinHeight x)]

/-- **A thin region** is the image of a rectangle. -/
theorem proj_mem_thin_component {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 8) {a b : ℝ}
    (hab : ∀ u ∈ Ioo a b, u ≠ 0 ∧ |u| < 2 * π ∧ Real.cos u ≠ 0) {z w : ℂ} (hz : z.re ∈ Ioo a b)
    (hw : w.re ∈ Ioo a b) (hzs : ∃ s ∈ Ioo (0 : ℝ) 1, z.im = s * (h * thinHeight z.re))
    (hws : ∃ s ∈ Ioo (0 : ℝ) 1, w.im = s * (h * thinHeight w.re)) :
    proj w ∈ connectedComponentIn (⋃ i, range (thinTriple h i))ᶜ (proj z) := by
  have hH := abs_mul_thinHeight_le h0 h1
  obtain ⟨s, hs, hzs⟩ := hzs
  obtain ⟨r, hr, hwr⟩ := hws
  have hF : Continuous fun p : ℝ × ℝ =>
      proj ((p.1 : ℂ) + ((p.2 * (h * thinHeight p.1) : ℝ) : ℂ) * I) := by
    have := contDiff_thinHeight.continuous
    exact continuous_proj.comp (by fun_prop)
  refine ((isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    hF.continuousOn).subset_connectedComponentIn ⟨(z.re, s), ⟨hz, hs⟩, ?_⟩ ?_
    ⟨(w.re, r), ⟨hw, hr⟩, ?_⟩
  · show proj ((z.re : ℂ) + ((s * (h * thinHeight z.re) : ℝ) : ℂ) * I) = _
    rw [← hzs, re_add_im]
  · rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    obtain ⟨hu0, hu2, huc⟩ := hab u hu
    have hpi := Real.pi_gt_three
    have hne : h * thinHeight u ≠ 0 := mul_ne_zero h0.ne' fun h' => huc <| by
      rwa [thinHeight, lensHeight_eq_zero_iff, Real.sin_add_pi_div_two] at h'
    have hv0 : |v| < 1 := abs_lt.2 ⟨by linarith [hv.1], hv.2⟩
    have hle : |v * (h * thinHeight u)| ≤ 1 / 8 := by
      rw [abs_mul]
      nlinarith [hH u, abs_nonneg v, abs_nonneg (h * thinHeight u)]
    refine proj_mem_compl_thinTriple ?_ ?_ ?_
    · rw [← Circle.exp_zero]
      exact exp_ne_exp hu0 (by rwa [sub_zero])
    · rw [← Circle.exp_zero]
      exact exp_ne_exp (mul_ne_zero hv.1.ne' hne) (by rw [sub_zero]; linarith)
    · refine exp_ne_exp (fun h' => hv.2.ne (mul_right_cancel₀ hne (h'.trans (one_mul _).symm)))
        ((abs_sub _ _).trans_lt ?_)
      linarith [hH u]
  · show proj ((w.re : ℂ) + ((r * (h * thinHeight w.re) : ℝ) : ℂ) * I) = _
    rw [← hwr, re_add_im]

/-- **The region of the puncture** holds every point off the circles that is in no thin region. -/
theorem proj_pi_mem_component {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 8) {x y : ℝ} (hx0 : x ≠ 0)
    (hx : |x| < 2 * π) (hy0 : y ≠ 0) (hy : y ∈ Ioc (-π) π) (hyH : y ≠ h * thinHeight x)
    (hs : ¬ ∃ s ∈ Ioo (0 : ℝ) 1, y = s * (h * thinHeight x)) :
    proj ((π : ℂ) + (π : ℂ) * I) ∈
      connectedComponentIn (⋃ i, range (thinTriple h i))ᶜ (proj ((x : ℂ) + (y : ℂ) * I)) := by
  have hpi := Real.pi_gt_three
  have hH := abs_mul_thinHeight_le h0 h1
  obtain ⟨hy1, hy2⟩ := hy
  have hx1' : Circle.exp x ≠ 1 := by
    rw [← Circle.exp_zero]
    exact exp_ne_exp hx0 (by rwa [sub_zero])
  have hc : ∀ u : ℝ, Continuous fun t : ℝ => proj ((u : ℂ) + (t : ℂ) * I) := fun u =>
    continuous_proj.comp (by fun_prop)
  -- the vertical segment
  have hv : proj ((x : ℂ) + (π : ℂ) * I) ∈
      connectedComponentIn (⋃ i, range (thinTriple h i))ᶜ (proj ((x : ℂ) + (y : ℂ) * I)) := by
    have hx' := abs_le.1 (hH x)
    rcases lt_or_gt_of_ne hy0 with hlt | hgt
    · have hyH' : y < h * thinHeight x := by
        refine lt_of_le_of_ne (not_lt.1 fun h' => hs ⟨y / (h * thinHeight x), ?_, ?_⟩) hyH
        · have hn : h * thinHeight x < 0 := h'.trans hlt
          exact ⟨div_pos_of_neg_of_neg hlt hn, (div_lt_one_of_neg hn).2 h'⟩
        · rw [div_mul_cancel₀ _ (h'.trans hlt).ne]
      have e1 : proj ((x : ℂ) + (π : ℂ) * I) = proj ((x : ℂ) + ((-π : ℝ) : ℂ) * I) := by
        rw [proj_ofReal_add, proj_ofReal_add]
        congr 1
        rw [show π = -π + 2 * π by ring, Circle.exp_add, Circle.exp_two_pi, mul_one]
        ring_nf
      rw [e1]
      refine (isPreconnected_Icc.image _ (hc x).continuousOn).subset_connectedComponentIn
        ⟨y, right_mem_Icc.2 hy1.le, rfl⟩ ?_ ⟨-π, left_mem_Icc.2 hy1.le, rfl⟩
      rintro _ ⟨t, ht, rfl⟩
      refine proj_mem_compl_thinTriple hx1' ?_ ?_
      · rw [← Circle.exp_zero]
        exact exp_ne_exp (ht.2.trans_lt hlt).ne
          (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      · exact exp_ne_exp (ht.2.trans_lt hyH').ne
          (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    · have hyH' : h * thinHeight x < y := by
        refine lt_of_le_of_ne (not_lt.1 fun h' => hs ⟨y / (h * thinHeight x), ?_, ?_⟩) hyH.symm
        · exact ⟨div_pos hgt (hgt.trans h'), (div_lt_one (hgt.trans h')).2 h'⟩
        · rw [div_mul_cancel₀ _ (hgt.trans h').ne']
      refine (isPreconnected_Icc.image _ (hc x).continuousOn).subset_connectedComponentIn
        ⟨y, left_mem_Icc.2 hy2, rfl⟩ ?_ ⟨π, right_mem_Icc.2 hy2, rfl⟩
      rintro _ ⟨t, ht, rfl⟩
      refine proj_mem_compl_thinTriple hx1' ?_ ?_
      · rw [← Circle.exp_zero]
        exact exp_ne_exp (hgt.trans_le ht.1).ne'
          (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      · exact exp_ne_exp (hyH'.trans_le ht.1).ne'
          (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  -- the horizontal line
  rw [connectedComponentIn_eq hv]
  obtain ⟨x', hx', hxx⟩ : ∃ x' ∈ Ioo 0 (2 * π), Circle.exp x' = Circle.exp x := by
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · exact ⟨x + 2 * π, ⟨by linarith [(abs_lt.1 hx).1], by linarith⟩, by
        rw [Circle.exp_add, Circle.exp_two_pi, mul_one]⟩
    · exact ⟨x, ⟨hgt, (abs_lt.1 hx).2⟩, rfl⟩
  have hF : Continuous fun t : ℝ => proj ((t : ℂ) + (π : ℂ) * I) :=
    continuous_proj.comp (by fun_prop)
  refine (isPreconnected_Ioo.image _ hF.continuousOn).subset_connectedComponentIn
    ⟨x', hx', by
      show proj ((x' : ℂ) + (π : ℂ) * I) = _
      rw [proj_ofReal_add, hxx, proj_ofReal_add]⟩ ?_
    ⟨π, ⟨by linarith, by linarith⟩, rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  have ht' := abs_le.1 (hH t)
  refine proj_mem_compl_thinTriple ?_ ?_ ?_
  · rw [← Circle.exp_zero]
    exact exp_ne_exp ht.1.ne' (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  · rw [← Circle.exp_zero]
    exact exp_ne_exp (by linarith : 0 < π).ne' (abs_lt.2 ⟨by linarith, by linarith⟩)
  · exact exp_ne_exp (by linarith : h * thinHeight t < π).ne'
      (abs_lt.2 ⟨by linarith, by linarith⟩)

/-- The angles under the three thin regions. -/
theorem thin_intervals (u : ℝ) :
    (u ∈ Ioo (-(π / 2)) 0 → u ≠ 0 ∧ |u| < 2 * π ∧ Real.cos u ≠ 0) ∧
    (u ∈ Ioo 0 (π / 2) → u ≠ 0 ∧ |u| < 2 * π ∧ Real.cos u ≠ 0) ∧
    (u ∈ Ioo (π / 2) (3 * π / 2) → u ≠ 0 ∧ |u| < 2 * π ∧ Real.cos u ≠ 0) := by
  have hpi := Real.pi_pos
  refine ⟨fun hu => ⟨hu.2.ne, ?_, ?_⟩, fun hu => ⟨hu.1.ne', ?_, ?_⟩, fun hu => ⟨?_, ?_, ?_⟩⟩
  · exact abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · exact (Real.cos_pos_of_mem_Ioo ⟨hu.1, by linarith [hu.2]⟩).ne'
  · exact abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], hu.2⟩).ne'
  · exact (show 0 < u by linarith [hu.1]).ne'
  · exact abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · exact (Real.cos_neg_of_pi_div_two_lt_of_lt hu.1 (by linarith [hu.2])).ne

/-- **The regions of the torus.**  The region of a point off the three circles meets the disc at the
puncture or holds one of the given points, one over each thin region. -/
theorem exists_mem_thin_component {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 8) {q : Fin 3 → ℂ}
    (hq0 : (q 0).re ∈ Ioo (-(π / 2)) 0) (hq1 : (q 1).re ∈ Ioo 0 (π / 2))
    (hq2 : (q 2).re ∈ Ioo (π / 2) (3 * π / 2))
    (hq : ∀ i, ∃ s ∈ Ioo (0 : ℝ) 1, (q i).im = s * (h * thinHeight (q i).re)) {e : AngleTorus}
    (he : e ∉ ⋃ i, range (thinTriple h i)) :
    (∃ y ∈ (torusCoordinates.coord 0).source,
        y ∈ connectedComponentIn (⋃ i, range (thinTriple h i))ᶜ e) ∨
      ∃ i, proj (q i) ∈ connectedComponentIn (⋃ i, range (thinTriple h i))ᶜ e := by
  have hpi := Real.pi_gt_three
  -- the angles of the point
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ : ∃ x ∈ Ioc (-(π / 2)) (3 * π / 2), Circle.exp x = e.1 := by
    have ha := Complex.neg_pi_lt_arg (e.1 : ℂ)
    have hb := Complex.arg_le_pi (e.1 : ℂ)
    by_cases h : -(π / 2) < (e.1 : ℂ).arg
    · exact ⟨_, ⟨h, by linarith⟩, Circle.exp_arg _⟩
    · refine ⟨(e.1 : ℂ).arg + 2 * π, ⟨by linarith, by linarith⟩, ?_⟩
      rw [Circle.exp_add, Circle.exp_arg, Circle.exp_two_pi, mul_one]
  obtain ⟨y, hy', hy⟩ : ∃ y ∈ Ioc (-π) π, Circle.exp y = e.2 :=
    ⟨_, ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩, Circle.exp_arg _⟩
  obtain rfl : e = proj ((x : ℂ) + (y : ℂ) * I) := by
    rw [proj_ofReal_add, hx, hy]
    rfl
  have hx0 : x ≠ 0 := fun h' => he <| mem_iUnion.2 ⟨2, Circle.exp y, by
    rw [proj_ofReal_add, h', Circle.exp_zero]; rfl⟩
  have hy0 : y ≠ 0 := fun h' => he <| mem_iUnion.2 ⟨0, Circle.exp x, by
    rw [proj_ofReal_add, h', Circle.exp_zero]; rfl⟩
  have hyH : y ≠ h * thinHeight x := fun h' => he <| mem_iUnion.2 ⟨1, Circle.exp x, by
    rw [h', ← thinLower_exp]; rfl⟩
  by_cases hs : ∃ s ∈ Ioo (0 : ℝ) 1, y = s * (h * thinHeight x)
  · right
    have hre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
    have him : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
    have key : ∀ (i : Fin 3) (a b : ℝ), (∀ u ∈ Ioo a b, u ≠ 0 ∧ |u| < 2 * π ∧ Real.cos u ≠ 0) →
        x ∈ Ioo a b → (q i).re ∈ Ioo a b → proj (q i) ∈
          connectedComponentIn (⋃ i, range (thinTriple h i))ᶜ (proj ((x : ℂ) + (y : ℂ) * I)) :=
      fun i a b hab hxab hqab =>
        proj_mem_thin_component h0 h1 hab (by rwa [hre]) hqab (by rwa [hre, him]) (hq i)
    have hcos : Real.cos x ≠ 0 := fun h' => hy0 <| by
      have : thinHeight x = 0 := by
        rwa [thinHeight, lensHeight_eq_zero_iff, Real.sin_add_pi_div_two]
      obtain ⟨s, -, hys⟩ := hs
      rw [hys, this, mul_zero, mul_zero]
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · exact ⟨0, key 0 _ _ (fun u => (thin_intervals u).1) ⟨hx1, hlt⟩ hq0⟩
    · rcases lt_trichotomy x (π / 2) with h' | h' | h'
      · exact ⟨1, key 1 _ _ (fun u => (thin_intervals u).2.1) ⟨hgt, h'⟩ hq1⟩
      · exact absurd (by rw [h', Real.cos_pi_div_two]) hcos
      · have hx3 : x ≠ 3 * π / 2 := fun h3 => hcos <| by
          rw [h3, show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two,
            neg_zero]
        exact ⟨2, key 2 _ _ (fun u => (thin_intervals u).2.2) ⟨h', lt_of_le_of_ne hx2 hx3⟩ hq2⟩
  · exact Or.inl ⟨_, proj_pi_mem_torusCoord_source, proj_pi_mem_component h0 h1 hx0
      (abs_lt.2 ⟨by linarith, by linarith⟩) hy0 hy' hyH hs⟩

/-! ### The regions of the model -/

/-- The circles of the model are the old ones and those of the torus. -/
theorem circleUnion_modelMultiDiagram {n : ℕ} {D : MultiDiagram n}
    {c : BoundaryCoordinates D.Surface 1} (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))
    {δ : Fin n → Circle → AngleTorus} (hδ : IsTorusSystem δ) :
    circleUnion (modelMultiDiagram D c hc hdis hδ) =
      oldMap c '' circleUnion D ∪ newMap c '' ⋃ i, range (δ i) := by
  have h : ∀ i, ⋃ m, range ((modelMultiDiagram D c hc hdis hδ).curve i m) =
      oldMap c '' (⋃ m, range (D.curve i m)) ∪ newMap c '' range (δ i) := fun i => by
    obtain ⟨j, hij⟩ : ∃ j : Fin n, i ≠ j := by
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 D.two_le
      exact (exists_ne i).imp fun _ h => h.symm
    exact iUnion_range_modelCircles (D.pair i j hij) c (D.curve i) (δ i)
  have e : ⋃ i, (oldMap c '' (⋃ m, range (D.curve i m)) ∪ newMap c '' range (δ i)) =
      oldMap c '' circleUnion D ∪ newMap c '' ⋃ i, range (δ i) := by
    rw [iUnion_union_distrib, circleUnion, image_iUnion, image_iUnion]
  exact (iUnion_congr h).trans e

/-- **The marked points of a stabilised multi-diagram meet every region**: given ones outside the
disc, one of the neck and one in each region of the torus that does not meet the disc at the
puncture. -/
theorem exists_mark_mem_model_component {n : ℕ} {D : MultiDiagram n}
    {c : BoundaryCoordinates D.Surface 1} (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))
    {δ : Fin n → Circle → AngleTorus} (hδ : IsTorusSystem δ) {M : Set AngleTorus}
    (hM : ∀ e ∉ ⋃ i, range (δ i),
      (∃ y ∈ (torusCoordinates.coord 0).source, y ∈ connectedComponentIn (⋃ i, range (δ i))ᶜ e) ∨
        ∃ y ∈ M, y ∈ connectedComponentIn (⋃ i, range (δ i))ᶜ e) {B : Set D.Surface}
    (hB : ∀ x ∉ circleUnion D, ∃ b ∈ B, b ∈ connectedComponentIn (circleUnion D)ᶜ x)
    {p : ModelSurface c} (hp : p ∉ circleUnion (modelMultiDiagram D c hc hdis hδ)) :
    ∃ z ∈ modelMarked c B ∪ newMap c '' M,
      z ∈ connectedComponentIn (circleUnion (modelMultiDiagram D c hc hdis hδ))ᶜ p := by
  rw [circleUnion_modelMultiDiagram] at hp ⊢
  refine exists_mark_mem_component c hc ?_
    (hdis.mono_right subset_union_left) (isClosed_iUnion_of_finite hδ.isClosed_range)
    (disjoint_iUnion_right.2 fun i => disjoint_right.2 (forall_mem_range.2 (hδ.notMem i))) hM hB hp
  exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun m =>
    (isCompact_range (D.curve_isSmoothEmbedding i m).isEmbedding.continuous).isClosed

end FurtherProofs.NeckTriangles

end
