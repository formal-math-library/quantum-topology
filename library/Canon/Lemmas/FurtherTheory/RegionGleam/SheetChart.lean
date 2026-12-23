/-
Side patches along a cut-open surface.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.CutSurfaceUnique
import Canon.Lemmas.FurtherTheory.RegionGleam.SidePatch

/-!
# Sheet charts

A cut-open surface of a region lies, near each of its points, in the sheet of one side patch,
interior points going to the core and boundary points to the edges.  There the coordinate in the
sheet covers a neighbourhood in the closed sheet.

## Main definitions

* `FurtherTheory.RegionGleam.IsSheetChart`: such patches.
* `FurtherTheory.RegionGleam.sheetParam`: the coordinate in the sheet.

## Main results

* `FurtherTheory.RegionGleam.IsSheetChart.mem_boundary_iff`: the boundary points.
* `FurtherTheory.RegionGleam.IsSheetChart.exists_preimage`: the covering.
* `FurtherTheory.RegionGleam.exists_isSheetChart`: sheet charts centred at every point.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex SpineModel

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E}
  {C : SimplicialComplex ℝ V} {f : V → E} {g : (Fin 4 → ℝ) → E} {κ : Fin 3} {O : Set E} {N : Set V}
  {y z : V}

/-- The side patch `g` has the relatively open part `N` of the surface in its sheet. -/
structure IsSheetChart (ω : W.Orientation 4) (X : Set E) (C : SimplicialComplex ℝ V) (f : V → E)
    (g : (Fin 4 → ℝ) → E) (κ : Fin 3) (O : Set E) (N : Set V) : Prop where
  patch : IsSidePatch ω X g κ O
  subset : N ⊆ C.space
  mem_nhds : ∀ z ∈ N, N ∈ 𝓝[C.space] z
  injOn : InjOn f N
  mem : ∀ z ∈ N, f z ∈ O ∩ X ∧ ∃ u, sideFun κ u = 0 ∧ cubeCoord g (f z) = sheetPoint u

/-- The coordinate in the sheet of a point of the surface. -/
def sheetParam (g : (Fin 4 → ℝ) → E) (f : V → E) (z : V) : ℂ :=
  planeCoord (cubeCoord g (f z))

omit [DecidableEq E] in
/-- The map of a cut-open surface of a region takes values in the polyhedron. -/
theorem map_mem_of_mem_space [DecidableEq V] (h : IsCutSurface X (regionAt X x₀) C f)
    (hy : y ∈ C.space) : f y ∈ X := by
  by_cases hb : y ∈ (C.boundary 2).space
  · exact (h.boundary hb).1
  · exact (connectedComponentIn_subset _ _ (h.interior.mapsTo ⟨hy, hb⟩)).1

omit [DecidableEq E] in
/-- A region lies in the disc points. -/
theorem regionAt_subset : regionAt X x₀ ⊆ discPoints X :=
  connectedComponentIn_subset _ _

omit [DecidableEq E] in
/-- Boundary points of a cut-open surface of a region are the points over other than disc
points. -/
theorem map_mem_discPoints_iff [DecidableEq V] (h : IsCutSurface X (regionAt X x₀) C f)
    (hy : y ∈ C.space) : f y ∈ discPoints X ↔ y ∉ (C.boundary 2).space :=
  ⟨fun hd hb => (h.boundary hb).2 hd, fun hb => regionAt_subset (h.interior.mapsTo ⟨hy, hb⟩)⟩

namespace IsSheetChart

/-- The coordinates of a point of the surface. -/
theorem param_spec (hc : IsSheetChart ω X C f g κ O N) (hz : z ∈ N) :
    cubeCoord g (f z) = sheetPoint (sheetParam g f z) ∧
      g (sheetPoint (sheetParam g f z)) = f z ∧ sideFun κ (sheetParam g f z) = 0 ∧
        ‖sheetPoint (sheetParam g f z)‖ ≤ 1 / 4 := by
  obtain ⟨hOX, u, hu, he⟩ := hc.mem z hz
  have hp : sheetParam g f z = u := by rw [sheetParam, he, planeCoord_sheetPoint]
  obtain ⟨h1, h2, -⟩ := hc.patch.coord_spec ⟨hOX.1, hc.patch.subset hOX.2⟩
  rw [he] at h1 h2
  rw [hp]
  exact ⟨he, h1, hu, h2⟩

/-- The coordinate is continuous. -/
theorem continuousOn_param [DecidableEq V] (hc : IsSheetChart ω X C f g κ O N)
    (h : IsCutSurface X (regionAt X x₀) C f) : ContinuousOn (sheetParam g f) N :=
  continuous_planeCoord.comp_continuousOn (hc.patch.continuousOn_coord.comp
    (h.continuousOn.mono hc.subset) fun z hz =>
      hc.patch.inter_subset_image ⟨(hc.mem z hz).1.1, hc.patch.subset (hc.mem z hz).1.2⟩)

/-- The coordinate is injective. -/
theorem injOn_param (hc : IsSheetChart ω X C f g κ O N) : InjOn (sheetParam g f) N :=
  fun a ha b hb e => hc.injOn ha hb (by rw [← (hc.param_spec ha).2.1, e, (hc.param_spec hb).2.1])

/-- The boundary points are the points over the edges. -/
theorem mem_boundary_iff [DecidableEq V] (hc : IsSheetChart ω X C f g κ O N)
    (h : IsCutSurface X (regionAt X x₀) C f) (hz : z ∈ N) :
    z ∈ (C.boundary 2).space ↔ sheetParam g f z ∉ sheetCore κ := by
  obtain ⟨-, hg, h0, hn⟩ := hc.param_spec hz
  rw [← hc.patch.mem_discPoints_iff h0 (hn.trans_lt (by norm_num))
    (hg.symm ▸ (hc.mem z hz).1.1), hg, map_mem_discPoints_iff h (hc.subset hz), not_not]

/-- A part cut out by an open set is again a sheet chart. -/
theorem mono (hc : IsSheetChart ω X C f g κ O N) {U : Set V} (hU : IsOpen U) :
    IsSheetChart ω X C f g κ O (N ∩ U) where
  patch := hc.patch
  subset := inter_subset_left.trans hc.subset
  mem_nhds z hz := inter_mem (hc.mem_nhds z hz.1) (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz.2))
  injOn := hc.injOn.mono inter_subset_left
  mem z hz := hc.mem z hz.1

/-- Near a point of the sheet every point of the closed sheet comes from the surface. -/
theorem exists_preimage [DecidableEq V] [FiniteDimensional ℝ V]
    (hc : IsSheetChart ω X C f g κ O N) (h : IsCutSurface X (regionAt X x₀) C f) (hz : z ∈ N)
    {U : Set V} (hU : U ∈ 𝓝[C.space] z) :
    ∃ r > 0, ∀ u ∈ ball (sheetParam g f z) r, sideFun κ u = 0 →
      ∃ w ∈ N ∩ U, sheetParam g f w = u := by
  obtain ⟨ρ', hρ', hsub⟩ := mem_nhdsWithin_iff.1 (inter_mem (hc.mem_nhds z hz) hU)
  obtain ⟨ρ, hρ, hρlt⟩ := exists_between hρ'
  set K := closedBall z ρ ∩ C.space
  have hK : K ⊆ N ∩ U := fun w hw => hsub ⟨closedBall_subset_ball hρlt hw.1, hw.2⟩
  have hKc : IsCompact K := h.isCompact_space.inter_left isClosed_closedBall
  have hp := hc.continuousOn_param h
  have hS : IsClosed (sheetParam g f '' K) :=
    (hKc.image_of_continuousOn (hp.mono fun w hw => (hK hw).1)).isClosed
  -- the radius
  have hrim : IsClosed (sheetParam g f '' (K \ ball z ρ)) :=
    ((hKc.diff isOpen_ball).image_of_continuousOn (hp.mono fun w hw => (hK hw.1).1)).isClosed
  have hzrim : sheetParam g f z ∉ sheetParam g f '' (K \ ball z ρ) := by
    rintro ⟨w, hw, e⟩
    exact hw.2 (hc.injOn_param (hK hw.1).1 hz e ▸ mem_ball_self hρ)
  obtain ⟨-, hgz, h0z, hnz⟩ := hc.param_spec hz
  have hcont : ContinuousAt (g ∘ sheetPoint) (sheetParam g f z) := by
    refine ContinuousAt.comp (hc.patch.isPositive.1.continuousOn.continuousAt ?_)
      continuous_sheetPoint.continuousAt
    rw [← closedBall_zero_one_eq]
    exact closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 (hnz.trans_lt (by norm_num)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hrim.isOpen_compl.mem_nhds hzrim)
    (inter_mem (hcont.preimage_mem_nhds (hc.patch.isOpen.mem_nhds
      (show (g ∘ sheetPoint) (sheetParam g f z) ∈ O by
        rw [Function.comp_apply, hgz]; exact (hc.mem z hz).1.1)))
      ((continuous_sheetPoint.isOpen_preimage _ isOpen_ball).mem_nhds
        (show sheetPoint (sheetParam g f z) ∈ ball 0 1 from
          mem_ball_zero_iff.2 (hnz.trans_lt (by norm_num))))))
  refine ⟨r, hr, ?_⟩
  set U₀ := ball (sheetParam g f z) r ∩ sheetCore κ
  have hU₀ : IsOpen U₀ := isOpen_ball.inter (isOpen_sheetCore κ)
  have hA : IsOpen (U₀ ∩ sheetParam g f '' K) := by
    rw [isOpen_iff_mem_nhds]
    rintro u ⟨hu, w, hw, rfl⟩
    have hwball : w ∈ ball z ρ := by
      by_contra hn
      exact (hball hu.1).1 ⟨w, ⟨hw, hn⟩, rfl⟩
    have hwB : w ∉ (C.boundary 2).space := fun hb =>
      (hc.mem_boundary_iff h (hK hw).1).1 hb hu.2
    have hwD := h.interior.mapsTo ⟨hw.2, hwB⟩
    have hout : f w ∉ f '' (C.space \ ball z ρ) := by
      rintro ⟨w', hw', e⟩
      exact hw'.2 (h.interior.injOn ⟨hw'.1, h.notMem_boundary regionAt_subset (e ▸ hwD)⟩
        ⟨hw.2, hwB⟩ e ▸ hwball)
    have hclosed : IsClosed (f '' (C.space \ ball z ρ)) :=
      ((h.isCompact_space.diff isOpen_ball).image_of_continuousOn
        (h.continuousOn.mono sdiff_subset)).isClosed
    have hn : f '' K ∈ 𝓝[X] f w := by
      filter_upwards [regionAt_mem_nhdsWithin hwD,
        mem_nhdsWithin_of_mem_nhds (hclosed.isOpen_compl.mem_nhds hout)] with e he he'
      obtain ⟨w', hw', rfl⟩ := h.interior.surjOn he
      have : w' ∈ ball z ρ := by
        by_contra hne
        exact he' ⟨w', ⟨hw'.1, hne⟩, rfl⟩
      exact ⟨w', ⟨ball_subset_closedBall this, hw'.1⟩, rfl⟩
    have hX : ∀ u ∈ U₀, g (sheetPoint u) ∈ X := fun u hu => by
      have h1 := hc.patch.graphPoint_mem (σ := 1) abs_one (u := u)
      rw [IsSidePatch.graphPoint_eq_sheetPoint (sideFun_eq_zero_of_mem_sheetCore hu.2)] at h1
      exact h1 (closedBall_zero_one_eq ▸ ball_subset_closedBall (hball hu.1).2.2)
    have hg : g (sheetPoint (sheetParam g f w)) = f w := (hc.param_spec (hK hw).1).2.1
    have hgc : ContinuousAt (g ∘ sheetPoint) (sheetParam g f w) :=
      (hc.patch.isPositive.1.continuousOn.continuousAt (closedBall_zero_one_eq ▸
        closedBall_mem_nhds_of_mem (hball hu.1).2.2)).comp continuous_sheetPoint.continuousAt
    have hev : ∀ᶠ u in 𝓝 (sheetParam g f w), g (sheetPoint u) ∈ f '' K := by
      refine (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩ : Tendsto (g ∘ sheetPoint) _ (𝓝[X] f w))
        |>.eventually_mem hn
      · simpa only [Function.comp_apply, hg] using hgc.tendsto
      · exact (hU₀.eventually_mem hu).mono hX
    filter_upwards [hU₀.mem_nhds hu, hev] with u' hu' ⟨w', hw', he⟩
    refine ⟨hu', w', hw', ?_⟩
    rw [sheetParam, he, hc.patch.coord_apply
      (closedBall_zero_one_eq ▸ ball_subset_closedBall (hball hu'.1).2.2), planeCoord_sheetPoint]
  have hne : (U₀ ∩ (U₀ ∩ sheetParam g f '' K)).Nonempty := by
    have hcl := h.subset_closure_interior (hc.subset hz)
    rw [mem_closure_iff_nhdsWithin_neBot] at hcl
    have h1 : ∀ᶠ w in 𝓝[C.space \ (C.boundary 2).space] z,
        sheetParam g f w ∈ ball (sheetParam g f z) r :=
      ((hp z hz).mono_of_mem_nhdsWithin (nhdsWithin_mono z sdiff_subset (hc.mem_nhds z hz)))
        |>.eventually_mem (ball_mem_nhds _ hr)
    obtain ⟨w, hw, hwb, hwI⟩ := (h1.and ((eventually_nhdsWithin_of_eventually_nhds
      (closedBall_mem_nhds z hρ)).and eventually_mem_nhdsWithin)).exists
    have hwK : w ∈ K := ⟨hwb, hwI.1⟩
    have hu : sheetParam g f w ∈ U₀ :=
      ⟨hw, not_not.1 fun hn => hwI.2 ((hc.mem_boundary_iff h (hK hwK).1).2 hn)⟩
    exact ⟨_, hu, hu, w, hwK, rfl⟩
  have hsubA : U₀ ⊆ U₀ ∩ sheetParam g f '' K :=
    (((convex_ball _ r).inter (convex_sheetCore κ)).isPreconnected).subset_of_closure_inter_subset
      hA hne fun u hu => ⟨hu.2,
        closure_minimal inter_subset_right hS hu.1⟩
  intro u hu hu0
  suffices u ∈ sheetParam g f '' K by
    obtain ⟨w, hw, rfl⟩ := this
    exact ⟨w, hK hw, rfl⟩
  have hlim : Tendsto (fun t : ℝ => u + (⟨t, t⟩ : ℂ)) (𝓝[>] 0) (𝓝 u) := by
    refine (Continuous.tendsto' (continuous_const.add
      ((Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_id)).congr
        fun t => by apply Complex.ext <;> simp)) 0 u ?_).mono_left nhdsWithin_le_nhds
    apply Complex.ext <;> simp
  refine hS.mem_of_tendsto hlim ?_
  filter_upwards [hlim.eventually_mem (isOpen_ball.mem_nhds hu), self_mem_nhdsWithin] with t ht ht0
  exact (hsubA ⟨ht, add_diagonal_mem_sheetCore hu0 ht0⟩).2

end IsSheetChart

/-- At every point of a cut-open surface of a region a sheet chart is centred. -/
theorem exists_isSheetChart [DecidableEq V] (ω : W.Orientation 4)
    (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X W.space) (h : IsCutSurface X (regionAt X x₀) C f)
    (hy : y ∈ C.space) :
    ∃ g κ O N, IsSheetChart ω X C f g κ O N ∧ y ∈ N ∧ g 0 = f y ∧
      (κ = 0 ↔ y ∉ (C.boundary 2).space) := by
  have hfy := map_mem_of_mem_space h hy
  obtain ⟨κ, n, g, O, hO, hyO, hg, hcov⟩ := exists_sidePatches ω hW hX hfy
  obtain ⟨i₀, -, -, -⟩ := hcov (f y) ⟨hyO, hfy⟩
  have h0 : ∀ i, cubeCoord (g i) (f y) = 0 := fun i => by
    rw [← (hg i).2, (hg i).1.coord_apply (by simp)]
  have hsheet0 : sheetPoint 0 = 0 := by ext j; fin_cases j <;> simp [sheetPoint]
  have hsf0 : sideFun κ 0 = 0 := by fin_cases κ <;> simp [sideFun]
  have hκ : κ = 0 ↔ y ∉ (C.boundary 2).space := by
    rw [← map_mem_discPoints_iff h hy, ← (hg i₀).2, ← hsheet0,
      (hg i₀).1.mem_discPoints_iff hsf0 (by simp [hsheet0])
        (by rw [hsheet0, (hg i₀).2]; exact hyO)]
    fin_cases κ <;> simp [sheetCore]
  obtain ⟨N₀, hN₀, hinj⟩ := h.immersive y hy
  obtain ⟨U', hU', hyU', hsub'⟩ := mem_nhdsWithin.1
    (inter_mem hN₀ ((h.continuousOn y hy).preimage_mem_nhdsWithin (hO.mem_nhds hyO)))
  have build : ∀ (i : Fin n) (U : Set V), IsOpen U → y ∈ U → U ⊆ U' →
      (∀ z ∈ U ∩ C.space, ∃ u, sideFun κ u = 0 ∧ cubeCoord (g i) (f z) = sheetPoint u) →
      ∃ g κ O N, IsSheetChart ω X C f g κ O N ∧ y ∈ N ∧ g 0 = f y ∧
        (κ = 0 ↔ y ∉ (C.boundary 2).space) := fun i U hU hyU hUU hz =>
    ⟨g i, κ, O, U ∩ C.space, ⟨(hg i).1, inter_subset_right,
      fun z hz' => inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz'.1)) self_mem_nhdsWithin,
      fun a ha b hb => hinj (hsub' ⟨hUU ha.1, ha.2⟩).1 (hsub' ⟨hUU hb.1, hb.2⟩).1,
      fun z hz' => ⟨⟨(hsub' ⟨hUU hz'.1, hz'.2⟩).2, map_mem_of_mem_space h hz'.2⟩, hz z hz'⟩⟩,
      ⟨hyU, hy⟩, (hg i).2, hκ⟩
  -- the closed sheet in the coordinates
  let S : Set (Fin 4 → ℝ) := {q | q 2 = 0 ∧ q 3 = 0 ∧ sideFun κ (planeCoord q) = 0}
  have hS : ∀ q : Fin 4 → ℝ, q ∈ S ↔ ∃ u, sideFun κ u = 0 ∧ q = sheetPoint u := fun q =>
    ⟨fun ⟨a, b, c⟩ => ⟨planeCoord q, c, funext fun j => by
      fin_cases j <;> simp [sheetPoint, planeCoord, a, b]⟩,
      fun ⟨u, hu, e⟩ => by subst e; exact ⟨rfl, rfl, hu⟩⟩
  have hSc : IsClosed S :=
    (isClosed_eq (continuous_apply (2 : Fin 4)) continuous_const).inter
      ((isClosed_eq (continuous_apply (3 : Fin 4)) continuous_const).inter
        (isClosed_eq ((continuous_sideFun κ).comp continuous_planeCoord) continuous_const))
  have himg : ∀ i z, z ∈ U' ∩ C.space → f z ∈ g i '' Icc (-1) 1 := fun i z hz =>
    (hg i).1.inter_subset_image ⟨(hsub' hz).2, (hg i).1.subset (map_mem_of_mem_space h hz.2)⟩
  have hcoord : ∀ i, ContinuousOn (fun z => cubeCoord (g i) (f z)) (U' ∩ C.space) := fun i =>
    (hg i).1.continuousOn_coord.comp (h.continuousOn.mono inter_subset_right) (himg i)
  by_cases hb : y ∈ (C.boundary 2).space
  · obtain ⟨U, hU, hyU, hUU, hI⟩ :=
      exists_nhds_isPreconnected_interior h.manifold hb (hU'.mem_nhds hyU')
    set I := (C.space \ (C.boundary 2).space) ∩ U
    have : PreconnectedSpace I := Subtype.preconnectedSpace hI
    have hclI : ∀ z ∈ U ∩ C.space, z ∈ closure I := fun z hz =>
      hU.closure_inter ⟨h.subset_closure_interior hz.2, hz.1⟩
    obtain ⟨z₁, hz₁⟩ := closure_nonempty_iff.1 ⟨y, hclI y ⟨hyU, hy⟩⟩
    have hfz : ∀ z ∈ I, f z ∈ O ∩ X := fun z hz =>
      ⟨(hsub' ⟨hUU hz.2, hz.1.1⟩).2, map_mem_of_mem_space h hz.1.1⟩
    obtain ⟨i, hi⟩ := hcov _ (hfz z₁ hz₁)
    have hc : ContinuousOn (fun z => cubeCoord (g i) (f z)) I :=
      (hcoord i).mono fun z hz => ⟨hUU hz.2, hz.1.1⟩
    have hcl : IsClopen {z : I | cubeCoord (g i) (f z) ∈ S} := by
      refine ⟨hSc.preimage (continuousOn_iff_continuous_domRestrict.1 hc),
        isOpen_iff_mem_nhds.2 ?_⟩
      rintro ⟨z, hz⟩ hzS
      obtain ⟨u, hu, hzu⟩ := (hS _).1 hzS
      obtain ⟨hg1, hg2, -⟩ := (hg i).1.coord_spec ⟨(hfz z hz).1, (hg i).1.subset (hfz z hz).2⟩
      rw [hzu] at hg1 hg2
      have hcore : u ∈ sheetCore κ := by
        rw [← (hg i).1.mem_discPoints_iff hu (hg2.trans_lt (by norm_num))
          (hg1.symm ▸ (hfz z hz).1), hg1]
        exact (map_mem_discPoints_iff h hz.1.1).2 hz.1.2
      have hev := ((continuousOn_iff_continuous_domRestrict.1 hc).tendsto
        ⟨z, hz⟩).eventually (hzu.symm ▸ eventually_eq_zero_of_mem_sheetCore hcore :
          ∀ᶠ q in 𝓝 (cubeCoord (g i) (f z)),
            planeCoord q ∈ sheetCore κ ∧ (spacePart q ∈ sideModel κ → q 2 = 0))
      refine hev.mono fun w hw => ?_
      obtain ⟨he, -, hqc⟩ :=
        (hg i).1.coord_spec ⟨(hfz w w.2).1, (hg i).1.subset (hfz w w.2).2⟩
      obtain ⟨h3, hm⟩ := ((hg i).1.mem_iff _ hqc).1 (he.symm ▸ (hfz w w.2).2)
      exact ⟨hw.2 hm, h3, sideFun_eq_zero_of_mem_sheetCore hw.1⟩
    have hall := hcl.eq_univ ⟨⟨z₁, hz₁⟩, (hS _).2 hi⟩
    refine build i U hU hyU hUU fun z hz => (hS _).1 ?_
    have hcw : ContinuousWithinAt (fun z => cubeCoord (g i) (f z)) I z :=
      ((hcoord i) z ⟨hUU hz.1, hz.2⟩).mono fun w hw => ⟨hUU hw.2, hw.1.1⟩
    exact (hcw.mem_closure (t := S) (hclI z hz) fun w hw => by
      have : (⟨w, hw⟩ : I) ∈ {z : I | cubeCoord (g i) (f z) ∈ S} := hall ▸ mem_univ _
      exact this) |> fun hm => hSc.closure_subset hm
  · obtain rfl := hκ.2 hb
    refine build i₀ U' hU' hyU' subset_rfl fun z hz => (hS _).1 ?_
    obtain ⟨he, -, hqc⟩ := (hg i₀).1.coord_spec
      ⟨(hsub' hz).2, (hg i₀).1.subset (map_mem_of_mem_space h hz.2)⟩
    obtain ⟨h3, hm⟩ := ((hg i₀).1.mem_iff _ hqc).1 (he.symm ▸ map_mem_of_mem_space h hz.2)
    exact ⟨mem_sideModel_zero.1 hm, h3, by simp [sideFun]⟩

end FurtherTheory.RegionGleam

end
