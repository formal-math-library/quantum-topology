/-
Charts of the slice with a handle and a map to it from the three-manifold.
-/
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Feet
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Surface

/-!
# Coordinates of the slice with a handle

The three-manifold is mapped to the slice with a handle: away from the two ends of the handle a
point goes to itself, at the height zero, and the punctured neighbourhoods of the two ends go to the
handle.

## Main definitions

* `FurtherProofs.InstantonKnot.Handle.Ball.chart`: the charts round the two ends.
* `FurtherProofs.InstantonKnot.Handle.Ball.point`: the handle in its coordinates.
* `FurtherProofs.InstantonKnot.Handle.Ball.glue`: the map to the slice.

## Main results

* `FurtherProofs.InstantonKnot.Handle.Ball.glue_chart`: the map in the charts round the ends.
* `FurtherProofs.InstantonKnot.Handle.Ball.isLocalDiffeomorphAt_glue_chart`,
  `FurtherProofs.InstantonKnot.Handle.Ball.isLocalDiffeomorphAt_glue`: it is a local
  diffeomorphism outside the two centres.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot.Handle

variable {Y K : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [TopologicalSpace K] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K]

/-- A smooth map with a smooth left inverse is a local diffeomorphism. -/
private theorem isLocalDiffeomorphAt [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ K] {f : Y → K}
    {g : K → Y} {x : Y} (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f y)
    (hg : ContMDiffAt (𝓡 3) (𝓡 3) ∞ g (f x)) (h : ∀ᶠ y in 𝓝 x, g (f y) = y) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    hf (Manifold.bijective_mfderiv_of_leftInverse (hf.self_of_nhds.mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp)) h rfl)

namespace Ball

variable (e : Ball Y) {y : Y} {z : EuclideanSpace ℝ (Fin 3)}

/-- The charts round the two ends of the handle. -/
def chart (s : Bool) (z : EuclideanSpace ℝ (Fin 3)) : Y := e.toPartialEquiv.symm (foot s z)

theorem foot_mem (s : Bool) (z : EuclideanSpace ℝ (Fin 3)) : foot s z ∈ e.target :=
  e.closedBall_subset (mem_closedBall_zero_iff.2 (norm_snd_lt (spread_foot_lt s z)).le)

theorem chart_mem (s : Bool) (z : EuclideanSpace ℝ (Fin 3)) : e.chart s z ∈ e.source :=
  e.map_target (e.foot_mem s z)

theorem toFun_chart (s : Bool) (z : EuclideanSpace ℝ (Fin 3)) : e.toFun (e.chart s z) = foot s z :=
  e.right_inv (e.foot_mem s z)

theorem expand_chart (s : Bool) (z : EuclideanSpace ℝ (Fin 3)) :
    expand (e.toFun (e.chart s z)) = z := by
  rw [toFun_chart, expand_foot]

theorem contMDiff_chart (s : Bool) : ContMDiff (𝓡 3) (𝓡 3) ∞ (e.chart s) := fun z =>
  (e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds (e.foot_mem s z))).comp z
    (contDiff_foot s).contMDiff.contMDiffAt

theorem contMDiffAt_expand (s : Bool) (z : EuclideanSpace ℝ (Fin 3)) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y => expand (e.toFun y)) (e.chart s z) := by
  refine ContMDiffAt.comp (g := expand) _ (ContDiffAt.contMDiffAt ?_)
    (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds (e.chart_mem s z)))
  rw [toFun_chart]
  exact contDiffAt_expand (spread_foot_lt s z)

theorem isLocalDiffeomorph_chart [IsManifold (𝓡 3) ∞ Y] (s : Bool) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e.chart s) := fun z =>
  isLocalDiffeomorphAt (.of_forall (e.contMDiff_chart s)) (e.contMDiffAt_expand s z)
    (.of_forall (e.expand_chart s))

theorem isOpenEmbedding_chart [IsManifold (𝓡 3) ∞ Y] (s : Bool) : IsOpenEmbedding (e.chart s) :=
  (e.isLocalDiffeomorph_chart s).isLocalHomeomorph.isOpenEmbedding_of_injective
    (LeftInverse.injective (g := fun y => expand (e.toFun y)) (e.expand_chart s))

theorem mk_mem_slice {p : ℝ × EuclideanSpace ℝ (Fin 3)} (hp : p ∈ tube) :
    p.2 ∈ e.target ∧ (p.1, e.toPartialEquiv.symm p.2) ∈ e.slice := by
  have h1 : p.2 ∈ e.target := e.closedBall_subset (mem_closedBall_zero_iff.2 (norm_snd_lt hp.2).le)
  refine ⟨h1, mem_slice_iff.2 ((height_of_mem (e.map_target h1)).trans ?_)⟩
  exact (congrArg (fun x => level (p.1, x)) (e.right_inv h1)).trans hp.1

open Classical in
/-- The point of the handle with the given coordinates. -/
def point (z : EuclideanSpace ℝ (Fin 3)) : e.slice :=
  if h : z = 0 then Classical.arbitrary _ else
    ⟨_, (e.mk_mem_slice (invFunOn_mem (image_slide.ge h))).2⟩

theorem point_slide {p : ℝ × EuclideanSpace ℝ (Fin 3)} (hp : p ∈ tube) :
    e.point (slide p) = ⟨_, (e.mk_mem_slice hp).2⟩ := by
  have h1 : slide p ≠ 0 := image_slide.le (mem_image_of_mem _ hp)
  rw [point, dif_neg h1]
  simp only [injOn_slide.leftInvOn_invFunOn hp]

/-- The coordinates of the handle, on the slice. -/
def position (w : e.slice) : EuclideanSpace ℝ (Fin 3) := slide (w.1.1, e.toFun w.1.2)

theorem position_point (hz : z ≠ 0) : e.position (e.point z) = z := by
  obtain ⟨p, hp, rfl⟩ := image_slide.ge hz
  rw [point_slide e hp, position]
  exact congrArg (fun x => slide (p.1, x)) (e.right_inv (e.mk_mem_slice hp).1)

theorem contMDiffOn_point [T2Space Y] [IsManifold (𝓡 3) ∞ Y] :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.point {0}ᶜ := by
  refine contMDiffOn_of_comp_val (ContMDiffOn.congr (f := fun z =>
    ((invFunOn slide tube z).1, e.toPartialEquiv.symm (invFunOn slide tube z).2)) ?_
      fun z hz => congrArg Subtype.val (dif_neg hz))
  exact contDiffOn_invFunOn_slide.fst.contMDiffOn.prodMk (e.contMDiffOn_invFun.comp
    contDiffOn_invFunOn_slide.snd.contMDiffOn fun z hz =>
      (e.mk_mem_slice (invFunOn_mem (image_slide.ge hz))).1)

theorem contMDiffAt_position_point [T2Space Y] [IsManifold (𝓡 3) ∞ Y] (hz : z ≠ 0) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ e.position (e.point z) := by
  obtain ⟨p, hp, rfl⟩ := image_slide.ge hz
  have h1 := (e.mk_mem_slice hp).1
  have h2 : e.toFun (e.toPartialEquiv.symm p.2) = p.2 := e.right_inv h1
  rw [point_slide e hp]
  refine ContMDiffAt.comp (g := slide) (f := fun w : e.slice => (w.1.1, e.toFun w.1.2)) _
    (ContDiffAt.contMDiffAt ?_) ((contMDiffAt_prodMk (e.map_target h1)).comp _
      (e.contMDiff_val _))
  simp only [h2]
  exact contDiffAt_slide ((by norm_num : (0 : ℝ) < 1 / 8).trans_le (le_spread hp.1)) hp.2

open Classical in
/-- The slice as the manifold with the two balls removed. -/
def glue (y : Y) : e.slice :=
  if h : (0, y) ∈ e.slice then ⟨(0, y), h⟩ else e.point (slide (0, e.toFun y))

theorem glue_chart (s : Bool) (hz : z ≠ 0) : e.glue (e.chart s z) = e.point (swap s z) := by
  rw [← slide_foot s hz, glue]
  split_ifs with h
  · have h1 := (height_of_mem (z := (0, e.chart s z)) (e.chart_mem s z)).symm.trans
      (mem_slice_iff.1 h)
    rw [toFun_chart] at h1
    exact (e.point_slide (p := (0, foot s z)) ⟨h1, spread_foot_lt s z⟩).symm
  · rw [toFun_chart]

theorem mem_slice (h : y ∉ ⋃ s, e.chart s '' ball 0 2) : (0, y) ∈ e.slice := by
  by_cases hy : y ∈ e.source
  · refine mem_slice_iff.2 ((height_of_mem hy).trans (level_eq_zero_of_le rfl (not_lt.1 fun h' =>
      h ?_)))
    obtain ⟨s, z, h1⟩ := exists_foot_eq (h'.trans (by norm_num))
    refine mem_iUnion.2 ⟨s, z, mem_ball_zero_iff.2 ?_, ?_⟩
    · rw [← h1, spread_foot, div_lt_iff₀ (by positivity)] at h'
      nlinarith [norm_nonneg z]
    · rw [chart, h1]
      exact e.left_inv hy
  · exact mem_slice_iff.2 ((height_of_notMem hy).trans (ramp_eq_zero_iff.2 rfl))

theorem glue_of_notMem (h : y ∉ ⋃ s, e.chart s '' ball 0 2) : (e.glue y : ℝ × Y) = (0, y) := by
  rw [glue, dif_pos (e.mem_slice h)]

theorem isLocalDiffeomorphAt_glue_chart [T2Space Y] [IsManifold (𝓡 3) ∞ Y] (s : Bool)
    (hz : z ≠ 0) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e.glue (e.chart s z) := by
  have h0 : IsOpen (e.chart s '' {0}ᶜ) :=
    (e.isOpenEmbedding_chart s).isOpenMap _ isOpen_compl_singleton
  have h1 := h0.mem_nhds (mem_image_of_mem _ hz)
  refine isLocalDiffeomorphAt (g := fun w => e.chart s (swap s (e.position w))) ?_ ?_ ?_
  · filter_upwards [h1] with y hy
    refine ContMDiffAt.congr_of_eventuallyEq
      (f := fun y => e.point (swap s (expand (e.toFun y)))) ?_ ?_
    · obtain ⟨z, hz, rfl⟩ := hy
      refine ContMDiffAt.comp (g := fun z => e.point (swap s z)) _ ?_ (e.contMDiffAt_expand s z)
      rw [expand_chart]
      exact (e.contMDiffOn_point.contMDiffAt (isOpen_compl_singleton.mem_nhds
        (swap_ne_zero s hz))).comp z (contDiffAt_swap s hz).contMDiffAt
    · filter_upwards [h0.mem_nhds hy] with y hy
      obtain ⟨z, hz, rfl⟩ := hy
      rw [glue_chart e s hz, expand_chart]
  · rw [glue_chart e s hz]
    refine ContMDiffAt.comp (g := fun z => e.chart s (swap s z)) _ ?_
      (e.contMDiffAt_position_point (swap_ne_zero s hz))
    rw [position_point e (swap_ne_zero s hz)]
    exact (e.contMDiff_chart s).contMDiffAt.comp _
      (contDiffAt_swap s (swap_ne_zero s hz)).contMDiffAt
  · filter_upwards [h1] with y hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [glue_chart e s hz, position_point e (swap_ne_zero s hz), swap_swap]

theorem isLocalDiffeomorphAt_glue [T2Space Y] [IsManifold (𝓡 3) ∞ Y]
    (h : y ∉ ⋃ s, e.chart s '' closedBall 0 2) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e.glue y := by
  have h0 : IsOpen (⋃ s, e.chart s '' closedBall 0 2)ᶜ :=
    (isCompact_iUnion fun s => (isCompact_closedBall 0 2).image
      (e.contMDiff_chart s).continuous).isClosed.isOpen_compl
  have h1 : ∀ y ∈ (⋃ s, e.chart s '' closedBall 0 2)ᶜ, (e.glue y : ℝ × Y) = (0, y) :=
    fun y hy => e.glue_of_notMem fun h => hy (iUnion_mono (fun s =>
      image_mono ball_subset_closedBall) h)
  have h2 := h0.mem_nhds h
  refine isLocalDiffeomorphAt (g := fun w => w.1.2) ?_ (contMDiffAt_snd.comp _ (e.contMDiff_val _))
    (eventually_of_mem h2 fun y hy => congrArg Prod.snd (h1 y hy))
  filter_upwards [h2] with y hy
  exact (contMDiffOn_of_comp_val ((contMDiffOn_const.prodMk contMDiffOn_id).congr h1)).contMDiffAt
    (h0.mem_nhds hy)

end Ball

end FurtherProofs.InstantonKnot.Handle

end
