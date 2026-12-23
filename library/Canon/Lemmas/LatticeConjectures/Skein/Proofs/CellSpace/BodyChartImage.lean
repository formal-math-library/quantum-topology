import Canon.Lemmas.LatticeConjectures.Skein.Proofs.CellSpace.BandAgree
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.CellSpace.BodyChartInverse
import Canon.Lemmas.Jordan.Arc

/-!
# The chart of the bodies

The inverse of the map of a cellulated space onto the bodies of a drawing is the chart of a
topological cell system: on the open body of the level `11 / 16` it is an open embedding, it
carries the body inside the loops onto the points whose last two coordinates add up to less than
`innerLevel`, and near the middle of each band it is the model of the middle.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.bodyChart`: the chart.

## Main results

* `LatticeConjectures.Skein.ThickGraph.isOpenEmbedding_bodyChart`: it is an open embedding.
* `LatticeConjectures.Skein.ThickGraph.image_bodyChart`: the images of the bodies.
* `LatticeConjectures.Skein.ThickGraph.exists_core_level`: the core stays below the inner level.
* `LatticeConjectures.Skein.ThickGraph.bodyChart_bandMap`: the middles of the bands.
-/

open CombinatorialMapB Function Set Topology

noncomputable section

namespace LatticeConjectures.Skein.ThickGraph

universe u

variable {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (G : ThickGraph Γ) (L : PlaquetteCurves Γ P) (H : L.LinkSpace → ℝ × ℝ × ℝ)
  [Nonempty L.cellulatedSpace]

/-- The chart of the bodies: the inverse of the map onto them. -/
def bodyChart : ℝ × ℝ × ℝ → L.cellulatedSpace :=
  invFunOn (G.bodyMap L H) {y | L.cellLevel y ≤ 1 / 2}

variable {G L H}

/-- The chart undoes the map. -/
theorem bodyChart_bodyMap (hH : G.IsVertexSurface L H) (hpass : ∀ d, L.HasPassage d)
    {y : L.cellulatedSpace} (hy : L.cellLevel y ≤ 1 / 2) :
    G.bodyChart L H (G.bodyMap L H y) = y :=
  (injOn_bodyMap hH hpass).leftInvOn_invFunOn hy

variable [Finite V] [Finite E]

/-- The map undoes the chart on the closed body of the level `11 / 16`. -/
theorem bodyMap_bodyChart (hH : G.IsVertexSurface L H) (hpass : ∀ d, L.HasPassage d)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ G.closedBodyAt (11 / 16)) :
    L.cellLevel (G.bodyChart L H q) ≤ 1 / 2 ∧ G.bodyMap L H (G.bodyChart L H q) = q := by
  have := Fintype.ofFinite D
  have hex : ∃ y ∈ {y | L.cellLevel y ≤ 1 / 2}, G.bodyMap L H y = q :=
    exists_bodyMap_eq hH (L.mid_ne_zero_of_hasPassage hpass) hq
  exact ⟨invFunOn_mem hex, invFunOn_eq hex⟩

/-- The map fills exactly the closed body of the level `11 / 16`. -/
theorem image_bodyMap (hH : G.IsVertexSurface L H) (hpass : ∀ d, L.HasPassage d) :
    G.bodyMap L H '' {y | L.cellLevel y ≤ 1 / 2} = G.closedBodyAt (11 / 16) := by
  have := Fintype.ofFinite D
  have hmid := L.mid_ne_zero_of_hasPassage hpass
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨y, hy, rfl⟩
    rw [← bodyLevel_half]
    exact (bodyMap_mem_closedBodyAt_iff hH hmid hy ⟨by norm_num [innerLevel], le_rfl⟩).2 hy
  · exact ⟨_, (bodyMap_bodyChart hH hpass hq).1, (bodyMap_bodyChart hH hpass hq).2⟩

/-- **The chart on the bodies**: a point is in the open body of the level of `r` exactly when its
image has a smaller sum, and in the closed one exactly when the sum is at most `r`. -/
theorem cellLevel_bodyChart_iff (hH : G.IsVertexSurface L H) (hpass : ∀ d, L.HasPassage d)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ G.closedBodyAt (11 / 16)) {r : ℝ}
    (hr : r ∈ Icc innerLevel (1 / 2)) :
    (L.cellLevel (G.bodyChart L H q) < r ↔ q ∈ G.bodyAt (bodyLevel r)) ∧
      (L.cellLevel (G.bodyChart L H q) ≤ r ↔ q ∈ G.closedBodyAt (bodyLevel r)) := by
  have := Fintype.ofFinite D
  have hmid := L.mid_ne_zero_of_hasPassage hpass
  obtain ⟨hy, he⟩ := bodyMap_bodyChart hH hpass hq
  constructor
  · rw [← bodyMap_mem_bodyAt_iff hH hmid hy hr, he]
  · rw [← bodyMap_mem_closedBodyAt_iff hH hmid hy hr, he]

omit [Nonempty L.cellulatedSpace] [Finite V] [Finite E] in
/-- The bodies of the levels lie in the closed one of the level `11 / 16`. -/
theorem bodyAt_subset_top {r : ℝ} (hr : r ∈ Icc innerLevel (1 / 2)) :
    G.bodyAt (bodyLevel r) ⊆ G.closedBodyAt (11 / 16) := by
  have hl := bodyLevel_mem hr.2
  exact (G.bodyAt_mono (bodyLevels_subset hl) ⟨by norm_num, by norm_num⟩ hl.2).trans
    (G.bodyAt_subset_closedBodyAt ⟨by norm_num, by norm_num⟩)

/-- **The images of the open bodies.** -/
theorem image_bodyChart (hH : G.IsVertexSurface L H) (hpass : ∀ d, L.HasPassage d) {r : ℝ}
    (hr : r ∈ Icc innerLevel (1 / 2)) :
    G.bodyChart L H '' G.bodyAt (bodyLevel r) = {y | L.cellLevel y < r} := by
  have := Fintype.ofFinite D
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact ((cellLevel_bodyChart_iff hH hpass (bodyAt_subset_top hr hq) hr).1).2 hq
  · have hy' : L.cellLevel y ≤ 1 / 2 := (le_of_lt hy).trans hr.2
    exact ⟨_, (bodyMap_mem_bodyAt_iff hH (L.mid_ne_zero_of_hasPassage hpass) hy' hr).2 hy,
      bodyChart_bodyMap hH hpass hy'⟩

/-- The body inside the loops goes onto the points below the inner level. -/
theorem image_bodyChart_collarBody (hH : G.IsVertexSurface L H)
    (hpass : ∀ d, L.HasPassage d) :
    G.bodyChart L H '' G.collarBody = {y | L.cellLevel y < innerLevel} := by
  rw [← image_bodyChart hH hpass ⟨le_rfl, by norm_num [innerLevel]⟩, bodyLevel_of_le le_rfl]
  rfl

/-- The chart is continuous on the closed body of the level `11 / 16`. -/
theorem continuousOn_bodyChart (hH : G.IsVertexSurface L H) (hpass : ∀ d, L.HasPassage d) :
    ContinuousOn (G.bodyChart L H) (G.closedBodyAt (11 / 16)) := by
  rw [← image_bodyMap hH hpass]
  exact Jordan.continuousOn_invFunOn
    (isClosed_le L.continuous_cellLevel continuous_const).isCompact
    (continuousOn_bodyMap hH) (injOn_bodyMap hH hpass)

/-- **The chart is an open embedding** of the open body of the level `11 / 16`. -/
theorem isOpenEmbedding_bodyChart (hH : G.IsVertexSurface L H)
    (hpass : ∀ d, L.HasPassage d) :
    IsOpenEmbedding ((G.bodyAt (11 / 16)).domRestrict (G.bodyChart L H)) := by
  have hr : (1 / 2 : ℝ) ∈ Icc innerLevel (1 / 2) := ⟨by norm_num [innerLevel], le_rfl⟩
  have hsub : G.bodyAt (11 / 16) ⊆ G.closedBodyAt (11 / 16) :=
    G.bodyAt_subset_closedBodyAt ⟨by norm_num, by norm_num⟩
  set O : Set L.cellulatedSpace := {y | L.cellLevel y < 1 / 2}
  have hO : IsOpen O := isOpen_lt L.continuous_cellLevel continuous_const
  have hmem : ∀ q ∈ G.bodyAt (11 / 16), G.bodyChart L H q ∈ O := fun q hq => by
    refine ((cellLevel_bodyChart_iff hH hpass (hsub hq) hr).1).2 ?_
    rwa [bodyLevel_half]
  have hback : ∀ y ∈ O, G.bodyMap L H y ∈ G.bodyAt (11 / 16) := fun y hy => by
    have := Fintype.ofFinite D
    rw [← bodyLevel_half]
    exact (bodyMap_mem_bodyAt_iff hH (L.mid_ne_zero_of_hasPassage hpass) (le_of_lt hy) hr).2 hy
  let e : G.bodyAt (11 / 16) ≃ₜ O :=
    { toFun := fun q => ⟨G.bodyChart L H q, hmem q q.2⟩
      invFun := fun y => ⟨G.bodyMap L H y, hback y y.2⟩
      left_inv := fun q => Subtype.ext (bodyMap_bodyChart hH hpass (hsub q.2)).2
      right_inv := fun y => Subtype.ext (bodyChart_bodyMap hH hpass (le_of_lt y.2))
      continuous_toFun := Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1
        ((continuousOn_bodyChart hH hpass).mono hsub)) _
      continuous_invFun := Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1
        ((continuousOn_bodyMap hH).mono fun y hy => le_of_lt (show L.cellLevel y < 1 / 2 from hy)))
          _ }
  exact hO.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- **The core stays below the inner level.** -/
theorem exists_core_level (hH : G.IsVertexSurface L H) (hpass : ∀ d, L.HasPassage d) :
    ∃ ρ < innerLevel, ∀ q ∈ G.core, L.cellLevel (G.bodyChart L H q) ≤ ρ := by
  have h₀ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have h₁ : (5 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hcore : G.core ⊆ G.closedBodyAt (1 / 2) :=
    (G.core_subset_bodyAt ⟨by norm_num, by norm_num⟩).trans (G.bodyAt_subset_closedBodyAt h₀)
  have hbody : G.closedBodyAt (1 / 2) ⊆ G.collarBody :=
    G.closedBodyAt_subset_bodyAt h₀ h₁ (by norm_num)
  have htop : G.collarBody ⊆ G.closedBodyAt (11 / 16) := by
    have := bodyAt_subset_top (G := G) (r := innerLevel) ⟨le_rfl, by norm_num [innerLevel]⟩
    rwa [bodyLevel_of_le le_rfl] at this
  rcases (G.closedBodyAt (1 / 2)).eq_empty_or_nonempty with he | hne
  · exact ⟨innerLevel - 1, by linarith, fun q hq => absurd (hcore hq) (he ▸ notMem_empty q)⟩
  obtain ⟨q₀, hq₀, hmax⟩ := (G.isCompact_closedBodyAt h₀).exists_isMaxOn hne
    (L.continuous_cellLevel.comp_continuousOn
      ((continuousOn_bodyChart hH hpass).mono (hbody.trans htop)))
  refine ⟨_, ?_, fun q hq => hmax (hcore hq)⟩
  exact (image_bodyChart_collarBody hH hpass).subset (mem_image_of_mem _ (hbody hq₀))

omit [Finite V] [Finite E] in
/-- **Near the middle of each band the chart is the model of the middle.** -/
theorem bodyChart_bandMap (hH : G.IsVertexSurface L H) (hpass : ∀ d, L.HasPassage d)
    (hmid : ∀ e, ∃ top, L.mid e top ≠ 0) (e : E) {q : ℝ × ℝ × ℝ} (hq : q ∈ middleBox) :
    G.bodyChart L H (G.bandMap e q) = L.bandModel hmid G.tail e q := by
  refine G.eq_bandModel_of_leftInverse hmid (fun f t ht hte => ?_) e hq
  have hs : levelSum t ≤ 1 / 2 := ht.trans (by norm_num [innerLevel])
  conv_rhs => rw [← bodyChart_bodyMap hH hpass (y := L.toCellulatedSpace f t) hs,
    bodyMap_edge hH f hs hte]
  rw [edgeHalfPoint, bodyLevel_of_le ht, loweredPoint_of_le ht]

end LatticeConjectures.Skein.ThickGraph
