/-
Relative 2-handlebodies with a total space and collars.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Existence
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Separation
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.StackWall
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.TwoEquivalence
import Canon.Lemmas.TopManifold.Basic

/-!
# Relative 2-handlebodies with collars

A relative 2-handlebody with a total space, with a collar of its ceiling and a collar of its floor
that avoid the 2-handles.  The collars are layers of standard 1-handles.  The total space of a
composite consists of the total spaces of the two parts and of a wall, whose neighbourhood is made
of the collars.

## Main definitions

* `FurtherNotions.RelativeHandlebody.CollaredHandlebody`: the handlebody, its total space and its
  collars.

## Main results

* `FurtherNotions.RelativeHandlebody.CollaredHandlebody.exists_handlebody_eq`: total spaces and collars
  exist.
* `FurtherNotions.RelativeHandlebody.CollaredHandlebody.exists_isWallGluing`: the total space of a
  composite.
-/

open Set Function Topology SingularHomology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- A relative 2-handlebody with a total space and with collars of its ceiling and its floor. -/
structure CollaredHandlebody (s t : ℕ) where
  /-- The relative 2-handlebody. -/
  handlebody : Handlebody s t
  /-- Its total space. -/
  space : Type
  [topologicalSpace : TopologicalSpace space]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 4) space]
  [isManifold : IsManifold (𝓡∂ 4) 1 space]
  isTopologicalManifold : TopManifold.IsTopologicalManifold (2 + 2) space
  /-- The orientation. -/
  orientation : Manifold.Orientation (𝓡∂ 4) space
  /-- The number of 2-handles. -/
  handles : ℕ
  /-- The half tubes along which the 2-handles are attached. -/
  tube : Fin handles → Circle × EuclideanHalfSpace 3 → handlebody.region.Body
  /-- The map of the 1-handles. -/
  toSpace : handlebody.region.Body → space
  /-- The 2-handles. -/
  handle : Fin handles → ℂ × Kirby.UnknotZeroTrace.Disc → space
  isTotalSpace : handlebody.IsTotalSpace orientation tube toSpace handle
  /-- The width of the collars. -/
  width : ℝ
  width_pos : 0 < width
  width_le : width ≤ 1
  ceiling : (layer t (-width) 0).IsBodyEmbedding handlebody.region (raise handlebody.height)
  ceiling_notMem : ∀ x, ceiling.map x ∉ attachingCircles tube
  floor : (layer s 0 width).IsBodyEmbedding handlebody.region (raise 0)
  floor_notMem : ∀ x, floor.map x ∉ attachingCircles tube

namespace CollaredHandlebody

variable {s t u : ℕ}

instance (V : CollaredHandlebody s t) : TopologicalSpace V.space :=
  V.topologicalSpace

instance (V : CollaredHandlebody s t) : ChartedSpace (EuclideanHalfSpace 4) V.space :=
  V.chartedSpace

instance (V : CollaredHandlebody s t) : IsManifold (𝓡∂ 4) 1 V.space :=
  V.isManifold

/-- Every relative 2-handlebody has a total space and collars. -/
theorem exists_handlebody_eq (W : Handlebody s t) :
    ∃ V : CollaredHandlebody s t, V.handlebody = W := by
  obtain ⟨X, _, _, _, _, _, o, n, T, f, h, hX⟩ := W.exists_isTotalSpace
  obtain ⟨ε, hε, hε', c, c', hc, hc'⟩ := hX.exists_collars
  have := hX.secondCountableTopology
  exact ⟨⟨W, X, TopManifold.IsTopologicalManifold.of_chartedSpace (n := 4), o, n, T, f, h, hX, ε,
    hε, hε', c, hc, c', hc'⟩, rfl⟩

/-- The collar of the ceiling in the total space. -/
def ceilingMap (V : CollaredHandlebody s t) : C((layer t (-V.width) 0).Body, V.space) :=
  V.isTotalSpace.isTwoHandleAttachment.collar V.ceiling V.ceiling_notMem

/-- The collar of the floor in the total space. -/
def floorMap (V : CollaredHandlebody s t) : C((layer s 0 V.width).Body, V.space) :=
  V.isTotalSpace.isTwoHandleAttachment.collar V.floor V.floor_notMem

/-- A thinner collar of the ceiling avoids a given compact set. -/
theorem exists_ceilingMap_notMem (V : CollaredHandlebody s t) {K : Set V.space}
    (hK : IsCompact K) : ∃ a < 0, ∃ h : -V.width ≤ a, ∀ x,
      V.ceilingMap (layerMap t h le_rfl x) ∉ K := by
  obtain ⟨ε, hε, H⟩ := V.isTotalSpace.isTwoHandleAttachment.exists_disjoint_range
    V.isTotalSpace.isHalfTubeFamily (z := V.handlebody.height)
    (fun x => (V.handlebody.mem_region_carrier.1 x.2.1).2.ne) hK
  refine ⟨-min V.width ε, neg_neg_iff_pos.2 (lt_min V.width_pos hε), neg_le_neg (min_le_left _ _),
    fun x hx => ?_⟩
  have c := V.ceiling.comp (isBodyEmbedding_layer (t := t) (b := 0)
    (neg_le_neg (min_le_left V.width ε)) le_rfl)
  refine disjoint_left.1 (H t _ 0 (neg_le_neg (min_le_right _ _)) hε.le c).2 hx ⟨x, ?_⟩
  exact congrArg V.toSpace (V.ceiling.comp_map _ x)

/-- **The total space of a composite** consists of those of the two parts and of a wall.  The collar
of the ceiling of the lower part may be replaced by a thinner one. -/
theorem exists_isWallGluing (V : CollaredHandlebody s t) (V' : CollaredHandlebody t u)
    (Z : CollaredHandlebody s u)
    (e : (V.handlebody.stack V'.handlebody).TwoEquivalent Z.handlebody) :
    ∃ (g : C(V.space, Z.space)) (g' : C(V'.space, Z.space)),
      IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ g ∧ V.orientation.Preserves Z.orientation g ∧
      IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ g' ∧ V'.orientation.Preserves Z.orientation g' ∧
      ∀ (a : ℝ) (ha : a < 0) (ha' : -V.width ≤ a), ∃ κ, IsWallGluing g g' κ
        (V.ceilingMap.comp (layerMap t ha' le_rfl)) V'.floorMap
        (layerMap t le_rfl V'.width_pos.le) (layerMap t ha.le le_rfl) := by
  obtain ⟨Y, _, _, _, _, _, oY, k, l, hY⟩ := V.isTotalSpace.exists_stack V'.isTotalSpace
  obtain ⟨F, hF⟩ := e.exists_diffeomorph hY Z.isTotalSpace
  obtain ⟨g, g', h1, h2, h3, h4, G⟩ :=
    V.isTotalSpace.exists_isWallGluing V'.isTotalSpace (hY.comp_diffeomorph F hF)
  refine ⟨g, g', h1, h2, h3, h4, fun a ha ha' => ?_⟩
  have c : (layer t a 0).IsBodyEmbedding V.handlebody.region (raise V.handlebody.height) :=
    V.ceiling.comp (isBodyEmbedding_layer ha' le_rfl)
  have hc : ∀ x, c.map x = V.ceiling.map (layerMap t ha' le_rfl x) :=
    V.ceiling.comp_map (isBodyEmbedding_layer ha' le_rfl)
  have hT : ∀ x, c.map x ∉ attachingCircles V.tube := fun x => hc x ▸ V.ceiling_notMem _
  have h : V.ceilingMap.comp (layerMap t ha' le_rfl) =
      V.isTotalSpace.isTwoHandleAttachment.collar c hT :=
    ContinuousMap.ext fun x => congrArg V.toSpace (hc x).symm
  rw [h]
  exact G a V'.width ha V'.width_pos c hT V'.floor V'.floor_notMem

end CollaredHandlebody

end FurtherNotions.RelativeHandlebody

end
