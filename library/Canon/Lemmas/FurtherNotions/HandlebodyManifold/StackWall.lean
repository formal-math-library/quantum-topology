/-
The wall between the two parts of the total space of a composite.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.CollaredSpace
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Stack
import Canon.Lemmas.SingularHomology.WallGluing

/-!
# The wall in the total space of a composite

The total space of a composite of two relative 2-handlebodies consists of the total spaces of its
parts and of a wall between them.  The wall has a neighbourhood that is a layer of standard handles,
and its two halves are the collar of the ceiling of the lower part and the collar of the floor of
the upper part.

## Main definitions

* `FurtherNotions.RelativeHandlebody.IsTwoHandleAttachment.collar`: a collar as a map to the total
  space.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.IsTotalSpace.exists_isWallGluing`: this description.
-/

open Set Function Topology SingularHomology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- A layer at the height `z` that avoids the attaching circles, as a map to the 4-manifold with
2-handles. -/
def IsTwoHandleAttachment.collar {R : Region} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] {n : ℕ}
    {T : Fin n → Circle × EuclideanHalfSpace 3 → R.Body} {f : R.Body → X}
    {h : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X} (hX : IsTwoHandleAttachment T f h) {t : ℕ}
    {a b z : ℝ} (H : (layer t a b).IsBodyEmbedding R (raise z))
    (hd : ∀ x, H.map x ∉ attachingCircles T) : C((layer t a b).Body, X) :=
  ⟨f ∘ H.map, (hX.isOpenEmbedding_comp H.isLocalDiffeomorph_map H.injective_map hd).continuous⟩

namespace Handlebody

variable {s t u : ℕ} {W : Handlebody s t} {W' : Handlebody t u}
  {X X' Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) 1 X] [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 4) X']
  [IsManifold (𝓡∂ 4) 1 X'] [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 4) Y]
  [IsManifold (𝓡∂ 4) 1 Y] {o : Manifold.Orientation (𝓡∂ 4) X}
  {o' : Manifold.Orientation (𝓡∂ 4) X'} {oY : Manifold.Orientation (𝓡∂ 4) Y} {n n' : ℕ}
  {T : Fin n → Circle × EuclideanHalfSpace 3 → W.region.Body} {f : W.region.Body → X}
  {h : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X}
  {T' : Fin n' → Circle × EuclideanHalfSpace 3 → W'.region.Body} {f' : W'.region.Body → X'}
  {h' : Fin n' → ℂ × Kirby.UnknotZeroTrace.Disc → X'} {k : (W.stack W').region.Body → Y}
  {l : Fin (n + n') → ℂ × Kirby.UnknotZeroTrace.Disc → Y}

/-- **The total space of a composite** consists of the total spaces of its parts and of a wall, for
all collars of the two parts. -/
theorem IsTotalSpace.exists_isWallGluing (hW : W.IsTotalSpace o T f h)
    (hW' : W'.IsTotalSpace o' T' f' h')
    (hY : (W.stack W').IsTotalSpace oY ((W.isUnion_stack W').tubes T T') k l) :
    ∃ (g : C(X, Y)) (g' : C(X', Y)),
      IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ g ∧ o.Preserves oY g ∧
      IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ g' ∧ o'.Preserves oY g' ∧
      ∀ (a b : ℝ) (ha : a < 0) (hb : 0 < b)
        (H : (layer t a 0).IsBodyEmbedding W.region (raise W.height))
        (hH : ∀ x, H.map x ∉ attachingCircles T)
        (H' : (layer t 0 b).IsBodyEmbedding W'.region (raise 0))
        (hH' : ∀ x, H'.map x ∉ attachingCircles T'),
        ∃ κ, IsWallGluing g g' κ (hW.isTwoHandleAttachment.collar H hH)
          (hW'.isTwoHandleAttachment.collar H' hH') (layerMap t le_rfl hb.le)
          (layerMap t ha.le le_rfl) := by
  have U := W.isUnion_stack W'
  have hr : U.rest = W.wall W'.toOneHandlebody := W.compl_range_union_range _
  obtain ⟨g, g', hg, hgi, hgo, hg', hgi', hgo', hgf, hgf', hgg, hc, -⟩ := U.exists_maps hW hW' hY
    (hr.le.trans (W.wall_subset_closure_id _)) (hr.le.trans (W.wall_subset_closure_raise _))
  refine ⟨⟨g, hg.contMDiff.continuous⟩, ⟨g', hg'.contMDiff.continuous⟩, hg, hgo, hg', hgo',
    fun a b ha hb H hH H' hH' => ?_⟩
  have D := OneHandlebody.isBodyEmbedding_wall H H'
  -- the two halves of the neighbourhood and the wall
  have hl : ∀ x, D.map (layerMap t le_rfl hb.le x) = U.body.map (H.map x) := fun x =>
    D.map_map _ U.body H (fun _ => rfl) x
  have hl' : ∀ x, D.map (layerMap t ha.le le_rfl x) = U.body'.map (H'.map x) := fun x =>
    D.map_map _ U.body' H' (fun p => by rw [raise_zero]) x
  have htri : ∀ y, (∃ x, layerMap t le_rfl hb.le x = y) ∨ (∃ x, layerMap t ha.le le_rfl x = y) ∨
      D.map y ∈ U.rest := fun y => by
    obtain ⟨y, rfl⟩ := (layer t a b).surjective_toBody y
    obtain h0 | h0 | h0 := lt_trichotomy (face y 2) 0
    · exact Or.inl (toBody_mem_range_layerMap ⟨y.2.1.1, h0⟩)
    · refine Or.inr (Or.inr (hr.ge ⟨D.mapBack y, ?_, rfl⟩))
      change SignType.sign (face (thicken (raise W.height) y.1) 2 - W.height) = 0
      rw [face_thicken, raise_apply_two, add_sub_cancel_right, h0, sign_zero]
    · exact Or.inr (Or.inl (toBody_mem_range_layerMap ⟨h0, y.2.1.2⟩))
  have hD : ∀ y, D.map y ∉ attachingCircles (U.tubes T T') := fun y hy => by
    obtain ⟨x, hx, e⟩ | ⟨x, hx, e⟩ := attachingCircles_append.le hy
    · obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ | h := htri y
      · exact hH y (U.body.injective_map (e.trans (hl y)) ▸ hx)
      · exact disjoint_left.1 U.disjoint ⟨x, rfl⟩ ⟨H'.map y, (e.trans (hl' y)).symm⟩
      · exact h (Or.inl ⟨x, e⟩)
    · obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ | h := htri y
      · exact disjoint_left.1 U.disjoint ⟨H.map y, (e.trans (hl y)).symm⟩ ⟨x, rfl⟩
      · exact hH' y (U.body'.injective_map (e.trans (hl' y)) ▸ hx)
      · exact h (Or.inr ⟨x, e⟩)
  have hκ := hY.isTwoHandleAttachment.isOpenEmbedding_comp D.isLocalDiffeomorph_map
    D.injective_map hD
  have e : ∀ x, g (f (H.map x)) = k (D.map (layerMap t le_rfl hb.le x)) := fun x =>
    (hgf _ (hH x)).trans (congrArg k (hl x).symm)
  have e' : ∀ x, g' (f' (H'.map x)) = k (D.map (layerMap t ha.le le_rfl x)) := fun x =>
    (hgf' _ (hH' x)).trans (congrArg k (hl' x).symm)
  refine ⟨⟨_, hκ.continuous⟩, hg.isLocalHomeomorph.isOpenEmbedding_of_injective hgi,
    hg'.isLocalHomeomorph.isOpenEmbedding_of_injective hgi', hκ,
    (isOpenEmbedding_layerMap le_rfl hb.le).isEmbedding,
    (isOpenEmbedding_layerMap ha.le le_rfl).isEmbedding, e, e',
    fun x x' h => disjoint_left.1 hgg ⟨x, rfl⟩ ⟨x', h.symm⟩, fun x y h => ?_, fun x y h => ?_,
    eq_univ_of_forall fun y => ?_⟩
  · obtain ⟨p, rfl⟩ | ⟨p, rfl⟩ | h0 := htri y
    · exact ⟨p, hgi ((e p).trans h.symm), rfl⟩
    · exact absurd ⟨_, e' p⟩ (disjoint_left.1 hgg ⟨x, h⟩)
    · exact absurd (Or.inl ⟨x, h⟩) (hc.ge ⟨_, h0, rfl⟩)
  · obtain ⟨p, rfl⟩ | ⟨p, rfl⟩ | h0 := htri y
    · exact absurd ⟨x, h⟩ (disjoint_left.1 hgg ⟨_, e p⟩)
    · exact ⟨p, hgi' ((e' p).trans h.symm), rfl⟩
    · exact absurd (Or.inr ⟨x, h⟩) (hc.ge ⟨_, h0, rfl⟩)
  · by_cases hy : y ∈ range g ∪ range g'
    · exact hy.imp_right Or.inl
    · obtain ⟨w, hw, rfl⟩ := hc.le hy
      obtain ⟨x, hx, rfl⟩ := hr.le hw
      have hx' : face x 2 - W.height = 0 := sign_eq_zero_iff.1 hx
      obtain ⟨y, e⟩ := toBody_mem_range_map D (x := x) (by rwa [hx']) (by rwa [hx'])
      exact Or.inr (Or.inr ⟨y, congrArg k e⟩)

end Handlebody

end FurtherNotions.RelativeHandlebody

end
