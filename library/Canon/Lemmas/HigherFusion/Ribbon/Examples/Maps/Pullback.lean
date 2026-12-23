import Canon.HigherFusion.Ribbon.Picture
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Maps.Pointed
import Mathlib.CategoryTheory.Category.Cat

/-!
# Pullback of pointed maps along tubes

For a pointed space `(X, o)` the maps of a cell are the continuous maps from its box to `X` that
send everything outside the strand region to `o`.  A tube pulls such maps back: the pullback is
`o` outside the set of the tube.  It is continuous, jointly in the map and the point, as tubes are
proper over strand regions, and it is strictly functorial.

## Main definitions

* `HigherFusion.MapsExample.CellMaps X o J`: the maps of a cell.
* `HigherFusion.MapsExample.pullback o f`: pullback along a tube.
* `HigherFusion.MapsExample.values X o`: the fundamental groupoids of the maps, on pictures.
-/

open CategoryTheory Opposite HigherBord Set Topology

noncomputable section

namespace HigherFusion.MapsExample

/-- The box of a cell over its parameters. -/
abbrev Box (J : Cell) : Type := boxFamily J.I

instance (l : ℕ) : LocallyCompactSpace (ExtSimplex l) :=
  (isClosed_eq (by fun_prop) continuous_const).locallyCompactSpace

instance (J : Cell) : LocallyCompactSpace (Box J) :=
  J.isOpen_box.locallyCompactSpace

variable {X : Type} [TopologicalSpace X] (o : X)

/-- The part of the box of a cell outside the strand region. -/
abbrev outside (J : Cell) : Set (Box J) := {x | x.1 ∉ J.tubeSpace}

variable (X) in
/-- The maps of a cell: continuous on the box and `o` outside the strand region. -/
abbrev CellMaps (J : Cell) : Type := PointedMaps (X := X) o (outside J)

variable {o} {J K N : Cell}

open scoped Classical in
/-- The values of a pullback. -/
def pulledValue (f : TubeMap J K) (g : CellMaps X o K) (x : Box J) : X :=
  if h : x.1 ∈ f.U then g.eval ⟨f.toTarget x.1, (f.mapsTo x.1 h).1⟩ else o

/-- On the set of the tube the values are those at the image. -/
theorem pulledValue_of_mem (f : TubeMap J K) (g : CellMaps X o K) {x : Box J} (h : x.1 ∈ f.U) :
    pulledValue f g x = g.eval ⟨f.toTarget x.1, (f.mapsTo x.1 h).1⟩ :=
  dif_pos h

/-- Outside the set of the tube the values are the base point. -/
theorem pulledValue_of_notMem (f : TubeMap J K) (g : CellMaps X o K) {x : Box J}
    (h : x.1 ∉ f.U) : pulledValue f g x = o :=
  dif_neg h

/-- The values of pullbacks are continuous in the map and the point: near a point outside the
set, the image of the tube leaves every compact part of the strand region. -/
theorem continuous_pulledValue (f : TubeMap J K) :
    Continuous fun p : CellMaps X o K × Box J => pulledValue f p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨g, x⟩
  by_cases hx : x.1 ∈ f.U
  · have hS : IsOpen {p : CellMaps X o K × Box J | p.2.1 ∈ f.U} :=
      f.isOpen.preimage (continuous_subtype_val.comp continuous_snd)
    refine ContinuousOn.continuousAt ?_ (hS.mem_nhds hx)
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun p => p.1.1.eval
      ⟨f.toTarget p.1.2.1, (f.mapsTo _ p.2).1⟩) ?_ fun p => (pulledValue_of_mem f p.1.1 p.2).symm
    refine PointedMaps.continuous_eval.comp'
      ((continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk ?_ _))
    exact f.continuousOn_toTarget.comp_continuous
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) fun p => p.2
  · rw [ContinuousAt, pulledValue_of_notMem f g hx]
    intro V hV
    rw [Filter.mem_map]
    obtain ⟨W, hWV, hW, hoW⟩ := mem_nhds_iff.1 hV
    obtain ⟨L, hL, hLx⟩ := exists_compact_mem_nhds x
    obtain ⟨L', hL', hL'c, hmaps⟩ := f.bounded (Subtype.val '' L)
      (Subtype.coe_image_subset _ _) (hL.image continuous_subtype_val)
    let M : Set (Box K) := Subtype.val ⁻¹' L'
    have hM : IsCompact M :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' hL'c
        (hL'.trans_eq Subtype.range_coe.symm)
    let B : Set (Box K) := M ∩ g.eval ⁻¹' Wᶜ
    have hB : IsCompact B := hM.inter_right
      (hW.isClosed_compl.preimage g.1.continuous)
    have hBT : B ⊆ {y : Box K | y.1 ∈ K.tubeSpace} := fun y hy => by
      by_contra hy'
      exact hy.2 ((g.eval_of_mem hy').symm ▸ hoW)
    obtain ⟨C, hC, hBC, hCT⟩ := exists_compact_between hB
      (K.isOpen_tubeSpace.preimage continuous_subtype_val) hBT
    let S : Set (CellMaps X o K) := {h | MapsTo h.1 (M \ interior C) W}
    have hS : IsOpen S := (ContinuousMap.isOpen_setOfPred_mapsTo
      (hM.diff isOpen_interior) hW).preimage continuous_subtype_val
    have hgS : g ∈ S := fun y hy => by
      by_contra hy'
      exact hy.2 (hBC ⟨hy.1, hy'⟩)
    let D : Set (Box J) := {y | y.1 ∈ f.U ∧ y.1 ∈ Subtype.val '' L ∧
      f.toTarget y.1 ∈ Subtype.val '' C}
    have hD : IsClosed D := by
      have h := f.proper (Subtype.val '' L) (Subtype.coe_image_subset _ _)
        (hL.image continuous_subtype_val) (Subtype.val '' C)
        (by rintro _ ⟨y, hy, rfl⟩; exact hCT hy) (hC.image continuous_subtype_val)
      exact h.isClosed.preimage continuous_subtype_val
    filter_upwards [prod_mem_nhds (hS.mem_nhds hgS)
      (Filter.inter_mem hLx (hD.isOpen_compl.mem_nhds fun h => hx h.1))] with p hp
    refine hWV ?_
    by_cases hy : p.2.1 ∈ f.U
    · simp only [pulledValue_of_mem f p.1 hy]
      refine hp.1 ⟨hmaps _ hy ⟨_, hp.2.1, rfl⟩, fun h => hp.2.2 ?_⟩
      exact ⟨hy, ⟨_, hp.2.1, rfl⟩, ⟨_, interior_subset h, rfl⟩⟩
    · simp only [pulledValue_of_notMem f p.1 hy]
      exact hoW

variable (o) in
/-- Pullback along a tube, as a continuous map. -/
def pullback (f : TubeMap J K) : C(CellMaps X o K, CellMaps X o J) :=
  PointedMaps.ofValues ⟨fun p : CellMaps X o K × Box J => pulledValue f p.1 p.2,
    continuous_pulledValue f⟩ fun g _ hx => pulledValue_of_notMem f g fun h => hx (f.subset h)

/-- The values of a pullback. -/
theorem eval_pullback (f : TubeMap J K) (g : CellMaps X o K) (x : Box J) :
    (pullback o f g).eval x = pulledValue f g x :=
  rfl

/-- Pullback along the identity tube does nothing. -/
theorem pullback_id : pullback o (TubeMap.id J) = ContinuousMap.id (CellMaps X o J) := by
  refine ContinuousMap.ext fun g => PointedMaps.ext fun x => ?_
  rw [eval_pullback]
  by_cases hx : x.1 ∈ J.tubeSpace
  · refine (pulledValue_of_mem _ g ((TubeMap.id_U J).symm ▸ hx)).trans (congrArg g.eval ?_)
    exact Subtype.ext (Prod.ext (TubeMap.id_ψ J hx) (ExtSimplex.map_id x.1.2))
  · exact (pulledValue_of_notMem _ g fun h => hx ((TubeMap.id_U J).le h)).trans
      (g.eval_of_mem hx).symm

/-- Pullback along a composite is pulling back twice. -/
theorem pullback_comp (f : TubeMap J K) (g : TubeMap K N) :
    pullback o (f.comp g) = (pullback o f).comp (pullback (X := X) o g) := by
  refine ContinuousMap.ext fun h => PointedMaps.ext fun x => ?_
  change pulledValue (f.comp g) h x = pulledValue f (pullback o g h) x
  by_cases hx : x.1 ∈ (f.comp g).U
  · rw [pulledValue_of_mem _ _ hx, pulledValue_of_mem _ _ hx.1, eval_pullback,
      pulledValue_of_mem _ _ hx.2]
    exact congrArg h.eval (Subtype.ext (Prod.ext (TubeMap.compMap_of_mem f g hx)
      (ExtSimplex.map_comp (f.param : _ → _) (g.param : _ → _) x.1.2)))
  · rw [pulledValue_of_notMem _ _ hx]
    by_cases hx' : x.1 ∈ f.U
    · rw [pulledValue_of_mem _ _ hx', eval_pullback, pulledValue_of_notMem]
      exact fun h' => hx ⟨hx', h'⟩
    · rw [pulledValue_of_notMem _ _ hx']

variable (X o) in
/-- The fundamental groupoids of the maps of cells, pulled back along pictures. -/
def values : PictureCellᵒᵖ ⥤ Cat.{0, 0} where
  obj J := Cat.of (FundamentalGroupoid (CellMaps X o J.unop.cell))
  map f := (FundamentalGroupoid.map (pullback o (Picture.tube f.unop))).toCatHom
  map_id J := Cat.Hom.ext (by
    change FundamentalGroupoid.map (pullback o (TubeMap.id J.unop.cell)) = _
    rw [pullback_id]
    exact FundamentalGroupoid.map_id)
  map_comp f g := Cat.Hom.ext (by
    change FundamentalGroupoid.map
      (pullback o (TubeMap.comp (Picture.tube g.unop) (Picture.tube f.unop))) = _
    rw [pullback_comp]
    exact FundamentalGroupoid.map_comp _ _)

end HigherFusion.MapsExample

end
