import Canon.Bridge.Proofs.LinkHomology.Realization
import Canon.Lemmas.Burnside.RealizationSkeleton
import Canon.Lemmas.Links3.Proofs.CellularClasses.Deformation

/-!
# The two filtrations of a realisation

The official filtration of the realisation of a spatial refinement by the weights of the vertices,
and the closed cells of the elements, in terms of the cubes of the realisation of the span data.

## Main results

* `Published3.Links.CellularClasses.realizationMap_mem_cell`: the parts over elements.
* `Published3.Links.CellularClasses.mem_skeleton_of_realizationMap_mem`: the dimension of a stage.
-/

noncomputable section

open CategoryTheory Set HomotopyCoherentDiagram
open Canon.LinkHomology (vertexState)
open Canon.LinkHomology.RealizationCohomology
open scoped unitInterval

namespace Published3.Links.CellularClasses

variable {n k : ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{0}}
  (R : Burnside.SpatialRefinement F k)

/-- The part over the lower vertices lies in the stage of the filtration. -/
theorem realizationMap_mem_skeleton {a : Σ v, (Burnside.toCubeFunctor F).obj v} {m : ℕ}
    (hm : (vertexState a.1).card = m) {w : R.toCubeRefinement.Realization}
    (hw : w ∈ (part R.toCubeRefinement _ (isLower_below a) : Set _)) :
    R.realizationMap w ∈ R.skeleton m := by
  rcases hw with rfl | hw
  · exact Or.inl rfl
  · obtain ⟨q, ⟨⟨⟨v, l, c, x⟩, h⟩, hz⟩, y, rfl⟩ := mem_iUnion₂.1 hw
    exact Or.inr ⟨⟨v⟩, _, Burnside.SpatialRefinement.cellPath (chainOf c), _, _,
      (weight_lt_of_lt (Canon.LinkHomology.CubePlus.vertex_lt_vertex.2 hz)).trans_eq hm, rfl⟩

/-- The part over an element lies in the stage and the closed cell of the element. -/
theorem realizationMap_mem_cell {a : Σ v, (Burnside.toCubeFunctor F).obj v} {m : ℕ}
    (hm : (vertexState a.1).card = m) {w : R.toCubeRefinement.Realization}
    (hw : w ∈ (part R.toCubeRefinement _ (isLower_insert a) : Set _)) :
    R.realizationMap w ∈ R.skeleton m ∪ R.cell ⟨a.1⟩ a.2 := by
  rcases hw with rfl | hw
  · exact Or.inl (Or.inl rfl)
  · obtain ⟨q, ⟨z, rfl | hz⟩, y, rfl⟩ := mem_iUnion₂.1 hw
    · exact Or.inr ⟨_, Burnside.SpatialRefinement.cellPath (chainOf z.1.2.2.1), _, _, rfl⟩
    · exact Or.inl (realizationMap_mem_skeleton R hm (cubeMap_mem_part _ hz y))

/-- A point of a stage of the filtration lies in the skeleton of the dimension of the stage. -/
theorem mem_skeleton_of_realizationMap_mem (hk : 0 < k) {m : ℕ}
    {w : R.toCubeRefinement.Realization} (hw : R.realizationMap w ∈ R.skeleton m) :
    w ∈ skeleton R.toCubeRefinement (k + m) := by
  have hb : R.realizationMap w = R.realization.space.pt →
      w ∈ skeleton R.toCubeRefinement (k + m) := fun h => by
    rw [R.injective_realizationMap (a₂ := base R.toCubeRefinement) h]
    exact basePoint_mem_skeleton _ (by omega)
  obtain h | ⟨v, y, p, t, a, hv, h⟩ := hw
  · exact hb h
  have hred := Hocolim.exists_reduced (Burnside.CubePlus.extend R.diagram)
    (fun c => {a | a = Burnside.CubePlus.Space.base (fun _ => BoxMap.Wedge.base) c ∨
      (Burnside.CubePlus.toVertex c).weight < m}) (fun {x y} p t a ha => by
        obtain rfl | ha := ha
        · exact Or.inl ((Burnside.CubePlus.extend R.diagram).map_base p t)
        · exact Or.inr ((Burnside.Cube.weight_le_of_hom
            ((Burnside.CubePlus.toCube n).map (composePath p))).trans_lt ha)) p t a
  obtain h' | ⟨x', y', p', t', a', hp', -, ha', h', -, ha⟩ := hred
  · exact hb (h.trans h')
  obtain ⟨⟨u, l, c⟩, rfl, hl, hobj, -⟩ := Burnside.SpatialRefinement.exists_chainBelow p' hp'
  obtain ⟨a'', rfl⟩ := (Burnside.SpatialRefinement.bijective_spaceOfPoset (F := F) (k := k) u).2 a'
  have hw : w = Quot.mk _ (.inl ⟨⟨u, l, c⟩, fun j => t' (Fin.cast hl j), a''⟩) := by
    refine R.injective_realizationMap (h.trans (h'.trans ?_))
    exact Burnside.mk_eq_of_objects_eq _ _ _ hobj.symm _ _
      (fun j j' hj => congrArg t' (Fin.ext hj)) _
  rw [hw]
  refine (mem_skeleton_iff _).2 (mk_mem_lowerCells _ c ?_ _ _)
  have hu := (ha (Or.inr hv)).resolve_left ha'
  rcases u with - | u
  · exact absurd rfl ha'
  · exact add_comm k m ▸ Nat.add_lt_add_right ((Chain.length_le c).trans_lt hu) k

end Published3.Links.CellularClasses
