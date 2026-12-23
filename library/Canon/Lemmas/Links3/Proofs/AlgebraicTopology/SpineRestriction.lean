import Canon.AlgebraicTopology.SimplicialSpace.Segal.Widening.Agreement
import Canon.FusionFieldTheory.Proofs.Components.SpineLifting

/-!
# Restriction of triangles to their short sides is a Segal map

The proofs on fusion categories restrict the triangles of a bisimplicial space of cells to the two
short sides, as a map to the pairs of edges with a common middle vertex.  This is the Segal map
`CategoryTheory.SimplicialObject.segalMap` of length two of the simplicial space of those cells.

## Main results

* `Published3.Links.SpineRestriction.exists_iso_segalTarget_two`: any simplicial object.
* `Published3.Links.SpineRestriction.exists_segalMap_eq_spineRestrict`: the restriction of the
  proofs.
-/

open CategoryTheory Limits Opposite Simplicial SimplexCategory

namespace Published3.Links.SpineRestriction

/-- The paths of length two are the pairs of edges with a common middle vertex, and the Segal map
restricts a triangle to its two short sides. -/
theorem exists_iso_segalTarget_two {C : Type*} [Category* C] [HasLimits C]
    (X : SimplicialObject C) {s t : X _⦋1⦌ ⟶ X _⦋0⦌} (hs : X.δ 1 = s) (ht : X.δ 0 = t)
    (f : X _⦋2⦌ ⟶ pullback t s) (h₀ : f ≫ pullback.fst t s = X.δ 2)
    (h₁ : f ≫ pullback.snd t s = X.δ 0) :
    ∃ φ : X.segalTarget 2 ≅ pullback t s,
      φ.hom ≫ pullback.fst t s = X.spineEdge 2 0 ∧ φ.hom ≫ pullback.snd t s = X.spineEdge 2 1 ∧
        X.segalMap 2 ≫ φ.hom = f := by
  subst hs ht
  let v : Fin 3 → (pullback (X.δ 0) (X.δ 1) ⟶ X _⦋0⦌) :=
    ![pullback.fst _ _ ≫ X.δ 1, pullback.fst _ _ ≫ X.δ 0, pullback.snd _ _ ≫ X.δ 0]
  let e : Fin 2 → (pullback (X.δ 0) (X.δ 1) ⟶ X _⦋1⦌) := ![pullback.fst _ _, pullback.snd _ _]
  have hs : ∀ i, e i ≫ X.δ 1 = v i.castSucc :=
    Fin.forall_fin_two.2 ⟨rfl, pullback.condition.symm⟩
  have ht : ∀ i, e i ≫ X.δ 0 = v i.succ := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  let φ : X.segalTarget 2 ≅ pullback (X.δ 0) (X.δ 1) :=
    { hom := pullback.lift (X.spineEdge 2 0) (X.spineEdge 2 1)
        ((X.spineEdge_δ_zero 2 0).trans (X.spineEdge_δ_one 2 1).symm)
      inv := X.spineLift 2 v e hs ht
      hom_inv_id := by
        have he : ∀ i, pullback.lift (X.spineEdge 2 0) (X.spineEdge 2 1)
            ((X.spineEdge_δ_zero 2 0).trans (X.spineEdge_δ_one 2 1).symm) ≫ e i =
            X.spineEdge 2 i :=
          Fin.forall_fin_two.2 ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
        refine X.segalTarget_hom_ext (fun i => ?_) fun i => ?_
        · rw [Category.assoc, X.spineLift_vertex, Category.id_comp]
          refine Fin.cases ?_ (fun i => ?_) i
          · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.δ 1) (he 0))).trans
              (X.spineEdge_δ_one 2 0)
          · rw [← ht i, ← Category.assoc, he]
            exact X.spineEdge_δ_zero 2 i
        · rw [Category.assoc, X.spineLift_edge, he, Category.id_comp]
      inv_hom_id := pullback.hom_ext
        (by rw [Category.assoc, pullback.lift_fst, X.spineLift_edge, Category.id_comp]; rfl)
        (by rw [Category.assoc, pullback.lift_snd, X.spineLift_edge, Category.id_comp]; rfl) }
  refine ⟨φ, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, pullback.lift_fst, X.segalMap_spineEdge, h₀]
    exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => X.map θ.op) (by decide)
  · rw [Category.assoc, pullback.lift_snd, X.segalMap_spineEdge, h₁]
    exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => X.map θ.op) (by decide)

open CobordismLow CobordismLow.DimensionTwo.DualPart FusionFieldTheory in
/-- **The restriction of triangles to their short sides is the Segal map** of the simplicial space
of cells with second index `0`, for the paths of length two written as the pairs of edges with a
common middle vertex. -/
theorem exists_segalMap_eq_spineRestrict (Z : Local.Diagram 2) (m : ℕ) :
    let X : SimplicialObject SSet.{0} := labelCells Z m ⋙ (evaluation _ _).obj (op ⦋0⦌)
    ∃ φ : X.segalTarget 2 ≅ pullback (endMap Z m 1) (endMap Z m 0),
      φ.hom ≫ pullback.fst _ _ = X.spineEdge 2 0 ∧ φ.hom ≫ pullback.snd _ _ = X.spineEdge 2 1 ∧
        X.segalMap 2 ≫ φ.hom = spineRestrict Z m :=
  exists_iso_segalTarget_two (labelCells Z m ⋙ (evaluation _ _).obj (op ⦋0⦌))
    (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => ((labelCells Z m).map θ.op).app (op ⦋0⦌)) (by decide))
    (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => ((labelCells Z m).map θ.op).app (op ⦋0⦌)) (by decide))
    (spineRestrict Z m) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

end Published3.Links.SpineRestriction
