import Canon.Lemmas.FusionFieldTheory.FixedPoints.Wedge
import Canon.Published2.PointedSpace.FatWedge

/-!
# Fat wedges of pointed simplicial sets

The fixed points of a fusion field theory are compared by extension problems along the fat wedge of
a pointed simplicial set, a subcomplex of one of its powers. In every dimension its simplices form
the fat wedge of the sets of simplices of the factors, pointed by the degeneracies of the base
vertex.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Published2.Links.PointedSpace

variable {X : SSet.{u}} (x : X _⦋0⦌)

/-- For every simplicial set with a base vertex, every positive number of factors and every
dimension, the simplices of the fat wedge are the points of the fat wedge of the sets of simplices:
the tuples in which not all coordinates differ from the degeneracy of the base vertex. -/
theorem fatWedge_obj (r : ℕ) (n : SimplexCategoryᵒᵖ) :
    (FusionFieldTheory.fatWedge x (r + 1)).obj n =
      Published2.PointedSpace.fatWedge (X := fun _ : Fin (r + 1) => X.obj n)
        (fun _ => X.map (n.unop.const ⦋0⦌ 0).op x) r := by
  ext f
  change (∃ i, X.map (n.unop.const ⦋0⦌ 0).op x = f i) ↔
    {i | f i ≠ X.map (n.unop.const ⦋0⦌ 0).op x}.ncard ≤ r
  constructor
  · rintro ⟨i, hi⟩
    have h : {j | f j ≠ X.map (n.unop.const ⦋0⦌ 0).op x} ⊂ Set.univ :=
      Set.ssubset_univ_iff.2 fun h => Set.eq_univ_iff_forall.1 h i hi.symm
    have := Set.ncard_lt_ncard h
    rw [Set.ncard_univ, Nat.card_fin] at this
    omega
  · intro h
    by_contra! hne
    have h' : {i | f i ≠ X.map (n.unop.const ⦋0⦌ 0).op x} = Set.univ :=
      Set.eq_univ_of_forall fun i => (hne i).symm
    rw [h', Set.ncard_univ, Nat.card_fin] at h
    omega

/-- The fat wedge of no factors is empty, for every simplicial set with a base vertex. -/
theorem fatWedge_zero : FusionFieldTheory.fatWedge x 0 = ⊥ := by
  ext n f
  exact iff_of_false (fun ⟨i, _⟩ => i.elim0) id

end Published2.Links.PointedSpace
