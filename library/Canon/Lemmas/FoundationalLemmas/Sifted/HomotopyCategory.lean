import Canon.Lemmas.FoundationalLemmas.Sifted.Contractible
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.CategoryTheory.Limits.Sifted

/-!
# A sifted homotopy category of a simplicial set that is not sifted

`K(ℤ/2, 2)` has one vertex and one edge, so its homotopy category is the point, which is sifted,
while the simplicial set itself is not. So being sifted does not only depend on the homotopy
category.

## Main results

* `FoundationalLemmas.Sifted.isSifted_hoFunctor_twoCocycles`: the homotopy category of
  `K(ℤ/2, 2)` is a sifted category.
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace FoundationalLemmas.Sifted

/-- A category with one object and at most one morphism between any two objects is sifted. -/
theorem isSifted_of_unique (C : Type*) [Category C] [Unique C]
    [∀ x y : C, Subsingleton (x ⟶ y)] : CategoryTheory.IsSifted C := by
  have : ∀ x y : C × C, Subsingleton (x ⟶ y) := fun x y =>
    ⟨fun f g => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  have adj : CategoryTheory.Prod.fst C C ⊣ Functor.diag C :=
    Adjunction.mkOfHomEquiv
      { homEquiv := fun _ _ =>
          { toFun := fun f => (f, eqToHom (Subsingleton.elim _ _))
            invFun := fun g => g.1
            left_inv := fun _ => rfl
            right_inv := fun _ => Subsingleton.elim _ _ }
        homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
        homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }
  have : CategoryTheory.IsSiftedOrEmpty C := Functor.final_of_adjunction adj
  exact ⟨⟩

/-- The homotopy category of the simplicial set of two-cocycles is a sifted category. -/
theorem isSifted_hoFunctor_twoCocycles :
    CategoryTheory.IsSifted (SSet.hoFunctor.obj (twoCocycles : SSet.{0})) := by
  obtain ⟨hv⟩ := nonempty_unique_twoCocycles_vertex
  let X := (SSet.truncation 2).obj (twoCocycles : SSet.{0})
  let : Unique (X.obj (op ⟨⦋0⦌, by decide⟩)) := hv
  have : Subsingleton (X.obj (op ⟨⦋1⦌, by decide⟩)) := subsingleton_edge_twoCocycles
  exact isSifted_of_unique X.HomotopyCategory

end FoundationalLemmas.Sifted
