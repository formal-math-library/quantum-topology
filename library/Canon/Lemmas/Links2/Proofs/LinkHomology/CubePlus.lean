/-
The enlarged cube category as a poset is the official category with an extra object.
-/
import Canon.Bridge.Proofs.LinkHomology.Realization

/-!
# The cube category with an extra object: the proofs' poset and the official category

The proofs record the category `2^n_+`, the cube category with one more object, as a poset
`Canon.LinkHomology.CubePlus n` whose morphisms go downwards.  The official one is the category
`Burnside.CubePlus n`.  The two are isomorphic: the functor between them is an equivalence and is
bijective on objects.

## Main results

* `Published2.Links.CubePlus.functor`: the functor from the poset, with morphisms going downwards,
  to the official category.
* `Published2.Links.CubePlus.isEquivalence_functor`, `Published2.Links.CubePlus.bijective_obj`: it
  is an isomorphism of categories.
-/

open CategoryTheory Opposite

namespace Published2.Links.CubePlus

/-- The functor from the poset of the proofs, with a morphism from `b` to `a` when `a ≤ b`, to the
official category `2^n_+`. It sends the vertices of the cube to the vertices with the same
coordinates and the added object to the added object. -/
def functor (n : ℕ) : (Canon.LinkHomology.CubePlus n)ᵒᵖ ⥤ Burnside.CubePlus n where
  obj x := Burnside.CubePlus.ofPoset x.unop
  map f := Burnside.CubePlus.homOfPoset (leOfHom f.unop)

/-- The functor keeps the vertices of the cube. -/
theorem functor_obj_vertex {n : ℕ} (v : Fin n → Bool) :
    (functor n).obj (op (Canon.LinkHomology.CubePlus.vertex v)) = Burnside.CubePlus.vertex ⟨v⟩ :=
  rfl

/-- The functor keeps the added object. -/
theorem functor_obj_star (n : ℕ) :
    (functor n).obj (op Canon.LinkHomology.CubePlus.star) = Burnside.CubePlus.star :=
  rfl

/-- The functor is bijective on objects. -/
theorem bijective_obj (n : ℕ) : Function.Bijective (functor n).obj :=
  Burnside.CubePlus.ofPoset_bijective.comp (equivToOpposite.symm.bijective)

/-- **The enlarged cube categories agree**: for every `n` the functor from the poset of the proofs
to the official category `2^n_+` is an equivalence. As it is bijective on objects, it is an
isomorphism of categories. -/
theorem isEquivalence_functor (n : ℕ) : (functor n).IsEquivalence where
  faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  full := ⟨fun f => ⟨(homOfLE (Burnside.CubePlus.le_of_hom f)).op, Subsingleton.elim _ _⟩⟩
  essSurj := ⟨fun y =>
    have ⟨x, hx⟩ := (bijective_obj n).2 y
    ⟨x, ⟨eqToIso hx⟩⟩⟩

end Published2.Links.CubePlus
