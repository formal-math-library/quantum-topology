import Canon.Other.Proofs.Lemmas.Category.ScalarExtension.Basic
import Canon.Published3.Category.ScalarExtension

/-!
# Extension of the scalars of a linear category

Some proofs extend the scalars of a linear category from a field `k` to an algebra `K` by their own
construction. It is isomorphic to the official one, with the same objects and morphisms.

## Main definition

* `Published3.Links.ScalarExtension.toOfficial`: the functor to the official extension.

## Main result

* `Published3.Links.ScalarExtension.exists_inverse`: it is an isomorphism of `K`-linear categories
  under `C`.
-/

universe w v u

open CategoryTheory

namespace Published3.Links.ScalarExtension

variable (k : Type w) [Field k] (K : Type v) [CommRing K] [Algebra k K] (C : Type u)
  [Category.{v} C] [Preadditive C] [Linear k C]

/-- The functor to the official extension of scalars that keeps the objects and the morphisms. -/
def toOfficial : Canon.ScalarExtension k K C ⥤ ScalarExtension k K C where
  obj X := X.obj
  map f := f

/-- **Extension of scalars.** The functor to the official extension of scalars has a strict inverse,
is linear over `K` and commutes with the functors from `C`. -/
theorem exists_inverse :
    (∃ G : ScalarExtension k K C ⥤ Canon.ScalarExtension k K C,
      toOfficial k K C ⋙ G = 𝟭 _ ∧ G ⋙ toOfficial k K C = 𝟭 _) ∧
    (toOfficial k K C).Linear K ∧
    Canon.ScalarExtension.baseFunctor k K C ⋙ toOfficial k K C =
      ScalarExtension.functor k K C :=
  ⟨⟨{ obj := fun X => ⟨X⟩, map := fun f => f }, rfl, rfl⟩, ⟨fun _ _ => rfl⟩, rfl⟩

end Published3.Links.ScalarExtension
