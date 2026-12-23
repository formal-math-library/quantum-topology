import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Complexes glued from an open and a closed class

Let `U` and `K` be classes of objects of an abelian category, for instance the sheaves that are
locally constant on an open subset and zero outside of it, and the sheaves that are locally constant
on its complement and zero outside of that. We consider the bounded complexes whose cohomology is
glued from `U` and `K`, together with a functor, for instance the stalk at a point of the open
subset, that sees `U` and does not see `K`.

## Main definitions

* `Knot.ConormalSheaf.IsGlued U K s P`: the objects with the property `P` are the complexes that are
  glued from `U` and `K`, and `s` is such a functor.
-/

open CategoryTheory Limits DerivedCategory

namespace Knot.ConormalSheaf

/-- The objects with the property `P` are the bounded complexes whose cohomology objects are
extensions of an object of `K` by one of `U`. There are no maps from `U` to `K` in any degree and
none from `K` to `U` in degree zero. The functor `s` vanishes on `K`, and on no nonzero object
of `U`. -/
structure IsGlued {A C : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] [Category* C]
    (U K : ObjectProperty A) (s : A ⥤ C) (P : ObjectProperty (DerivedCategory A)) : Prop where
  prop_iff (F : DerivedCategory A) : P F ↔
    (∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → IsZero ((homologyFunctor A i).obj F)) ∧
      ∀ i, ∃ S : ShortComplex A, S.ShortExact ∧ U S.X₁ ∧ K S.X₃ ∧
        Nonempty (S.X₂ ≅ (homologyFunctor A i).obj F)
  hom_eq_zero {X Y : A} (hX : U X) (hY : K Y) (n : ℤ)
    (f : (singleFunctor A 0).obj X ⟶ ((singleFunctor A 0).obj Y)⟦n⟧) : f = 0
  hom_eq_zero' {X Y : A} (hX : U X) (hY : K Y) (f : Y ⟶ X) : f = 0
  isZero_obj {Y : A} (hY : K Y) : IsZero (s.obj Y)
  isZero_of_obj {X : A} (hX : U X) (h : IsZero (s.obj X)) : IsZero X

end Knot.ConormalSheaf
