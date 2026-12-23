import Canon.Lemmas.GeometricCanonicalBasis.PointSections
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.Plus

/-!
# Endomorphisms of the sheaf of rings in the derived category

The endomorphisms of a sheaf of commutative rings, as a complex of sheaves of modules in degree
zero, are its global sections.
-/

open CategoryTheory Limits Opposite

universe v

namespace ComparisonTheorems.GeometricCanonicalBasis

section

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}}

/-- The endomorphisms of the sheaf of rings are its global sections, if these commute. -/
noncomputable def endUnitEquiv {T : C} (hT : IsTerminal T)
    (h : ∀ a b : R.obj.obj (op T), a * b = b * a) :
    End (SheafOfModules.unit R) ≃+* R.obj.obj (op T) where
  __ := unitHomEquivTerminal hT (SheafOfModules.unit R)
  map_mul' φ ψ := by
    have h' (a : R.obj.obj (op T)) :
        φ.val.app (op T) a = a • φ.val.app (op T) (1 : R.obj.obj (op T)) :=
      (congrArg (φ.val.app (op T)) (mul_one a).symm).trans
        ((φ.val.app (op T)).hom.map_smul a (1 : R.obj.obj (op T)))
    exact (h' (ψ.val.app (op T) (1 : R.obj.obj (op T)))).trans (h _ _)

end

section

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- The morphisms between two objects are the same in the derived category. -/
theorem bijective_singleFunctor_map (X Y : A) : Function.Bijective
    ((DerivedCategory.Plus.singleFunctor A 0).map : (X ⟶ Y) → _) :=
  have e := DerivedCategory.Plus.singleFunctorιIso A 0
  have := Functor.Full.of_comp_faithful_iso e
  have := Functor.Faithful.of_comp_iso e
  ⟨Functor.map_injective _, Functor.map_surjective _⟩

/-- The endomorphisms of an object are the same in the derived category. -/
noncomputable def endSingleEquiv (X : A) :
    End X ≃+* End ((DerivedCategory.Plus.singleFunctor A 0).obj X) :=
  { Equiv.ofBijective _ (bijective_singleFunctor_map X X) with
    map_mul' := fun φ ψ ↦ (DerivedCategory.Plus.singleFunctor A 0).map_comp ψ φ
    map_add' := fun _ _ ↦ (DerivedCategory.Plus.singleFunctor A 0).map_add }

end

end ComparisonTheorems.GeometricCanonicalBasis
