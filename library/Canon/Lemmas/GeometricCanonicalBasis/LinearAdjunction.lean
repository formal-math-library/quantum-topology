import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Adjunctions between linear categories

The bijections of an adjunction are linear if the left adjoint is a linear functor.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis

open CategoryTheory

variable (k : Type*) [CommRing k] {C D : Type*} [Category* C] [Category* D] [Preadditive C]
  [Preadditive D] [Linear k C] [Linear k D] {F : C ⥤ D} {G : D ⥤ C}

/-- The bijection of an adjunction whose left adjoint is linear, as a linear equivalence. -/
noncomputable def homLinearEquiv (adj : F ⊣ G) [F.Additive] [F.Linear k] (X : C) (Y : D) :
    (F.obj X ⟶ Y) ≃ₗ[k] (X ⟶ G.obj Y) :=
  LinearEquiv.symm
    { (adj.homEquiv X Y).symm with
      map_add' f g := by simp [Adjunction.homEquiv_counit]
      map_smul' r f := by simp [Adjunction.homEquiv_counit] }

end ComparisonTheorems.GeometricCanonicalBasis
