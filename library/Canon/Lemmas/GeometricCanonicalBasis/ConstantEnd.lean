import Canon.Lemmas.GeometricCanonicalBasis.PointFree
import Mathlib.RingTheory.LocalRing.Basic

/-!
# Endomorphisms of the constant sheaf

On a connected scheme the constant sheaf `ℚ̄_ℓ` has a local endomorphism ring, and it is not
isomorphic to any of its proper shifts.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime]

attribute [local instance] HasDerivedCategory.standard

variable {X : Scheme.{u}} [Nonempty X]

/-- The constant sheaf is not isomorphic to one of its proper shifts. -/
theorem eq_zero_of_constant_iso_shift {s : ℤ}
    (e : AdicComplex.constant ℓ X ≅ (AdicComplex.constant ℓ X)⟦s⟧) : s = 0 := by
  by_contra h
  exact not_isZero_unit ((isZero_homology_single _ (by lia)).of_iso ((homologyConstantIso s).symm ≪≫
    (DerivedCategory.Plus.homologyFunctor _ (-s)).mapIso e.symm))

/-- The constant sheaf on a connected scheme has a local endomorphism ring. -/
instance [PreconnectedSpace X] : IsLocalRing (End (AdicComplex.constant ℓ X)) := by
  have : Nontrivial (End (AdicComplex.constant ℓ X)) := ⟨𝟙 _, 0, fun h ↦ not_isZero_unit
    ((Functor.map_isZero (DerivedCategory.Plus.homologyFunctor _ 0)
      ((IsZero.iff_id_eq_zero _).2 h)).of_iso (homologySingleIso _ 0).symm)⟩
  have : (DerivedCategory.Plus.singleFunctor (AdicSheaf ℓ X) 0).Full :=
    .of_comp_faithful_iso (DerivedCategory.Plus.singleFunctorιIso _ 0)
  refine .of_isUnit_or_isUnit_one_sub_self fun f ↦ ?_
  obtain ⟨g, rfl⟩ := (DerivedCategory.Plus.singleFunctor (AdicSheaf ℓ X) 0).map_surjective f
  obtain rfl | hg := eq_or_ne g 0
  · rw [Functor.map_zero]
    exact Or.inr ((sub_zero (1 : End (AdicComplex.constant ℓ X))).symm ▸ isUnit_one)
  · have := isIso_of_ne_zero hg
    exact Or.inl ((isUnit_iff_isIso _).2 inferInstance)

end ComparisonTheorems.GeometricCanonicalBasis
