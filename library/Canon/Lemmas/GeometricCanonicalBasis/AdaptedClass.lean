import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes

/-!
# Acyclic resolutions compute the cohomology of right derived functors

Let `F` be a left exact functor between abelian categories. Complexes with terms in a class that is
adapted to `F`, `F.IsAcyclicClass P`, compute the right derived functor of `F`. We state this for
cohomology, naturally in the complex.

## Main results

* `homologyToRightDerived`: the morphism from the cohomology of `F K` to the cohomology of the right
  derived functor of `F` at a bounded below complex `K`.
* `isIso_homologyToRightDerived_app`: it is an isomorphism if the terms of `K` are in an adapted
  class.
-/

open CategoryTheory Limits DerivedCategory

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [HasDerivedCategory C]
  [HasDerivedCategory D] [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

/-- The morphism from the cohomology of `F K` to the cohomology of the right derived functor of `F`
at a bounded below complex `K`. -/
noncomputable def homologyToRightDerived (n : ℤ) :
    CochainComplex.Plus.ι C ⋙ F.mapHomologicalComplex (.up ℤ) ⋙
        HomologicalComplex.homologyFunctor D (.up ℤ) n ⟶
      Plus.Q ⋙ F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D n :=
  Functor.whiskerLeft (CochainComplex.Plus.ι C ⋙ F.mapHomologicalComplex (.up ℤ))
    ((homologyFunctorFactors D n).inv ≫
      Functor.whiskerRight (quotientCompQhIso D).inv (homologyFunctor D n)) ≫
    Functor.whiskerLeft (HomotopyCategory.Plus.quotient C)
      (Functor.whiskerRight F.rightDerivedFunctorPlusUnit (Plus.homologyFunctor D n))

variable {F}

/-- The cohomology of the right derived functor of `F` at a bounded below complex `K` with terms in
an adapted class is the cohomology of `F K`. -/
theorem isIso_homologyToRightDerived_app [PreservesFiniteLimits F] {P : ObjectProperty C}
    (h : F.IsAcyclicClass P) {K : CochainComplex.Plus C} (hK : ∀ i, P (K.obj.X i)) (n : ℤ) :
    IsIso ((homologyToRightDerived F n).app K) := by
  have := h.isIso_rightDerivedFunctorPlusUnit_app K hK
  exact IsIso.comp_isIso' (inferInstanceAs (IsIso (((homologyFunctorFactors D n).inv ≫
    Functor.whiskerRight (quotientCompQhIso D).inv (homologyFunctor D n)).app _)))
      (inferInstanceAs (IsIso ((Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlusUnit.app
        ((HomotopyCategory.Plus.quotient C).obj K)))))

end ComparisonTheorems.GeometricCanonicalBasis
