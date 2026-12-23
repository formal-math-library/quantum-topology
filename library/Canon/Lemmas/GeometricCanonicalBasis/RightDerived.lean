import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# Right derived functors on bounded below complexes

The right derived functor of an additive functor between abelian categories is computed by complexes
of injective objects. A left exact functor commutes with the lowest cohomology of a complex.
-/

open CategoryTheory Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- If the first map of a short complex is zero, its homology is the kernel of the second one. -/
noncomputable def homologyIsoKernel (S : ShortComplex C) (hS : S.f = 0) : S.homology ≅ kernel S.g :=
  have := S.isIso_homologyπ hS
  (asIso S.homologyπ).symm ≪≫ S.cyclesIsoKernel

variable (F : C ⥤ D) [F.Additive]

/-- A left exact functor commutes with the homology of a short complex whose first map is zero. -/
noncomputable def homologyMapIso [PreservesFiniteLimits F] (S : ShortComplex C) (hS : S.f = 0) :
    (S.map F).homology ≅ F.obj S.homology :=
  homologyIsoKernel (S.map F) (by rw [ShortComplex.map_f, hS, F.map_zero]; rfl) ≪≫
    (PreservesKernel.iso F S.g).symm ≪≫ F.mapIso (homologyIsoKernel S hS).symm

variable [HasDerivedCategory C] [HasDerivedCategory D]

/-- The cohomology of a bounded below complex, seen in the derived category. -/
noncomputable def homologyPlusIso (K : CochainComplex.Plus C) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor C n).obj (DerivedCategory.Plus.Q.obj K) ≅
      K.obj.homology n :=
  (DerivedCategory.homologyFunctorFactors C n).app K.obj

variable [EnoughInjectives C]

/-- On a bounded below complex of injective objects the right derived functor is given by applying
the functor to the terms of the complex. -/
noncomputable def rightDerivedPlusObjIso (K : CochainComplex.Plus (InjectiveObject C)) :
    F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
      ((InjectiveObject.ι C).mapCochainComplexPlus.obj K)) ≅
    DerivedCategory.Plus.Q.obj
      (F.mapCochainComplexPlus.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj K)) :=
  (asIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj K)))).symm

end ComparisonTheorems.GeometricCanonicalBasis
