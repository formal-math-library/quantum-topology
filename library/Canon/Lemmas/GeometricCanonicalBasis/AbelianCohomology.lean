import Canon.Lemmas.GeometricCanonicalBasis.AdaptedClass
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.AcyclicSheaf
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.AffineCover
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.Derived
import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology

/-!
# Cohomology of abelian sheaves on the pro-étale site

The cohomology groups `H^n(U, K)` of a bounded below complex `K` of abelian sheaves on the pro-étale
site of a scheme form a presheaf in `U`. If the terms of `K` have exact Čech complexes, then
`H^n(U, K)` is the cohomology of the complex of sections `K(U)` for affine `U`.

## Main definitions

* `abelianCohomology`: the presheaf of cohomology groups.
* `toAbelianCohomology`: the map from the cohomology of the sections to the cohomology.

## Main results

* `isIso_toAbelianCohomology_app`: it is an isomorphism over affine objects for complexes of sheaves
  with exact Čech complexes.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- Let `F` be an additive functor and `E` an exact functor. If `F ⋙ E` takes a map of complexes to
a quasi-isomorphism, then `E` takes the map of cohomology that `F` gives to isomorphisms. -/
theorem isIso_map_homologyMap {A B D : Type*} [Category* A] [Category* B] [Category* D] [Abelian A]
    [Abelian B] [Abelian D] (F : A ⥤ B) (E : B ⥤ D) [F.Additive] [E.Additive] [E.PreservesHomology]
    {K L : CochainComplex A ℤ} (φ : K ⟶ L)
    (h : QuasiIso (((F ⋙ E).mapHomologicalComplex _).map φ)) (n : ℤ) :
    IsIso (E.map (HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map φ) n)) := by
  let ψ := (HomologicalComplex.shortComplexFunctor B (.up ℤ) n).map
    ((F.mapHomologicalComplex _).map φ)
  have h₁ : IsIso (ShortComplex.homologyMap (E.mapShortComplex.map ψ)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ n).1 (h.quasiIsoAt n)
  have h₂ := ShortComplex.mapHomologyIso_hom_naturality ψ E
  exact ((Iso.eq_inv_comp _).2 h₂.symm : E.map (ShortComplex.homologyMap ψ) = _) ▸
    IsIso.comp_isIso' (Iso.isIso_inv _) (IsIso.comp_isIso' h₁ (Iso.isIso_hom _))

attribute [local instance] HasDerivedCategory.standard

/-- A bounded below complex of sheaves with exact Čech complexes for the covers in a class `A`
computes the cohomology of the objects in `A`. -/
theorem isIso_homologyToRightDerived_app_app {C : Type (u + 1)} [Category.{u} C] [HasPullbacks C]
    {J : GrothendieckTopology C} {A : ObjectProperty C} [HasSheafify J AddCommGrpCat.{u + 1}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [EnoughInjectives (Sheaf J AddCommGrpCat.{u + 1})] (hA : HasEnoughCovers J A)
    {K : CochainComplex.Plus (Sheaf J AddCommGrpCat.{u + 1})}
    (hK : ∀ i, IsCechAcyclic J A (K.obj.X i).obj) (n : ℤ) {U : C} (hU : A U) :
    IsIso (((homologyToRightDerived (sheafToPresheaf J AddCommGrpCat.{u + 1}) n).app K).app
      (op U)) := by
  obtain ⟨a, ha⟩ := K.property
  obtain ⟨L, hL, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K a
  have : QuasiIso i.hom := hi
  let I := (InjectiveObject.ι (Sheaf J AddCommGrpCat.{u + 1})).mapCochainComplexPlus.obj L
  have hI : ∀ n, Injective (I.obj.X n) := fun n ↦ (L.obj.X n).property
  have : I.obj.IsStrictlyGE a :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ _ _).2 hL
  let E := (evaluation Cᵒᵖ AddCommGrpCat.{u + 1}).obj (op U)
  let η := homologyToRightDerived (sheafToPresheaf J AddCommGrpCat.{u + 1}) n
  have h₁ : IsIso (η.app I) := isIso_homologyToRightDerived_app
    (StatementNotions.WebsterWilliamson.isAcyclicClass_injective _) hI n
  have h₂ := isIso_map_homologyMap (sheafToPresheaf J AddCommGrpCat.{u + 1}) E i.hom
    ((isAcyclicClass_sections hA hU).quasiIso_map i.hom a a hK fun n ↦
      isCechAcyclic_of_injective _) n
  have h₃ : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _) _
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 hi)
  have h₄ := congr_arg E.map (η.naturality i)
  rw [E.map_comp, E.map_comp] at h₄
  have h₅ := E.map_isIso (η.app I)
  have h₆ := ((sheafToPresheaf J AddCommGrpCat.{u + 1}).rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.homologyFunctor _ n ⋙ E).map_isIso (DerivedCategory.Plus.Q.map i)
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ h₆ (IsIso.comp_isIso' h₂ h₅) h₄.symm

variable (X : Scheme.{u}) (n : ℤ)

/-- The cohomology groups `H^n(U, K)` of the objects `U` of the pro-étale site of `X` with
coefficients in a bounded below complex `K` of abelian sheaves. -/
def abelianCohomology :
    DerivedCategory.Plus (Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}) ⥤
      X.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
  (sheafToPresheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}).rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.homologyFunctor _ n

/-- The map from the cohomology of the complex of sections `K(U)` to the cohomology `H^n(U, K)`. -/
def toAbelianCohomology : CochainComplex.Plus.ι _ ⋙
    (sheafToPresheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}).mapHomologicalComplex _ ⋙
      HomologicalComplex.homologyFunctor _ (.up ℤ) n ⟶
    DerivedCategory.Plus.Q ⋙ abelianCohomology X n :=
  homologyToRightDerived _ n

variable {X} {K : CochainComplex.Plus (Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1})}

/-- A bounded below complex of sheaves with exact Čech complexes computes the cohomology of affine
objects. -/
theorem isIso_toAbelianCohomology_app
    (hK : ∀ i, IsCechAcyclic (Scheme.ProEt.topology X) (affineObjects X) (K.obj.X i).obj)
    {U : X.ProEt} (hU : IsAffine U.left) :
    IsIso (((toAbelianCohomology X n).app K).app (op U)) :=
  isIso_homologyToRightDerived_app_app hasEnoughCovers_affineObjects hK n hU

end ComparisonTheorems.GeometricCanonicalBasis
