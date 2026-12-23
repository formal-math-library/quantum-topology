import Canon.Lemmas.Algebra.Homology.DerivedCategory.KProjectiveDerived
import Canon.Lemmas.Algebra.Homology.DerivedCategory.PerfectUniversalArrow
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Multiples
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ShriekCrystalsEquivalence
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Homology.DerivedCategory.Linear

/-!
# Crystals of multiples of maps out of the free module

The comparison of complexes of modules over the differential operators with crystals takes the
multiples of the maps out of the free module by scalars to multiples of sheaves.

## Main results

* `DerivedGeometry.map_smul_freeObject`: equivalences given by the crystals of complexes.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory InfinityCat AlgebraicGeometry
open LanglandsStatement (schemeDeRham)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory mapHomotopyCategory_homMk)

namespace DerivedCategory

/-- A projective object in one degree is a K-projective complex. -/
theorem isKProjective_singleFunctor {C : Type*} [Category* C] [Abelian C] (P : C) [Projective P]
    (n : ℤ) : ((CochainComplex.singleFunctor C n).obj P).IsKProjective := by
  have : ∀ i, Projective (((CochainComplex.singleFunctor C n).obj P).X i) := fun i => by
    by_cases hi : i = n
    · subst hi
      exact Projective.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) i P).symm inferInstance
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) n P i hi).projective
  exact CochainComplex.isKProjective_of_projective _ n

/-- Maps out of a K-projective complex are classes of maps of complexes. -/
theorem Q_map_surjective_of_isKProjective {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (P L : CochainComplex C ℤ) [P.IsKProjective] :
    Function.Surjective (Q.map : (P ⟶ L) → _) := by
  intro f
  let e := quotientCompQhIso C
  obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective P _).2
    (e.hom.app P ≫ f ≫ e.inv.app L)
  obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  refine ⟨φ, (cancel_epi (e.hom.app P)).1 ((e.hom.naturality φ).symm.trans ?_)⟩
  exact (congrArg (· ≫ e.hom.app L) hg).trans (by simp)

end DerivedCategory

namespace SatakeTheory

variable {k : Type u} [CommRing k] {K K' : SSet.{u + 1}} {a : K ⟶ DerivedGeometry.DGAlgebra k}
  {a' : K' ⟶ DerivedGeometry.DGAlgebra k} {f : K' ⟶ K} {hf : f ≫ a = a'}
  {g : (underlying (coCartesianSectionsProj (DerivedGeometry.moduleFamilyProj k)
      (a ▷ NFin.{u + 1})) : SSet.{u + 1}) ⟶
    (underlying (coCartesianSectionsProj (DerivedGeometry.moduleFamilyProj k)
      (a' ▷ NFin.{u + 1})) : SSet.{u + 1})} {D : Type*} [Category* D]

/-- Isomorphic functors to sections have the same multiples. -/
theorem map_eq_comp_sectionScalar_of_iso {L L' : D ⥤ ((truncation 2).obj (underlying
      (coCartesianSectionsProj (DerivedGeometry.moduleFamilyProj k) (a ▷ NFin.{u + 1})) :
        SSet.{u + 1})).HomotopyCategory} (θ : L ≅ L') {x y : D} {φ ψ : x ⟶ y} {c : k}
    (h : L.map ψ = L.map φ ≫ sectionScalar _ c) : L'.map ψ = L'.map φ ≫ sectionScalar _ c := by
  rw [← cancel_epi (θ.hom.app x), ← θ.hom.naturality, h, Category.assoc, sectionScalar_comp,
    ← Category.assoc, θ.hom.naturality, Category.assoc]

/-- Restriction of sections over the points keeps multiplication by scalars. -/
theorem map_restrictTo_sectionScalar
    (M : ((truncation 2).obj (underlying (coCartesianSectionsProj
      (DerivedGeometry.moduleFamilyProj k) (a ▷ NFin.{u + 1})) : SSet.{u + 1})).HomotopyCategory)
    (h : f ▷ NFin.{u + 1} ≫ a ▷ NFin.{u + 1} = a' ▷ NFin.{u + 1}) (hfa : f ≫ a = a') (c : k) :
    (mapHomotopyCategory ((truncation 2).map (InfinityCat.underlyingMap
      (coCartesianSectionsRestrictTo (DerivedGeometry.moduleFamilyProj k) f h)
        (coCartesianSectionsRestrictTo_proj _ h)))).map (sectionScalar M c) =
      sectionScalar _ c := by
  refine map_sectionScalar (f := f) (hf := hfa) ?_ M c
  refine (InfinityCat.underlyingMap_ι _ _).trans (congrArg (_ ≫ ·) ?_)
  rw [← cancel_mono (coCartesianSections _ _).ι, coCartesianSectionsRestrictTo_ι]
  exact (LanglandsSpectral.sectionsPullback_ι _ _ _).symm

end SatakeTheory

namespace DerivedGeometry

open SmoothCrystals SatakeTheory

attribute [local instance] functionsModule

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  (σ : Type u) [Finite σ] [Algebra (MvPolynomial σ k) R] [IsScalarTower k (MvPolynomial σ k) R]
  [Algebra.FormallyEtale (MvPolynomial σ k) R] {X : Over (Spec (CommRingCat.of k))}
  (p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ X) [IsIso p]
  [LocallyOfFiniteType X.hom] [IsSeparated X.hom]

include σ in
/-- **The crystals of multiples** of maps out of the operators. -/
theorem map_eq_comp_sectionScalar_of_crystals (hT : InfinityCat.IsEquivalence (toAnimated k))
    {c : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) ⟶
      Prestack.QCoh (schemeDeRham X)}
    (hc : AreNaturallyEquivalent (c ≫ restrictSchemeDeRham p)
      (PointModels.crystalSections (PointModels.isResolved_standard k R) ≫
        restrictFiniteType k R)) {n : ℤ}
    {L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} {a : k}
    {φ ψ : PointModels.operatorsComplex n ⟶ L}
    (h : (ψ.f (-n)).hom (ModuleCat.singleRingOne (differentialOperators k R) (-n)) =
      algebraMap k (differentialOperators k R) a •
        (φ.f (-n)).hom (ModuleCat.singleRingOne (differentialOperators k R) (-n))) :
    (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map c)).map ψ =
      (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map c)).map φ ≫ sectionScalar _ a := by
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensor_NFin (DGAlgebra k)
  have hq := isCoCartesianFibration_moduleFamilyProj (k := k)
  have hQ := PointModels.isResolved_standard k R
  have Ej : InfinityCat.IsEquivalence (restrictSchemeDeRham p) :=
    isEquivalence_underlyingMap_restrictTo hq _ (whiskerRight_schemeDeRhamPoints_algebra p)
      (ClassicalPoint.isEquivalence_restrict_schemeDeRham p hT)
  have hq' : Quasicategory (Prestack.QCoh (schemeDeRham X) : SSet.{u + 1}) := Ej.1
  have := Ej.2.1
  let L₀ := nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map (PointModels.crystalSections hQ))
  have h₀ : L₀.map ψ = L₀.map φ ≫ sectionScalar _ a :=
    (mapHomotopyCategory_homMk _ _).trans ((PointModels.homMk_crystalSections_smul hQ
      (PointModels.corepresentsEvaluation (σ := σ) hQ) h).trans
        (congrArg (· ≫ _) (mapHomotopyCategory_homMk _ _).symm))
  let L₁ := L₀ ⋙ mapHomotopyCategory ((truncation 2).map (restrictFiniteType k R))
  have h₁ : L₁.map ψ = L₁.map φ ≫ sectionScalar _ a := by
    let P := mapHomotopyCategory ((truncation 2).map (restrictFiniteType k R))
    refine (congrArg P.map h₀).trans ((P.map_comp _ _).trans (congrArg (P.map (L₀.map φ) ≫ ·) ?_))
    exact map_restrictTo_sectionScalar _ _ rfl a
  let L := nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map c)
  let L₂ := L ⋙ mapHomotopyCategory ((truncation 2).map (restrictSchemeDeRham p))
  obtain ⟨θ⟩ := hc.nonempty_iso_hoFunctor
  let e : L₁ ≅ L₂ := Functor.isoWhiskerLeft nerveToHo θ.symm
  have h₂ : L₂.map ψ = L₂.map φ ≫ sectionScalar _ a := map_eq_comp_sectionScalar_of_iso e h₁
  let P := mapHomotopyCategory ((truncation 2).map (restrictSchemeDeRham p))
  have : P.IsEquivalence := isEquivalence_hoFunctor_map Ej
  refine P.map_injective (h₂.trans ((congrArg (P.map (L.map φ) ≫ ·) ?_).trans
    (P.map_comp _ _).symm))
  exact (map_restrictTo_sectionScalar _ _ (ClassicalPoint.toSchemeDeRhamPoints_algebra p) a).symm

variable [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

include σ in
/-- **The crystals of multiples** of maps out of the free module. -/
theorem map_smul_freeObject (hT : InfinityCat.IsEquivalence (toAnimated k))
    {c : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) ⟶
      Prestack.QCoh (schemeDeRham X)}
    (hc : AreNaturallyEquivalent (c ≫ restrictSchemeDeRham p)
      (PointModels.crystalSections (PointModels.isResolved_standard k R) ≫
        restrictFiniteType k R))
    {E : DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
      hoFunctor.obj (Prestack.QCoh (schemeDeRham X) : SSet.{u + 1})}
    (hE : Nonempty (DerivedCategory.Q ⋙ E ≅
      nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map c)))
    {n : ℤ} {K : DerivedCategory (ModuleCat.{u} (differentialOperators k R))}
    (φ : (DerivedCategory.singleFunctor _ n).obj
      (ModuleCat.of (differentialOperators k R) (differentialOperators k R)) ⟶ K) (a : k) : E.map (a • φ) = E.map φ ≫ sectionScalar _ a := by
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, -m = n := ⟨-n, neg_neg n⟩
  let L := DerivedCategory.Q.objPreimage K
  let i : DerivedCategory.Q.obj L ≅ K := DerivedCategory.Q.objObjPreimageIso K
  let P : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ :=
    PointModels.operatorsComplex m
  have : Projective (ModuleCat.of (differentialOperators k R) (differentialOperators k R)) :=
    (IsProjective.iff_projective _).1 inferInstance
  have : P.IsKProjective := DerivedCategory.isKProjective_singleFunctor _ _
  obtain ⟨φ₀, hφ₀⟩ := DerivedCategory.Q_map_surjective_of_isKProjective P L (φ ≫ i.inv)
  obtain ⟨e⟩ := hE
  have h := map_eq_comp_sectionScalar_of_iso e.symm (map_eq_comp_sectionScalar_of_crystals σ p hT hc
    (a := a) (φ := φ₀) (ψ := a • φ₀) rfl)
  have hQ : DerivedCategory.Q.map (a • φ₀) = (a • φ) ≫ i.inv := by
    rw [Functor.map_smul, Linear.smul_comp]
    exact congrArg (a • ·) hφ₀
  refine (cancel_mono (E.map i.inv)).1 ((E.map_comp _ _).symm.trans ((congrArg E.map hQ).symm.trans
    (h.trans ((congrArg (fun t => E.map t ≫ _) hφ₀).trans ?_))))
  exact (congrArg (· ≫ _) (E.map_comp φ i.inv)).trans ((Category.assoc _ _ _).trans
    ((congrArg (E.map φ ≫ ·) (sectionScalar_comp (E.map i.inv) a).symm).trans
      (Category.assoc _ _ _).symm))

end DerivedGeometry

end
