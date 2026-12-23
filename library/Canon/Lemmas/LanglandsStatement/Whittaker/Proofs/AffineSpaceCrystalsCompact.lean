import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.AffineSource
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Proofs.CompactCrystals
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Proofs.Corepresentation
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Unit.Proofs.Functions
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Points.Proofs.FiniteTypeRestriction
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.CoCartesianSectionsComparison
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.UnderlyingEquivalence
import Canon.Lemmas.InfinityCat.UnitObjectVertex
import Canon.Lemmas.InfinityCat.UnitVertexUnique
import Canon.Lemmas.LanglandsStatement.Whittaker.AffineSpaceCrystalsWeyl
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AffineSpaceCrystalsDualisable
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AffineSpaceCrystalsPoints

/-!
# The unit of crystals on affine space is compact

Over the differential operators of `k[x₁, …, xₙ]` the functions are compact, and their crystal is
the unit.  So the structure sheaf of the de Rham prestack of affine space is compact, and with it
every dualisable sheaf there, in particular every pullback of the exponential crystal.

## Main results

* `DerivedGeometry.SmoothCrystals.PointModels.isCardinalCompact_unitSection`;
* `DerivedGeometry.isCardinalCompact_structureSheaf_schemeDeRham`;
* `DerivedGeometry.isCardinalCompact_of_isDualisable_schemeDeRham`;
* `LanglandsStatement.IsExponentialDModule.isCardinalCompact_pullback_schemeDeRham`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open AlgebraicGeometry
open LanglandsStatement (schemeDeRham)
open scoped Cardinal

namespace InfinityCat.sectionsAt

variable {K B E T : SSet.{u}} {q : E ⟶ B} {G : K ⊗ T ⟶ B} {t : T _⦋0⦌}

/-- The map of a vertex of the sections is its value. -/
theorem homVertexEquiv_symm_val (a : (sectionsAt q G t : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv K E).symm a.1.1.1 = value q G t a := by
  have h := homVertexEquiv_symm_app_eq_lift_comp_uncurry
    ((coCartesianSections q G).ι ≫ fst _ _) a.1
  refine h.trans ?_
  rw [value, family, lift_whiskerLeft_assoc, const_comp]
  rfl

end InfinityCat.sectionsAt

namespace InfinityCat

variable {X B K K' : SSet.{u}} {q : X ⟶ B} {g : K ⊗ NFin.{u} ⟶ B} {g₁ : K' ⊗ NFin.{u} ⟶ B}

/-- Single sections are equal after restriction when their maps are and they have one index. -/
theorem underlyingMap_restrictTo_app_eq {K'' : SSet.{u}} {g' : K'' ⊗ NFin.{u} ⟶ B}
    (a : K' ⟶ K) (h : a ▷ NFin.{u} ≫ g = g₁) (b : K' ⟶ K'') (h' : b ▷ NFin.{u} ≫ g' = g₁)
    {x : (underlying (coCartesianSectionsProj q g) : SSet.{u}) _⦋0⦌}
    {y : (underlying (coCartesianSectionsProj q g') : SSet.{u}) _⦋0⦌}
    (e : a ≫ (homVertexEquiv K X).symm x.1.1.1 = b ≫ (homVertexEquiv K'' X).symm y.1.1.1) :
    (underlyingMap (coCartesianSectionsRestrictTo q a h)
        (coCartesianSectionsRestrictTo_proj a h)).app _ x =
      (underlyingMap (coCartesianSectionsRestrictTo q b h')
        (coCartesianSectionsRestrictTo_proj b h')).app _ y := by
  refine Subtype.ext (Subtype.ext (Prod.ext ((homVertexEquiv K' X).symm.injective e) ?_))
  exact ((vertex_mem_fibre_iff _ _ _).1 x.2).trans ((vertex_mem_fibre_iff _ _ _).1 y.2).symm

/-- A restriction that is an equivalence is one of single sections. -/
theorem isEquivalence_underlyingMap_restrictTo [Quasicategory B]
    (hq : IsCoCartesianFibration q) (a : K' ⟶ K) (h : a ▷ NFin.{u} ≫ g = g₁)
    (he : IsEquivalence (coCartesianSectionsRestrict q g a)) :
    IsEquivalence (underlyingMap (coCartesianSectionsRestrictTo q a h)
      (coCartesianSectionsRestrictTo_proj a h)) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := (hq.isCoCartesianFibration_familiesProj (g := g)).1
  have := (hq.isCoCartesianFibration_familiesProj (g := g₁)).1
  exact (isEquivalenceOver_coCartesianSectionsRestrictTo hq a h he).isEquivalence_underlyingMap

end InfinityCat

namespace DerivedGeometry

open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

namespace SmoothCrystals.PointModels

attribute [local instance] functionsModule

variable {k : Type u} [Field k] [CharZero k] {n : ℕ}

/-- **The unit of the crystals on affine space is compact.** -/
theorem isCardinalCompact_unitSection {Q : PointModels k (MvPolynomial (Fin n) k)}
    (hQ : Q.IsResolved) {a : Q.sections _⦋0⦌}
    (ha : sectionsAt.value (moduleFamilyProj k) (Q.pointAlgebras ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1) a = Q.pointAlgebras ≫ unitSection k) :
    SSet.IsCardinalCompact.{u} ℵ₀ a := by
  have : Algebra.Smooth k (MvPolynomial (Fin n) k) := {}
  let := HasDerivedCategory.standard
    (ModuleCat.{u} (differentialOperators k (MvPolynomial (Fin n) k)))
  let ρ := MvPolynomial.renameEquiv k (Equiv.ulift.{u} : ULift.{u} (Fin n) ≃ Fin n)
  let := ρ.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) (MvPolynomial (Fin n) k) :=
    IsScalarTower.of_algebraMap_eq fun r => (ρ.commutes r).symm
  let e : MvPolynomial (ULift.{u} (Fin n)) k ≃ₐ[MvPolynomial (ULift.{u} (Fin n)) k]
      MvPolynomial (Fin n) k := AlgEquiv.ofBijective (Algebra.ofId _ _) ρ.bijective
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) (MvPolynomial (Fin n) k) :=
    Algebra.FormallyEtale.of_equiv e
  have := Q.isStableCategory_sections.quasicategory
  obtain ⟨i⟩ := nonempty_iso_crystalSections_functionsComplex hQ ha
  exact isCardinalCompact_of_retract ⟨i.hom, i.inv, i.hom_inv_id⟩
    (isCardinalCompact_crystalSections hQ
      (corepresentsEvaluation (σ := ULift.{u} (Fin n)) hQ)
      (functionsAsOperatorModule_mem k n (factorsFiniteSums.{u} _)
        DerivedCategory.factorsFiniteSums_free))

end SmoothCrystals.PointModels

open SmoothCrystals in
/-- **The structure sheaf of the de Rham prestack of affine space is compact.** -/
theorem isCardinalCompact_structureSheaf_schemeDeRham {k : Type u} [Field k] [CharZero k] {n : ℕ}
    {X : Over (Spec (CommRingCat.of k))}
    (p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (MvPolynomial (Fin n) k))) ⟶ X)
    [IsIso p] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) :
    SSet.IsCardinalCompact.{u} ℵ₀ (Prestack.structureSheaf (schemeDeRham X)) := by
  let R := MvPolynomial (Fin n) k
  let Q := PointModels.standard k R
  have : Algebra.Smooth k R := {}
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensor_NFin (DGAlgebra k)
  obtain ⟨a, ha⟩ := Q.exists_unitSectionVertex
  have hc := PointModels.isCardinalCompact_unitSection (PointModels.isResolved_standard k R) ha
  let i := nerveMap (finiteTypePoints k R).ι
  let j := nerveMap (ClassicalPoint.toReductionPoint p) ≫ ReductionPoint.toSchemeDeRhamPoints X
  let g₁ := (i ≫ Q.pointAlgebras) ▷ NFin.{u + 1}
  have hi : i ▷ NFin.{u + 1} ≫ Q.pointAlgebras ▷ NFin.{u + 1} = g₁ :=
    (comp_whiskerRight _ _ _).symm
  have hj : j ▷ NFin.{u + 1} ≫
      Prestack.dgPoints.algebra (schemeDeRham X) ▷ NFin.{u + 1} = g₁ :=
    (comp_whiskerRight _ _ _).symm.trans
      (congrArg (· ▷ NFin.{u + 1}) (ClassicalPoint.toSchemeDeRhamPoints_algebra p))
  have hq := isCoCartesianFibration_moduleFamilyProj (k := k)
  have Ei := isEquivalence_underlyingMap_restrictTo hq i hi
    (isEquivalence_restrict_finiteTypePoints Q)
  have Ej := isEquivalence_underlyingMap_restrictTo hq j hj
    (ClassicalPoint.isEquivalence_restrict_schemeDeRham p hT)
  refine (Ej.isCardinalCompact_iff ℵ₀ (Prestack.structureSheaf (schemeDeRham X))).1 ?_
  have e : j ≫ (homVertexEquiv _ _).symm (Prestack.structureSheaf (schemeDeRham X)).1.1.1 =
      i ≫ (homVertexEquiv _ _).symm a.1.1.1 := by
    rw [sectionsAt.homVertexEquiv_symm_val a, ha]
    refine (congrArg (j ≫ ·) ((homVertexEquiv _ _).symm_apply_apply
      (Prestack.dgPoints.algebra (schemeDeRham X) ≫ unitSection k))).trans ?_
    rw [← Category.assoc, ClassicalPoint.toSchemeDeRhamPoints_algebra, Category.assoc]
  rw [underlyingMap_restrictTo_app_eq j hj i hi e]
  exact (Ei.isCardinalCompact_iff ℵ₀ _).2 hc

/-- **Dualisable sheaves on the de Rham prestack of affine space are compact.** -/
theorem isCardinalCompact_of_isDualisable_schemeDeRham {k : Type u} [Field k] [CharZero k]
    [Quasicategory (DGAlgebra k)] {n : ℕ} {X : Over (Spec (CommRingCat.of k))}
    (p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (MvPolynomial (Fin n) k))) ⟶ X)
    [IsIso p] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    {x : (Prestack.QCoh (schemeDeRham X) : SSet.{u + 1}) _⦋0⦌}
    (hx : IsDualisable (Prestack.qcohProj (schemeDeRham X)) x) :
    SSet.IsCardinalCompact.{u} ℵ₀ x := by
  let Y := schemeDeRham X
  have hq : IsCoCartesianFamily (moduleFamilyProj k) :=
    isCoCartesianFamily_moduleFamilyProj k
  refine Operators.isCardinalCompact_of_isDualisable_of_preservesColimits
    (C := Prestack.qcohMonoidal hq Y)
    (fun T hT' => Prestack.preservesColimitsInEachVariable_qcoh_of_field hq Y hT')
    (fun z hz => ?_) hx
  have : Quasicategory (underlying (Prestack.qcohMonoidal hq Y).proj : SSet.{u + 1}) :=
    (SymmetricMonoidalInfinityCategory.underlyingQCat (Prestack.qcohMonoidal hq Y)).property
  obtain ⟨i⟩ := IsUnitVertex.nonempty_iso (Prestack.qcohMonoidal hq Y).isSymmetricMonoidal
    hz.isUnitVertex (Prestack.isUnitVertex_structureSheaf Y)
  exact isCardinalCompact_of_retract ⟨i.hom, i.inv, i.hom_inv_id⟩
    (isCardinalCompact_structureSheaf_schemeDeRham p hT)

end DerivedGeometry

namespace LanglandsStatement

open DerivedGeometry

/-- **Pullbacks of the exponential crystal to the de Rham prestack of affine space are compact.** -/
theorem IsExponentialDModule.isCardinalCompact_pullback_schemeDeRham {k : Type u} [Field k]
    [CharZero k] [Quasicategory (DGAlgebra k)] {n : ℕ} {X : Over (Spec (CommRingCat.of k))}
    (p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (MvPolynomial (Fin n) k))) ⟶ X)
    [IsIso p] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (he : IsExponentialDModule e)
    (c : schemeDeRham X ⟶ (ClassicalPrestack.affineLine k).deRham) :
    SSet.IsCardinalCompact.{u} ℵ₀ ((Prestack.underlyingPullback c).app _ e) :=
  isCardinalCompact_of_isDualisable_schemeDeRham p hT (he.isDualisable_pullback c)

end LanglandsStatement

end
