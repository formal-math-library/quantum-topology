import Canon.LanglandsStatement.SatakeFunctor.SatakeMap
import Canon.Lemmas.Comodule.TrivialInvariant
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Proofs.TrivialColour
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.OffUnitVanishing
import Canon.Lemmas.LanglandsStatement.SatakeValues

/-!
# The value of a Satake functor at the trivial representations

The trivial representations over the tuple with one colour are given by the trivial line, so a
Satake functor carries them to an object that is perverse on the Grassmannian and is the delta
crystal at the unit over every rational point.  Given injective triples it then has no values off
the unit locus.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main results

* `LanglandsTheory.isGivenByRepresentation_unitRepresentations`;
* `LanglandsStatement.HasSatakeValues.hasUnitValues`;
* `LanglandsTheory.UnitAssociative.forall_homologyVanishes_offUnit_of_hasUnitValues`;
* `LanglandsTheory.UnitAssociative.forall_homologyVanishes_offUnit_colour`: the same for the section
  of the colour with one label.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral
open scoped TensorProduct

noncomputable section

namespace LanglandsTheory

section Given

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) {H : Type u}
  [CommRing H] [HopfAlgebra k H] {BG : Prestack k} (η : classifyingPoints k H ⟶ BG.obj)

/-- **The trivial representations over the tuple with one colour are given by the trivial line.** -/
theorem isGivenByRepresentation_unitRepresentations (n : ℕ) (V : PowerRepresentation k H (n + 1))
    (hrank : Module.finrank k V.carrier = 1) (hV : ∀ i x, V.coact i x = x ⊗ₜ[k] 1) :
    IsGivenByRepresentation X η n V
      ((unitRepresentations X BG).app (op ⦋0⦌)
        (wholeVertex n : (nerve FactorisationOperad.{u + 1}) _⦋0⦌)) := by
  refine ⟨rfl, Prestack.structureSheaf _,
    isRepresentationSheaf_structureSheaf_of_trivial _ V hrank hV, ?_⟩
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  rw [← unitRepresentations_wholeVertex (X := X) (BG := BG) n]
  change AreNaturallyEquivalentOver (moduleFamilyProj k) (𝟙 _ ≫ _) _
  erw [Category.id_comp]
  exact CatTransfer.areNaturallyEquivalentOver_rfl _

end Given

namespace UnitAssociative

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

variable (P S) in
/-- What a Satake functor satisfies for the trivial representations: it keeps values and colimits,
and its value over one point is perverse on the Grassmannian and the delta crystal at the unit over
every rational point. -/
structure HasUnitValues : Prop where
  preserves : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S
  isPerverse (hM) : IsShiftedPerverse (n := 0) ((unitImage S).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))) hM
  isDelta (hM x) : IsDeltaAtUnit P ((unitImage S).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))) hM x

/-- **A Satake functor** has these values at the trivial representations. -/
theorem _root_.LanglandsStatement.HasSatakeValues.hasUnitValues {Hd : Type u} [CommRing Hd]
    [HopfAlgebra k Hd] {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
    {η : classifyingPoints k Hd ⟶ BG.obj} (hS : HasSatakeValues P Pd η S) : HasUnitValues P S :=
  have h := isGivenByRepresentation_unitRepresentations X η 0
    (PowerRepresentation.ofComodule (FDComod.trivialRep (k := k) (A := Hd) k))
    (Module.finrank_self k) fun _ _ => rfl
  ⟨hS.1, hS.2.2.1 0 _ _ h, hS.2.2.2.2.1 _ _ (Module.finrank_self k) (fun _ => rfl) h⟩

variable (hS : HasUnitValues P S)

include hS in
/-- The value at the trivial representations lives over their tuple. -/
theorem unitImage_app_fst :
    ((unitImage S).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))).1 =
      ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (unitImage_proj hS.1) (op ⦋0⦌)) _

variable [ConnectedSpace (PrimeSpectrum H)]

open UnitSupport in
include hS in
/-- **A Satake functor has no values off the unit locus at the trivial representations**, given
injective triples. -/
theorem forall_homologyVanishes_offUnit_of_hasUnitValues (hH : HopfAlgebra.IsReductive k H)
    (htriples : HasInjectiveTriples P (unitImage S) (unitImage_proj hS.1))
    (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌)
    (hy : ClassicalPrestack.classicalPointAt y ∈ offUnit) (n : ℤ) :
    ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction _ (unitImage_app_fst hS)) y).obj i
      ).toDGModule.HomologyVanishes n :=
  forall_homologyVanishes_offUnit_unitImage hH hS.1 P (hS.isPerverse _)
    (hS.isDelta _) htriples y hy n

open UnitSupport in
include hS in
/-- The same for the section on the chain of the colour that is the value of `S` at the trivial
representations. -/
theorem forall_homologyVanishes_offUnit_colour (hH : HopfAlgebra.IsReductive k H)
    (htriples : HasInjectiveTriples P (unitImage S) (unitImage_proj hS.1))
    {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} 0))) ⟶ moduleFamily k}
    (hv₀ : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} 0))) v₀)
    (hv : (S.app _ ((unitRepresentations X BG).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))))).1 = ⟨_, v₀, hv₀⟩)
    (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌)
    (hy : ClassicalPrestack.classicalPointAt y ∈ offUnit) (n : ℤ) :
    ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction ⟨_, v₀, hv₀⟩ rfl) y).obj i
      ).toDGModule.HomologyVanishes n := by
  have key : ∀ {M N : (localHeckeSheaves k H X) _⦋0⦌} (_ : M = N) (hM hN),
      grassmannianRestriction (n := 0) M hM = grassmannianRestriction (n := 0) N hN := by
    rintro M _ rfl hM hN
    rfl
  rw [← key (show (unitImage S).app (op ⦋0⦌) _ = _ from hv) (unitImage_app_fst hS) rfl]
  exact forall_homologyVanishes_offUnit_of_hasUnitValues hS hH htriples y hy n

end UnitAssociative

end LanglandsTheory

end
