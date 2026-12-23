import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.PurityStalks
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Perverse
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Weights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.EquivalenceCharts

/-!
# Generic purity on quotient stacks that are equivalent to those of webs

The inverse image under an equivalence of quotient stacks commutes with the extension by zero from
open substacks and with the sections with support in closed substacks. So generic purity holds on
every quotient stack that is equivalent to that of a web, such as the quotient stack of a closed
braid.

## Main results

* `WebsterWilliamson.Web.exists_extension_closedPart_iso_of_isEquivalence`
-/

open CategoryTheory DerivedCategory Functor Limits WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- Let an exact functor `P` commute with the functors `Γ` and `E` on complexes. Then it respects
isomorphisms between the values of `E` at the complex `Γ L` and at the shift of an object. -/
theorem nonempty_iso_shift_of_comp_iso {A B : Type*} [Category* A] [Category* B] [Abelian A]
    [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] (P : A ⥤ B) [P.Additive]
    [PreservesFiniteLimits P] [PreservesFiniteColimits P] {Γ E : Plus A ⥤ Plus A}
    {Γ' E' : Plus B ⥤ Plus B} (a : Γ ⋙ P.mapDerivedPlus ≅ P.mapDerivedPlus ⋙ Γ')
    (b : E ⋙ P.mapDerivedPlus ≅ P.mapDerivedPlus ⋙ E') {L X : A} {L' : B} (i : P.obj L ≅ L') {d : ℤ}
    (e : E.obj (Γ.obj ((Plus.singleFunctor A 0).obj L)) ≅
      E.obj (((Plus.singleFunctor A 0).obj X)⟦d⟧)) :
    Nonempty (E'.obj (Γ'.obj ((Plus.singleFunctor B 0).obj L')) ≅
      E'.obj (((Plus.singleFunctor B 0).obj (P.obj X))⟦d⟧)) :=
  ⟨E'.mapIso (Γ'.mapIso ((Plus.singleFunctor B 0).mapIso i.symm ≪≫ (singlePlusIso P).symm.app L) ≪≫
    a.symm.app _) ≪≫ b.symm.app _ ≪≫ P.mapDerivedPlus.mapIso e ≪≫ b.app _ ≪≫
      E'.mapIso (shiftSingleIso P d X)⟩

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth)

/-- The geometric points of the source of a smooth map as points of the target. -/
theorem point_pointMap {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
    (P : GeometricPoint S F) : ((pointMap hφ).obj P).point = φ.onPoints P.point :=
  (φ.onPoints_mapPoint P.value P.scheme.point).symm

variable [Fact φ.IsEquivalence] (F : Type) [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  (R : Type) [CommRing R] {U V : OpenPart T}

variable (V) in
/-- The inverse image under an equivalence of quotient stacks commutes with the extension by zero of
the restriction of a complex to an open substack. -/
theorem nonempty_extension_inverseImage_iso :
    Nonempty (Charts.extension F R V false ⋙ (inverseImage hφ R).mapDerivedPlus ≅
      (inverseImage hφ R).mapDerivedPlus ⋙ Charts.extension F R (openPreimage φ V) false) := by
  let V' := openPreimage φ V
  let Q := openSheaves F R V'
  have h : (φ.comp V'.inclusion).IsSmooth := hφ.comp V'.isSmooth_inclusion
  obtain ⟨a⟩ := nonempty_inverseImage_comp_iso (F := F) (R := R) (hφ.openMap V)
    V.isSmooth_inclusion h rfl
  obtain ⟨b⟩ := nonempty_inverseImage_comp_iso (F := F) (R := R) V'.isSmooth_inclusion hφ h rfl
  let e : openRestriction F R V ⋙ inverseImage (hφ.openMap V) R ≅
      inverseImage hφ R ⋙ openRestriction F R V' :=
    isoWhiskerRight (openRestrictionIso F R V) _ ≪≫ a ≪≫ b.symm ≪≫
      isoWhiskerLeft _ (openRestrictionIso F R V').symm
  let α : Charts.restriction F R V ⋙ openSheaves F R V ⋙ inverseImage (hφ.openMap V) R ⋙ Q.inv ≅
      inverseImage hφ R ⋙ Charts.restriction F R V' :=
    isoWhiskerRight e Q.inv ≪≫
      isoWhiskerLeft (inverseImage hφ R ⋙ Charts.restriction F R V') Q.asEquivalence.unitIso.symm
  have := (exact_comp_extension (Charts.extensionByZeroAdjunction F R V)
    (Charts.restrictionAdjunction F R V)).1
  exact nonempty_rightDerivedFunctorPlus_comp_iso _ (counitSquare α
    (Charts.extensionByZeroAdjunction F R V) (Charts.extensionByZeroAdjunction F R V'))

variable {F R}

/-- The inverse image under an equivalence of quotient stacks respects the isomorphisms on an open
substack between the sections of a sheaf with support in a closed substack and the shift of a
sheaf. -/
theorem nonempty_extension_closedPart_iso_inverseImage {L X : Charts.WeilSheaf T F R}
    {L' : Charts.WeilSheaf S F R} (i : (inverseImage hφ R).obj L ≅ L') {d : ℤ}
    (e : (Charts.extension F R V false).obj ((Charts.closedPart F R U true).obj
      ((Plus.singleFunctor _ 0).obj L)) ≅
        (Charts.extension F R V false).obj (((Plus.singleFunctor _ 0).obj X)⟦d⟧)) :
    Nonempty ((Charts.extension F R (openPreimage φ V) false).obj
      ((Charts.closedPart F R (openPreimage φ U) true).obj ((Plus.singleFunctor _ 0).obj L')) ≅
        (Charts.extension F R (openPreimage φ V) false).obj
          (((Plus.singleFunctor _ 0).obj ((inverseImage hφ R).obj X))⟦d⟧)) := by
  obtain ⟨a⟩ := nonempty_closedPart_inverseImage_iso F hφ R U
  obtain ⟨b⟩ := nonempty_extension_inverseImage_iso hφ F R V
  let I : Charts.WeilSheaf T F R ⥤ Charts.WeilSheaf S F R := inverseImage hφ R
  exact nonempty_iso_shift_of_comp_iso (A := Charts.WeilSheaf T F R) (B := Charts.WeilSheaf S F R) I
    a b i e

end FurtherNotions.WebsterWilliamson

namespace WebsterWilliamson.Web

open _root_.FurtherNotions.WebsterWilliamson

variable {N : ℕ} {W : Web N} {k : Type} [Field k] [Fintype k] {S : QuotientStack k}
  {φ : Map S (W.stack k)} {U V : OpenPart S}

/-- **Generic purity** on a quotient stack that is equivalent to the quotient stack of a web. In
every open substack that meets the complement of `U` there is a smaller one, where the sections of
the constant sheaf with support in the complement of `U` are a sheaf in the degree `2 r`. Its stalks
at the points of the complement have rank one, and Frobenius acts on them by the powers of
`q ^ r`. -/
theorem exists_extension_closedPart_iso_of_isEquivalence [Finite W.Vertex] [Finite W.Edge]
    (hφ : φ.IsEquivalence) (h : ¬ V.1 ≤ U.1) (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F]
    {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O]
    [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O] {q : Oˣ}
    (hq : (q : O) = Nat.card k) :
    ∃ (V' : OpenPart S) (r : ℕ) (X : Charts.WeilSheaf S F O), V'.1 ≤ V.1 ∧
      ¬ V'.1 ≤ U.1 ∧ IsZero ((Charts.restriction F O U).obj X) ∧
      Nonempty ((Charts.extension F O V' false).obj ((Charts.closedPart F O U true).obj
          ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))) ≅
        (Charts.extension F O V' false).obj (((Plus.singleFunctor _ 0).obj X)⟦(-(2 * r) : ℤ)⟧)) ∧
      ∀ P : GeometricPoint S F, P.point ∉ U.1 F → ∀ {n : ℕ}
        (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint), Nonempty ((systemStalk f).obj
          ((toSystem _ F O).obj X) ≅ ⟨adicQuotients ℓ O, (scalarAut _ (q ^ (r * n))).hom⟩) := by
  have := Fact.mk hφ
  have hφ' : φ.IsSmooth := hφ.isSmooth
  obtain ⟨U, rfl⟩ := exists_openPreimage_eq (φ := φ) U
  obtain ⟨V, rfl⟩ := exists_openPreimage_eq (φ := φ) V
  rw [openPreimage_le_iff] at h
  obtain ⟨V', r, X, h₁, h₂, h₃, ⟨e⟩, H⟩ := exists_extension_closedPart_iso h F (ℓ := ℓ) (O := O) hq
  let p := locallyConstantPullback hφ' (Z := ∅) (Z' := ∅) (F := F) (fun _ h ↦ h.elim)
    (adicQuotients ℓ O) 1
  have : IsIso p := isIso_locallyConstantPullback _ _ _ (Set.empty_subset _)
  refine ⟨openPreimage φ V', r, (inverseImage hφ' O).obj X, openPreimage_le_iff.2 h₁,
    mt openPreimage_le_iff.1 h₂, (isZero_restriction_iff_subsingleton _).2 fun p hp ↦
      (isZero_restriction_iff_subsingleton X).1 h₃ _ hp,
    nonempty_extension_closedPart_iso_inverseImage hφ' (asIso p) e, fun P hP n f ↦ ?_⟩
  obtain ⟨ε, hε⟩ := exists_toPoint_hom hφ' P
  obtain ⟨g, ⟨i⟩⟩ := exists_iso_inverseImage hφ' (R := O) hε f
  obtain ⟨j⟩ := H _ (by rwa [point_pointMap hφ' P]) g
  exact ⟨(systemStalk f).mapIso ((inverseImageSystemIso F hφ' O).app X) ≪≫
    i.app ((toSystem _ F O).obj X) ≪≫ j⟩

end WebsterWilliamson.Web
