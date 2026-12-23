import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClosedOver
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.DirectImageSupport
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.SupportedIsos
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantStrata
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.BraidUnique

/-!
# Sections with support and direct images

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_closedPart_inter_iso`: sections with support in the
  intersection of two closed substacks.
* `FurtherNotions.WebsterWilliamson.nonempty_directImage_comp_iso`: direct images of composites.
* `FurtherNotions.WebsterWilliamson.isIso_closedPart_directImage_map`: maps whose direct images are
  isomorphisms on the sections with support in a closed substack.
-/

open CategoryTheory DerivedCategory Functor Limits WebsterWilliamson QuotientStack Pretriangulated
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- Maps that are bijective on the maps from an object are bijective on those from isomorphic
objects. -/
theorem bijective_comp_of_iso {C : Type*} [Category* C] {X Y K L : C} (e : X ≅ Y) {φ : K ⟶ L}
    (h : Function.Bijective fun g : Y ⟶ K ↦ g ≫ φ) : Function.Bijective fun g : X ⟶ K ↦ g ≫ φ := by
  refine (Function.Bijective.of_comp_iff _ (e.symm.homFromEquiv (Z := K)).bijective).1 ?_
  convert (e.symm.homFromEquiv (Z := L)).bijective.comp h using 1
  exact funext fun g ↦ Category.assoc _ _ _

open Charts

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

section

variable {R : Type} [CommRing R] {U₁ U₂ U : OpenPart S}

/-- The sections with support in two closed substacks are those with support in the
intersection. -/
theorem nonempty_closedPart_inter_iso (h₁ : U₁.1 ≤ U.1) (h₂ : U₂.1 ≤ U.1)
    (h : ∀ (L : Type) [Field L] [Algebra k L] (x : S.Points L), x ∈ U.1 L → x ∈ U₁.1 L ∨ x ∈ U₂.1 L)
    (K : Plus (WeilSheaf S F R)) :
    Nonempty ((closedPart F R U₁ true).obj ((closedPart F R U₂ true).obj K) ≅
      (closedPart F R U true).obj K) := by
  have hU (U : OpenPart S) := isLocalisation_directImage (extensionByZeroAdjunction F R U)
    (Charts.restrictionAdjunction F R U)
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U true
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U₁ true
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U₂ true
  let X := (closedPart F R U₁ true).obj ((closedPart F R U₂ true).obj K)
  have hV {V V' : OpenPart S} (hV : V.1 ≤ V'.1) {Y : Plus (WeilSheaf S F R)}
      (hY : IsZero ((extension F R V' true).obj Y)) : IsZero ((extension F R V true).obj Y) :=
    (isZero_extension_true_iff _).2 fun n ↦ (isZero_restriction_iff_subsingleton _).2 fun p hp ↦
      (isZero_restriction_iff_subsingleton _).1 ((isZero_extension_true_iff _).1 hY n) p
        (hV _ _ _ hp)
  have hX : IsZero ((extension F R U true).obj X) := by
    refine (isZero_extension_true_iff _).2 fun n ↦ isZero_restriction_of_cover (T := {U₁, U₂})
      (fun L _ _ x hx ↦ by simpa using h L x hx) ?_
    rintro V (rfl | rfl)
    · exact (isZero_extension_true_iff _).1 ((hU V).2.2 _) n
    · obtain ⟨e⟩ := nonempty_closedPart_openRestriction_iso F R V U₁
      exact isZero_openRestriction_iff.1 (((closedPart F R (V.restrict U₁) true).map_isZero
        (isZero_openRestriction_iff.2 ((isZero_extension_true_iff _).1 ((hU V).2.2 K)))).of_iso
          (e.app _)) n
  let p : X ⟶ K := (fromSupport F R U₁).app _ ≫ (fromSupport F R U₂).app K
  let q := (fromSupport F R U).app K
  have hp {Y} (hY : IsZero ((extension F R U true).obj Y)) :
      Function.Bijective fun f : Y ⟶ X ↦ f ≫ p :=
    (congrArg Function.Bijective (funext fun f ↦ (Category.assoc f _ _).symm)).mpr
      (((hU U₂).bijective_comp_app (A := closedPart F R U₂ true) (hV h₂ hY) K).comp
        ((hU U₁).bijective_comp_app (A := closedPart F R U₁ true) (hV h₁ hY) _))
  have hq {Y} (hY : IsZero ((extension F R U true).obj Y)) :
      Function.Bijective fun f : Y ⟶ (closedPart F R U true).obj K ↦ f ≫ q :=
    (hU U).bijective_comp_app (A := closedPart F R U true) hY K
  obtain ⟨f, hf⟩ := (hq hX).2 p
  obtain ⟨g, hg⟩ := (hp ((hU U).2.2 K)).2 q
  exact ⟨⟨f, g, (hp hX).1 ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) hg).trans
    (hf.trans (Category.id_comp p).symm))), (hq ((hU U).2.2 K)).1 ((Category.assoc _ _ _).trans
      ((congrArg (g ≫ ·) hf).trans (hg.trans (Category.id_comp q).symm)))⟩⟩

end

/-- The direct image under a composite of two maps. -/
theorem nonempty_directImage_comp_iso {Q : QuotientStack k} {ℓ : ℕ} [Fact ℓ.Prime] {φ : Map S T}
    (hφ : φ.IsSmooth) {θ : Map Q S} (hθ : θ.IsSmooth) {π : Map Q T} (hπ : π.IsSmooth)
    (h : φ.comp θ = π) :
    Nonempty ((inverseImage (F := F) hθ ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus ⋙
      (inverseImage hφ ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus ≅
        (inverseImage hπ ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus) := by
  let adj {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth) :=
    (Adjunction.ofIsLeftAdjoint (inverseImage (F := F) hφ ℤ_[ℓ])).derivedPlus
  exact ⟨(((adj hφ).comp (adj hθ)).ofNatIsoLeft
    (derivedPlusCompIso (compositeIso F ℓ hφ hθ hπ h))).rightAdjointUniq (adj hπ)⟩

variable {R : Type} [CommRing R]

/-- The maps to sections with support in a closed substack are those from the restriction to it. -/
theorem bijective_closedPart_map {U : OpenPart S}
    {K L X : Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} R))} {φ : K ⟶ L}
    (h : Function.Bijective fun f : (closedPart F R U false).obj X ⟶ K ↦ f ≫ φ) :
    Function.Bijective fun f : X ⟶ (closedPart F R U true).obj K ↦
      f ≫ (closedPart F R U true).map φ := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U true
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U false
  have hT := isLocalisation_directImage (extensionByZeroAdjunction F R U)
    (Charts.restrictionAdjunction F R U)
  have hF := isLocalisation_extension (extensionByZeroAdjunction F R U)
    (Charts.restrictionAdjunction F R U)
  let Y := (closedPart F R U false).obj X
  have h₁ (M) : Function.Bijective fun f : Y ⟶ (closedPart F R U true).obj M ↦
      (toClosed F R U).app X ≫ f := hF.bijective_app_comp (C := closedPart F R U false)
    (isZero_extension_true_iff_false.1 (hT.2.2 M)) X
  have h₂ (M) : Function.Bijective fun f : Y ⟶ (closedPart F R U true).obj M ↦
      f ≫ (fromSupport F R U).app M := hT.bijective_comp_app (A := closedPart F R U true)
    (isZero_extension_true_iff_false.2 (hF.2.1 X)) M
  have h₃ : Function.Bijective fun f : Y ⟶ (closedPart F R U true).obj K ↦
      f ≫ (closedPart F R U true).map φ := by
    refine (Function.Bijective.of_comp_iff' (h₂ L) _).1 ((congrArg Function.Bijective
      (funext fun f ↦ ?_)).mpr (h.comp (h₂ K)))
    exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) ((fromSupport F R U).naturality φ)).trans
      (Category.assoc _ _ _).symm)
  refine (Function.Bijective.of_comp_iff _ (h₁ K)).1 ((congrArg Function.Bijective
    (funext fun f ↦ ?_)).mpr ((h₁ L).comp h₃))
  exact Category.assoc _ _ _

section

variable {f : Map T S} (hf : f.IsSmooth) {Z : OpenPart T}

/-- The maps to the direct image of sections with support in a closed substack are those from the
restriction of the inverse image. -/
theorem bijective_directImage_closedPart_map
    {K L : Plus (Sheaf (etaleTopology T F) (ModuleCat.{0} R))} {φ : K ⟶ L}
    {X : Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} R))} (h : Function.Bijective
      fun g : (closedPart F R Z false).obj ((inverseImage hf R).mapDerivedPlus.obj X) ⟶ K ↦ g ≫ φ) :
    Function.Bijective fun g : X ⟶ (inverseImage hf R).rightAdjoint.rightDerivedFunctorPlus.obj
      ((closedPart F R Z true).obj K) ↦ g ≫
        (inverseImage hf R).rightAdjoint.rightDerivedFunctorPlus.map
          ((closedPart F R Z true).map φ) := by
  let adj := (Adjunction.ofIsLeftAdjoint (inverseImage (F := F) hf R)).derivedPlus
  refine (Function.Bijective.of_comp_iff _ (adj.homEquiv _ _).bijective).1 ((congrArg
    Function.Bijective (funext fun g ↦ ?_)).mpr ((adj.homEquiv _ _).bijective.comp
      (bijective_closedPart_map h)))
  exact (adj.homEquiv_naturality_right _ _).symm

/-- The restriction of the inverse image of a shifted sheaf to a closed substack is a shifted
sheaf. -/
theorem nonempty_closedPart_inverseImage_single_iso (Z : OpenPart T)
    (X : Sheaf (etaleTopology S F) (ModuleCat.{0} R)) (n : ℤ) :
    Nonempty ((closedPart F R Z false).obj ((inverseImage hf R).mapDerivedPlus.obj
        (((Plus.singleFunctor _ 0).obj X)⟦n⟧)) ≅
      ((Plus.singleFunctor (Sheaf (etaleTopology T F) (ModuleCat.{0} R)) 0).obj
        ((cokernel (extensionByZeroAdjunction F R Z).counit).obj
          ((inverseImage hf R).obj X)))⟦n⟧) := by
  obtain ⟨_, _⟩ := exact_cokernel_counit (extensionByZeroAdjunction F R Z)
    (Charts.restrictionAdjunction F R Z)
  let e : closedPart F R Z false ≅
    (cokernel (extensionByZeroAdjunction F R Z).counit).rightDerivedFunctorPlus := Iso.refl _
  exact ⟨(closedPart F R Z false).mapIso (shiftSingleIso (inverseImage hf R) n X) ≪≫ e.app _ ≪≫
    rightDerivedExactShiftIso (A := Sheaf (etaleTopology T F) (ModuleCat.{0} R))
      (cokernel (extensionByZeroAdjunction F R Z).counit) _ n⟩

/-- Let a map be bijective on the maps from the shifts of the restrictions of some sheaves to a
closed substack. Then the direct image of the map of the sections with support in it is an
isomorphism on the sections with support in another closed substack. -/
theorem isIso_closedPart_directImage_map {U V : OpenPart S}
    {K L : Plus (Sheaf (etaleTopology T F) (ModuleCat.{0} R))} {φ : K ⟶ L}
    (hφ : ∀ X : Sheaf (etaleTopology S F) (ModuleCat.{0} R), IsZero ((restriction F R U).obj X) →
      IsZero ((cokernel (extensionByZeroAdjunction F R V).counit).obj X) → ∀ n : ℤ,
        Function.Bijective fun g : ((Plus.singleFunctor (Sheaf (etaleTopology T F)
          (ModuleCat.{0} R)) 0).obj ((cokernel (extensionByZeroAdjunction F R Z).counit).obj
            ((inverseImage hf R).obj X)))⟦n⟧ ⟶ K ↦ g ≫ φ) :
    IsIso ((openRestriction F R V).mapDerivedPlus.map ((closedPart F R U true).map
      ((inverseImage hf R).rightAdjoint.rightDerivedFunctorPlus.map
        ((closedPart F R Z true).map φ)))) := by
  refine isIso_openRestriction_closedPart_map fun X hU hV n ↦
    bijective_directImage_closedPart_map @hf ?_
  obtain ⟨e⟩ := nonempty_closedPart_inverseImage_single_iso @hf Z X n
  exact bijective_comp_of_iso e (hφ X hU hV n)

end

end FurtherNotions.WebsterWilliamson
