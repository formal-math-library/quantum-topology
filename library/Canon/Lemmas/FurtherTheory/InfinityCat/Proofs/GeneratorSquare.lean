import Canon.Lemmas.CategoryTheory.Triangulated.UniversalArrowEquivalence
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.FurtherTheory.InfinityCat.GeneratorEquivalence
import Canon.Lemmas.InfinityCat.ConservativeHo
import Canon.Lemmas.InfinityCat.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.Proofs.CompactFiniteSums
import Canon.Lemmas.InfinityCat.Proofs.RightAdjointSquareColimits
import Canon.Lemmas.InfinityCat.Stable.CompactGeneratorDetects

/-!
# Equivalences over conservative functors to equivalent bases

Let `U : D ⟶ C` and `U' : E ⟶ C'` be conservative functors of stable infinity-categories that
preserve small colimits, such as restrictions of scalars of modules.  Let `K : D ⟶ E` be a functor
over an equivalence `Φ : C ⟶ C'`.  If it keeps one universal arrow, out of a compact generator of
`C`, then it is an equivalence.

See more: Lurie, *Higher algebra*, Proposition 4.7.3.16.

## Main results

* `FurtherTheory.isEquivalence_of_generator_square`
-/

universe w u

open CategoryTheory Limits Pretriangulated MonoidalCategory CartesianMonoidalCategory Simplicial
  SSet InfinityCat
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace FurtherTheory

open SatakeTheory (StableHomotopy)

variable {C C' D E : SSet.{u}}

/-- A functor over an equivalence of bases that keeps a universal arrow is bijective on maps out of
its target. -/
theorem bijective_map_of_isUniversalArrow [Quasicategory C] [Quasicategory C'] [Quasicategory D]
    [Quasicategory E] {U : D ⟶ C} {U' : E ⟶ C'} {Φ : C ⟶ C'} (hΦ : InfinityCat.IsEquivalence Φ)
    {K : D ⟶ E} {h : D ⊗ Δ[1] ⟶ C'} (h₀ : ι₀ ≫ h = U ≫ Φ) (h₁ : ι₁ ≫ h = K ≫ U')
    (hh : IsInvertibleTransformation h) {x : C _⦋0⦌} {d : D _⦋0⦌} {e : Edge x (U.app _ d)}
    (he : Functor.IsUniversalArrowTo (hoFunctor.map U).toFunctor (M := hoObj x) (N := hoObj d)
      (HomotopyCategory.homMk e.toTruncated))
    {e' : Edge (Φ.app _ x) (U'.app _ (K.app _ d))}
    (he' : Functor.IsUniversalArrowTo (hoFunctor.map U').toFunctor (M := hoObj (Φ.app _ x))
      (N := hoObj (K.app _ d)) (HomotopyCategory.homMk e'.toTruncated))
    (s : Nonempty (Edge.CompStruct (e.map Φ) (MapEdge.component h h₀ h₁ d) e')) (y : D _⦋0⦌) :
    Function.Bijective ((hoFunctor.map K).toFunctor.map : (hoObj d ⟶ hoObj y) → _) := by
  refine (Function.Bijective.of_comp_iff' (he' (hoObj (K.app _ y))) _).1 ?_
  have := isEquivalence_hoFunctor_map hΦ
  let α : hoObj (Φ.app _ (U.app _ y)) ≅ hoObj (U'.app _ (K.app _ y)) :=
    @asIso _ _ _ _ (HomotopyCategory.homMk (MapEdge.component h h₀ h₁ y).toTruncated)
      ((MapEdge.isInvertibleTransformation_iff h h₀ h₁).1 hh y)
  have hbij : Function.Bijective fun g : hoObj d ⟶ hoObj y =>
      (hoFunctor.map Φ).toFunctor.map (HomotopyCategory.homMk e.toTruncated ≫
        (hoFunctor.map U).toFunctor.map g) ≫ α.hom :=
    (congrArg Function.Bijective (funext fun _ => Category.id_comp _)).mp
      ((Iso.homCongr (Iso.refl _) α).bijective.comp
        ((Functor.FullyFaithful.ofFullyFaithful (hoFunctor.map Φ).toFunctor).homEquiv.bijective.comp
          (he (hoObj y))))
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp hbij
  obtain ⟨c, rfl⟩ := TwoCells.exists_homMk_eq g
  have h₂ := homMk_component_square h h₀ h₁ c
  have h₃ := (TwoCells.nonempty_compStruct_iff _ _ _).1 s
  refine (congrArg (· ≫ α.hom) ((hoFunctor.map Φ).toFunctor.map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂.symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₃)

/-- Shifts of a compact generator are compact in the homotopy category. -/
theorem factorsFiniteSums_shift [UnivLE.{w, u}] [Small.{w} (ULift.{u} ℕ)] (hC : IsStableCategory C)
    (hCc : SSet.IsCocomplete.{w} C) {x : C _⦋0⦌} (hx : IsCompactGenerator.{w} x) (n : ℤ) :
    factorsFiniteSums.{w} (StableHomotopy hC)
      ((shiftFunctor (StableHomotopy hC) n).obj (hoObj x)) := by
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  have := StableHomotopy.hasCoproducts (hC := hC) hCc
  exact (factorsFiniteSums.{w} (StableHomotopy hC)).le_shift n _
    ((isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hC hCc x).1 hx.1)

/-- A compact generator detects zero objects of the homotopy category. -/
theorem isZero_of_isCompactGenerator (hC : IsStableCategory C) {x : C _⦋0⦌}
    (hx : IsCompactGenerator.{w} x) (X : StableHomotopy hC)
    (hX : ∀ (n : ℤ) (g : (shiftFunctor (StableHomotopy hC) n).obj (hoObj x) ⟶ X), g = 0) :
    IsZero X := by
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  exact InfinityCat.isZero_of_isCompactGenerator hC (φ := suspensionShiftIso hC)
    (fun _ => Iff.rfl) hx hX

/-- **Equivalences over conservative functors.**  A functor `K` over an equivalence `Φ` that keeps
a universal arrow out of a compact generator is an equivalence. -/
theorem isEquivalence_of_generator_square [UnivLE.{w, u}] [Small.{w} (ULift.{u} ℕ)]
    (hC : IsStableCategory C) (hD : IsStableCategory D) (hE : IsStableCategory E)
    (hCc : SSet.IsCocomplete.{w} C) (hDc : SSet.IsCocomplete.{w} D) (hEc : SSet.IsCocomplete.{w} E)
    [LocallySmall.{w} (hoFunctor.obj C)] {U : D ⟶ C} (hU : SSet.PreservesSmallColimits.{w} U)
    (hUr : IsConservative U) {U' : E ⟶ C'} (hU' : SSet.PreservesSmallColimits.{w} U')
    (hUr' : IsConservative U') {Φ : C ⟶ C'} (hΦ : InfinityCat.IsEquivalence Φ) {K : D ⟶ E}
    {h : D ⊗ Δ[1] ⟶ C'} (h₀ : ι₀ ≫ h = U ≫ Φ) (h₁ : ι₁ ≫ h = K ≫ U')
    (hh : IsInvertibleTransformation h) {x : C _⦋0⦌} (hx : IsCompactGenerator.{w} x) {d : D _⦋0⦌}
    {e : Edge x (U.app _ d)}
    (he : Functor.IsUniversalArrowTo (hoFunctor.map U).toFunctor (M := hoObj x) (N := hoObj d)
      (HomotopyCategory.homMk e.toTruncated))
    {e' : Edge (Φ.app _ x) (U'.app _ (K.app _ d))}
    (he' : Functor.IsUniversalArrowTo (hoFunctor.map U').toFunctor (M := hoObj (Φ.app _ x))
      (N := hoObj (K.app _ d)) (HomotopyCategory.homMk e'.toTruncated))
    (s : Nonempty (Edge.CompStruct (e.map Φ) (MapEdge.component h h₀ h₁ d) e')) :
    InfinityCat.IsEquivalence K := by
  have := hC.quasicategory
  have := hD.quasicategory
  have := hE.quasicategory
  have : Quasicategory C' := hΦ.2.1
  have hC' : IsStableCategory C' := isStableCategory_of_isEquivalence hΦ hC
  have hCc' : SSet.IsCocomplete.{w} C' := hΦ.hasSmallColimits_iff.1 hCc
  have hx' : IsCompactGenerator.{w} (Φ.app _ x) :=
    isCompactGenerator_of_isEquivalence hΦ (Iso.refl _) hx
  have hK : SSet.PreservesSmallColimits.{w} K := by
    refine preservesSmallColimits_of_comp_conservative
      (fun A hA => hasColimitsOfShape_of_isCocomplete hEc hA) hUr' hU' ?_
    exact preservesSmallColimits_of_areNaturallyEquivalent
      (fun A hA => hasColimitsOfShape_of_isCocomplete hCc' hA)
      (PresentableObj.preservesSmallColimits_comp hU hΦ.preservesSmallColimits) ⟨h, h₀, h₁, hh⟩
  have : LocallySmall.{w} (StableHomotopy hC) := ‹_›
  have : (StableHomotopy.map hC hC' Φ).IsEquivalence := StableHomotopy.isEquivalence_map hΦ
  have : LocallySmall.{w} (StableHomotopy hC') :=
    locallySmall_of_faithful (StableHomotopy.map hC hC' Φ).inv
  have := StableHomotopy.hasCoproducts (hC := hC) hCc
  have := StableHomotopy.hasCoproducts (hC := hC') hCc'
  have := StableHomotopy.hasCoproducts (hC := hD) hDc
  have := StableHomotopy.hasCoproducts (hC := hE) hEc
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hD) (hD := hC) hU
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hE) (hD := hC') hU'
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hD) (hD := hE) hK
  have := fun J : Type w => StableHomotopy.preservesCoproducts (hC := hD) (hD := hC) hDc hU J
  have := fun J : Type w => StableHomotopy.preservesCoproducts (hC := hE) (hD := hC') hEc hU' J
  have := fun J : Type w => StableHomotopy.preservesCoproducts (hC := hD) (hD := hE) hDc hK J
  have : (StableHomotopy.map hD hC U).ReflectsIsomorphisms := hUr.reflectsIsomorphisms_hoFunctor
  have : (StableHomotopy.map hE hC' U').ReflectsIsomorphisms :=
    hUr'.reflectsIsomorphisms_hoFunctor
  have hH : (StableHomotopy.map hD hE K).IsEquivalence :=
    Triangulated.isEquivalence_of_universal (L := StableHomotopy.map hD hC U)
      (L' := StableHomotopy.map hE hC' U') he
      (factorsFiniteSums_shift hC hCc hx) (isZero_of_isCompactGenerator hC hx)
      (StableHomotopy.map hD hE K)
      (fun b => bijective_map_of_isUniversalArrow hΦ h₀ h₁ hh he he' s b.as.as)
      he'
      (factorsFiniteSums_shift hC' hCc' hx') (isZero_of_isCompactGenerator hC' hx')
  have hsmall : ∀ (n : ℕ) j, Small.{w} ((∂Δ[n + 1] : SSet.{u}).obj j) := fun n j => inferInstance
  let D' : SSet.QCat.{u} := ⟨D, ‹_›⟩
  let E' : SSet.QCat.{u} := ⟨E, ‹_›⟩
  exact isEquivalence_of_homotopyCategory (C := D') (D := E') (ObjectProperty.homMk K)
    (fun n p => by
      obtain ⟨c, hc⟩ := hDc _ (hsmall n) p
      exact ⟨SSet.coconeCylinder c, SSet.coconeApex c, SSet.ι₀_coconeCylinder c,
        isColimitCocone_of_sset hc⟩)
    (fun n => (preservesSmallColimits_iff K).1 hK _ (hsmall n)) hH

end FurtherTheory
