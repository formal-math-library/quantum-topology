import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.AffineSource
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.Lemmas.InfinityCat.Operators.ColourExact

/-!
# Sums in the monoidal homotopy category of sheaves

Over a field of characteristic zero the monoidal homotopy category of sheaves on a prestack has
sums for which the tensor product and the comparison with the homotopy category are additive, and
pullback is additive for them.

See more: Lurie, *Higher algebra*, Section 1.1.2.

## Main definitions and results

* `LanglandsTheory.Hecke.preadditiveSheafColours`: such sums, chosen.
* `LanglandsTheory.Hecke.additive_pullbackColours`: pullback is additive.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial MonoidalCategory
  Opposite SSet InfinityCat InfinityCat.Operators InfinityFoundations DerivedGeometry
open DerivedGeometry.Prestack
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace LanglandsTheory.Hecke

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) (Y : Prestack k)

/-- Sheaves form a stable infinity-category. -/
theorem isStableCategory_sheaves : IsStableCategory (underlyingSSet (qcohMonoidal hm Y)) :=
  isStableCategory_qcoh Y

/-- Sheaves form a quasicategory. -/
theorem quasicategory_sheaves : Quasicategory (underlyingSSet (qcohMonoidal hm Y)) :=
  (isStableCategory_sheaves hm Y).quasicategory

attribute [local instance] quasicategory_sheaves

/-- The sums of the homotopy category of sheaves. -/
@[reducible] def preadditiveSheaves :
    Preadditive (hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y))) :=
  hoPreadditive (isStableCategory_sheaves hm Y)

attribute [local instance] preadditiveSheaves

/-- The comparison with the monoidal homotopy category. -/
abbrev sheafToColours : hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y)) ⥤
    Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y)) :=
  underlyingToColours (qcohMonoidal hm Y)

/-- Sums for which the tensor product and the comparison are additive. -/
theorem exists_preadditive_sheafColours :
    ∃ _ : Preadditive (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y))),
      MonoidalPreadditive (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y))) ∧
        (sheafToColours hm Y).Additive := by
  have hC := isStableCategory_sheaves hm Y
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  let φ := suspensionShiftIso hC
  let := cofiberPretriangulated hC φ
  obtain ⟨hp, _, _, _, _, hmp, _, L, _, rfl, hL, -⟩ :=
    exists_triangulated_monoidal_of_cocomplete (C := qcohMonoidal hm Y) (isCocomplete_qcoh Y)
      (fun _ hT => preservesColimitsInEachVariable_qcoh_of_field hm Y hT)
      hC.exists_zero φ (fun _ => Iff.rfl)
  exact ⟨hp, hmp, inferInstance⟩

/-- The chosen sums. -/
@[reducible] def preadditiveSheafColours :
    Preadditive (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y))) :=
  (exists_preadditive_sheafColours hm Y).choose

attribute [local instance] preadditiveSheafColours

/-- The tensor product is additive in each variable for the chosen sums. -/
theorem monoidalPreadditive_sheafColours :
    MonoidalPreadditive (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y))) :=
  (exists_preadditive_sheafColours hm Y).choose_spec.1

/-- The comparison is additive for the chosen sums. -/
theorem additive_sheafToColours : (sheafToColours hm Y).Additive :=
  (exists_preadditive_sheafColours hm Y).choose_spec.2

variable {Y} {X : Prestack k} (f : X ⟶ Y)

/-- **Pullback is additive.** -/
theorem additive_pullbackColours :
    (colourMap (C := qcohMonoidal hm Y) (D := qcohMonoidal hm X)
      (isSymMonFunctor_pullback hm f)).Additive := by
  have hY := isStableCategory_sheaves hm Y
  have hX := isStableCategory_sheaves hm X
  let := suspensionHasShift hY
  let := suspensionHasShift hX
  have := hasZeroObject_hoFunctor hY.exists_zero
  have := hasZeroObject_hoFunctor hX.exists_zero
  have := additive_shiftFunctor_hoFunctor hY
  have := additive_shiftFunctor_hoFunctor hX
  let φ := suspensionShiftIso hY
  let ψ := suspensionShiftIso hX
  let := cofiberPretriangulated hY φ
  let := cofiberPretriangulated hX ψ
  let G : hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y)) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hm X)) :=
    (hoFunctor.map (underlyingFunctor (C := qcohMonoidal hm Y) (D := qcohMonoidal hm X)
      (isSymMonFunctor_pullback hm f)).hom).toFunctor
  obtain ⟨_, _⟩ := exists_isTriangulated_of_preservesSmallColimits
    (F := (underlyingFunctor (C := qcohMonoidal hm Y) (D := qcohMonoidal hm X)
      (isSymMonFunctor_pullback hm f)).hom)
    (preservesSmallColimits_underlyingPullback_field f) hX.exists_zero φ ψ hY.exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh Y) fun _ => inferInstance)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  have : G.Additive := inferInstance
  have := additive_sheafToColours hm Y
  have := additive_sheafToColours hm X
  let e₀ : sheafToColours hm Y ⋙ colourMap (C := qcohMonoidal hm Y) (D := qcohMonoidal hm X)
      (isSymMonFunctor_pullback hm f) ≅ G ⋙ sheafToColours hm X :=
    underlyingToColoursIso _
  have : (sheafToColours hm Y).IsEquivalence :=
    isEquivalence_underlyingToColours (qcohMonoidal hm Y)
  let E := (sheafToColours hm Y).asEquivalence
  have : E.functor.Additive := additive_sheafToColours hm Y
  exact Functor.additive_of_iso (Functor.isoWhiskerLeft E.inverse e₀.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.counitIso _ ≪≫
      Functor.leftUnitor _)

end LanglandsTheory.Hecke

end
