import Canon.Lemmas.InfinityCat.FamilyTensor.GlobalSections
import Canon.Lemmas.InfinityCat.FamilyTensor.MappedValues

/-!
# Colours over a point as colours of the member there

For a coCartesian family with parameters and a vertex `c` of the parameters, evaluation at `c`
is an equivalence from the colours over `c` to those of the member at `c`, and the object of the
fibre of a colour is that of its image.

## Main definitions and results

* `InfinityCat.familyOver.memberToFibre`: the member at a point, in the fibre there.
* `InfinityCat.familyOver.exists_pointColours`: the equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.familyOver

open SymmetricMonoidalInfinityCategory Operators

variable {X S P : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}} {f : P ⟶ S} {c : P _⦋0⦌}
  {D : SymmetricMonoidalInfinityCategory.{u}} {t : D.total ⟶ X}
  (sq : IsPullback t D.proj q
    (CartesianMonoidalCategory.lift (SSet.const (f.app _ c)) (𝟙 NFin.{u})))

/-- The member at a point, in the fibre of the objects over `{*, 1}`. -/
def memberToFibre :
    (underlying D.proj : SSet.{u}) ⟶ (fibre (proj q f (NFin.pt 1)) c : SSet.{u}) :=
  Subcomplex.lift
    (pullback.lift ((underlying D.proj).ι ≫ t) (SSet.const c) (by
      rw [Category.assoc, sq.w, ← Category.assoc, fibre_ι_comp, comp_lift, comp_lift, comp_const,
        Category.comp_id, comp_const, const_comp]))
    (range_le_fibre _ _ _ (pullback.lift_snd _ _ _))

/-- Its inclusion, in the total space. -/
theorem memberToFibre_ι_toTotal :
    memberToFibre sq ≫ (fibre (proj q f (NFin.pt 1)) c).ι ≫ toTotal q f (NFin.pt 1) =
      (underlying D.proj).ι ≫ t :=
  (Subcomplex.lift_ι_assoc _ _ _).trans (pullback.lift_fst _ _ _)

variable [Quasicategory S] {hq : IsCoCartesianFamily q}

/-- **Evaluation at a point, on colours.** -/
theorem exists_pointColours :
    ∃ (e : (pointSections hq f c).total ⟶ D.total)
      (he : IsSymmetricMonoidalFunctor (pointSections hq f c) D e),
      (colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
        (ofSymMon he)).IsEquivalence ∧
      colourFibre hq f c = colourFunctor (isOperatorCategory_homotopyIndex _)
        (isOperatorCategory_homotopyIndex _) (ofSymMon he) ⋙ coloursToUnderlying D ⋙
          mapHo (memberToFibre sq) := by
  obtain ⟨e, he, hE, het⟩ := exists_evaluation_point (hq := hq) c sq
  refine ⟨e, he, ?_, ?_⟩
  · let C := pointSections hq f c
    have : (HoCat.functor (underlyingFunctor he)).IsEquivalence := isEquivalence_hoFunctor_map hE
    have hU := isEquivalence_underlyingToColours C
    have hU' := isEquivalence_underlyingToColours D
    have : (HoCat.functor (underlyingFunctor he) ⋙ underlyingToColours D).IsEquivalence :=
      @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ this hU'
    have h₁ : (underlyingToColours C ⋙ colourFunctor (isOperatorCategory_homotopyIndex C)
        (isOperatorCategory_homotopyIndex D) (ofSymMon he)).IsEquivalence :=
      Functor.isEquivalence_of_iso (underlyingToColoursIso he).symm
    exact @Functor.isEquivalence_of_comp_left _ _ _ _ _ _ (underlyingToColours C) _ hU h₁
  · rw [← Functor.assoc, coloursToUnderlying_comp_functor, Functor.assoc, colourFibre]
    refine congrArg (coloursToUnderlying _ ⋙ ·) ?_
    refine Eq.trans ?_ (mapHo_comp (underlyingFunctor he).hom (memberToFibre sq))
    refine congrArg mapHo ?_
    rw [← cancel_mono (fibre (proj q f (NFin.pt 1)) c).ι]
    refine familyOver.hom_ext ?_ ?_
    · simp only [Category.assoc, fibre_ι_comp, comp_const]
    · simp only [Category.assoc]
      rw [memberToFibre_ι_toTotal, ← Category.assoc (underlyingFunctor he).hom,
        show (underlyingFunctor he).hom ≫ (underlying D.proj).ι =
          (underlying (pointSections hq f c).proj).ι ≫ e from underlyingMap_ι e he.1,
        Category.assoc, het, pointEval, Subcomplex.lift_ι_assoc, evalSection, Category.assoc,
        sectionFamily_toTotal]
      rfl

end InfinityCat.familyOver

end
