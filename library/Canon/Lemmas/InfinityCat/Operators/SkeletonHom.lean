import Canon.Lemmas.InfinityCat.Operators.TensorIso
import Canon.Lemmas.InfinityCat.Operators.UnderlyingFunctor
import Canon.Lemmas.InfinityCat.Operators.MonoidalFunctor
import Mathlib.CategoryTheory.Monoidal.Skeleton

/-!
# Classes under a symmetric monoidal equivalence

A symmetric monoidal functor whose underlying map is an equivalence gives an
isomorphism of the monoids of isomorphism classes of objects.

See more: Lurie, *Higher algebra*, Remark 2.1.2.20.

## Main results

* `InfinityCat.Operators.exists_skeletonEquiv`: the isomorphism.
-/

universe u

open CategoryTheory MonoidalCategory SSet Simplicial Opposite

noncomputable section

namespace InfinityCat.Operators

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {F : C.total ⟶ D.total}
  (hF : IsSymMonFunctor C.proj D.proj F)

/-- **The isomorphism of classes of a symmetric monoidal equivalence.** -/
theorem exists_skeletonEquiv (he : IsEquivalence (InfinityCat.underlyingMap F hF.1)) :
    ∃ f : Skeleton (Colours (isOperatorCategory_homotopyIndex C)) ≃*
        Skeleton (Colours (isOperatorCategory_homotopyIndex D)),
      ∀ x : (underlying C.proj : SSet.{u}) _⦋0⦌,
        f (toSkeleton (underlyingColour x)) =
          toSkeleton (underlyingColour ((InfinityCat.underlyingMap F hF.1).app (op ⦋0⦌) x)) := by
  have := isEquivalence_hoFunctor_map he
  have := isEquivalence_underlyingToColours (C := C)
  have := isEquivalence_underlyingToColours (C := D)
  let E := homotopyColours hF
  have hE : (underlyingToColours C ⋙ E).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ (underlyingColoursIso hF)
      (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ ‹_› ‹_›)
  have hout : ∀ Y : Colours (isOperatorCategory_homotopyIndex C),
      Nonempty ((toSkeleton Y).out ≅ Y) := fun Y =>
    toSkeleton_eq_toSkeleton_iff.1 (toSkeleton Y).out_eq
  have : E.IsEquivalence := Functor.isEquivalence_of_comp_left (underlyingToColours C) E
  let f : Skeleton (Colours (isOperatorCategory_homotopyIndex C)) →*
      Skeleton (Colours (isOperatorCategory_homotopyIndex D)) :=
    { toFun := fun q => toSkeleton (E.obj q.out)
      map_one' := toSkeleton_eq_toSkeleton_iff.2 ⟨E.mapIso (hout (𝟙_ _)).some ≪≫
        (Functor.Monoidal.εIso E).symm⟩
      map_mul' := fun a b =>
        (toSkeleton_eq_toSkeleton_iff.2 ⟨E.mapIso (hout (a.out ⊗ b.out)).some ≪≫
          (Functor.Monoidal.μIso E _ _).symm⟩).trans (Skeleton.toSkeleton_tensorObj _ _) }
  refine ⟨MulEquiv.ofBijective f ⟨fun a b h => ?_, fun d => ⟨toSkeleton (E.objPreimage d.out), ?_⟩⟩,
    fun x => ?_⟩
  · obtain ⟨i⟩ := toSkeleton_eq_toSkeleton_iff.1 h
    exact a.out_eq.symm.trans ((toSkeleton_eq_toSkeleton_iff.2 ⟨E.preimageIso i⟩).trans b.out_eq)
  · exact (toSkeleton_eq_toSkeleton_iff.2
      ⟨E.mapIso (hout _).some ≪≫ E.objObjPreimageIso d.out⟩).trans d.out_eq
  · exact toSkeleton_eq_toSkeleton_iff.2 ⟨E.mapIso (hout (underlyingColour x)).some ≪≫
      ((underlyingColoursIso hF).app (Truncated.HomotopyCategory.mk x)).symm⟩

end InfinityCat.Operators

end
