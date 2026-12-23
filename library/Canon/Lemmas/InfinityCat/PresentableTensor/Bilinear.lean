import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.PresentableTensor.Generating

/-!
# Maps of two variables determined on the products of generating parts

If the colimit preserving maps out of `C` are determined on `i : J ⟶ C` and those out of `D` on
`i' : J' ⟶ D`, the maps `C ⊗ D ⟶ E` that preserve colimits in each variable are determined on
`J ⊗ J'`: by currying they are the colimit preserving maps from `C` to colimit preserving maps
from `D` to `E`, and the latter embed into the maps `J' ⟶ E`.

See more: Lurie, *Higher algebra*, Proposition 4.8.1.17 and Remark 4.8.1.6.

## Main results

* `InfinityCat.curryFunctors_pre_map_pre_uncurryFunctors`: currying and restriction commute.
* `InfinityCat.isDeterminedOn_separatelyCocontinuousMaps`: the result.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

variable {C D E J J' : SSet.{u}}

/-- Restriction in each variable of curried maps is restriction along the product. -/
theorem curryFunctors_pre_map_pre_uncurryFunctors (i : J ⟶ C) (i' : J' ⟶ D) :
    curryFunctors C D E ≫ (pre i).app ((ihom D).obj E) ≫ (ihom J).map ((pre i').app E) ≫
        uncurryFunctors J J' E = (pre (i ⊗ₘ i')).app E := by
  refine MonoidalClosed.uncurry_injective ?_
  have hc := uncurry_uncurry_comp_curryFunctors (C := C) (D := D) (𝟙 ((ihom (C ⊗ D)).obj E))
  rw [Category.id_comp] at hc
  rw [← Category.assoc (curryFunctors C D E), ← Category.assoc, uncurry_comp_uncurryFunctors,
    MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_pre,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
    whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq, whisker_exchange_assoc,
    ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_natural_left, hc, MonoidalClosed.uncurry_eq]
  ext m ⟨⟨a, b⟩, t⟩
  rfl

variable [Quasicategory C] [Quasicategory D] [Quasicategory E]

/-- Restriction along `i ⊗ₘ i'` of the maps preserving colimits in each variable is, after
currying, restriction along `i` followed by restriction along `i'` of the values. -/
theorem exists_restrictionOn_tensor_eq
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E)
    (i : J ⟶ C) (i' : J' ⟶ D) :
    ∃ e : (fullSubcomplex _ (separatelyCocontinuousMaps.{w} C D E) : SSet.{u}) ≅
        (fullSubcomplex _ (cocontinuousMaps.{w} C
          (fullSubcomplex _ (cocontinuousMaps.{w} D E) : SSet.{u})) : SSet.{u}),
      e.hom ≫ restrictionOn i (cocontinuousMaps.{w} C
          (fullSubcomplex _ (cocontinuousMaps.{w} D E) : SSet.{u})) ≫
        (ihom J).map (restrictionOn i' (cocontinuousMaps.{w} D E)) ≫ uncurryFunctors J J' E =
      restrictionOn (i ⊗ₘ i') (separatelyCocontinuousMaps.{w} C D E) := by
  obtain ⟨⟨e, he⟩⟩ := nonempty_separatelyCocontinuousIso C D E hE
  refine ⟨e, ?_⟩
  simp only [restrictionOn, Functor.map_comp, Category.assoc]
  rw [← NatTrans.naturality_assoc, reassoc_of% he]
  exact congrArg (_ ≫ ·) (curryFunctors_pre_map_pre_uncurryFunctors i i')

/-- **Maps preserving colimits in each variable are determined on products of generating
parts.** -/
theorem isDeterminedOn_separatelyCocontinuousMaps
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E)
    (i : J ⟶ C) (i' : J' ⟶ D) (hi' : IsDeterminedOn i' (cocontinuousMaps.{w} D E))
    (hi : IsDeterminedOn i (cocontinuousMaps.{w} C
      (fullSubcomplex _ (cocontinuousMaps.{w} D E) : SSet.{u}))) :
    IsDeterminedOn (i ⊗ₘ i') (separatelyCocontinuousMaps.{w} C D E) := by
  obtain ⟨e, he⟩ := exists_restrictionOn_tensor_eq hE i i'
  have : IsIso (uncurryFunctors J J' E) :=
    inferInstanceAs (IsIso (curryFunctorsIso J J' E).inv)
  rw [IsDeterminedOn, ← he]
  exact (isEquivalence_of_isIso e.hom).isFullEmbedding.1.comp (IsFullEmbedding.comp hi
    ((IsFullEmbedding.ihom_map J hi').comp (isEquivalence_of_isIso _).isFullEmbedding.1))

end InfinityCat
