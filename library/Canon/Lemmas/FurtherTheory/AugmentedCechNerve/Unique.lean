import Canon.InfinityCat.AugmentedCechNerve
import Canon.Lemmas.FurtherTheory.AugmentedCechNerve.PowerFunctorUnique
import Canon.Lemmas.InfinityCat.AugmentedReverse
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CompactObjects.CompactVertices
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Augmented Čech nerves are unique up to natural equivalence

Two augmented Čech nerves of one morphism of a quasicategory come from power functors of one
object of the slice over its target, which are naturally equivalent; so the nerves are, and
dually the conerves.

## Main results

* `FurtherTheory.AugmentedCechNerve.areNaturallyEquivalent_of_isAugmentedCechNerve`
* `FurtherTheory.AugmentedCechNerve.areNaturallyEquivalent_of_isAugmentedCechConerve`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace FurtherTheory.AugmentedCechNerve

variable {C : SSet.{u}} [Quasicategory C]

/-- **An augmented Čech nerve is determined by its morphism up to natural equivalence.** -/
theorem areNaturallyEquivalent_of_isAugmentedCechNerve {c d : C _⦋0⦌} {f : Edge c d}
    {X Y : nerve (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ) ⟶ C}
    (hX : IsAugmentedCechNerve f X) (hY : IsAugmentedCechNerve f Y) :
    AreNaturallyEquivalent X Y := by
  obtain ⟨F, hF, hFX⟩ := hX
  obtain ⟨G, hG, hGY⟩ := hY
  have := quasicategory_altSliceOver d
  exact hFX.symm.trans
    ((((areNaturallyEquivalent_of_isPowerFunctor hF hG).comp_left _).comp_right _).trans hGY)

/-- **An augmented Čech conerve is determined by its morphism up to natural equivalence.** -/
theorem areNaturallyEquivalent_of_isAugmentedCechConerve {a b : C _⦋0⦌} {f : Edge a b}
    {X Y : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ C}
    (hX : IsAugmentedCechConerve f X) (hY : IsAugmentedCechConerve f Y) :
    AreNaturallyEquivalent X Y := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have h := ((areNaturallyEquivalent_of_isAugmentedCechNerve (C := C.op) hY hX).op.comp_left
    augmentedReverse).comp_right (opFunctorCompOpFunctorIso.hom.app C)
  simpa only [Category.assoc, augmentedReverse_oppositeAugmentedObject] using! h

end FurtherTheory.AugmentedCechNerve
