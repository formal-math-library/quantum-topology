import Canon.Lemmas.InfinityCat.Stable.IdempotentComplete
import Canon.Lemmas.InfinityCat.Stable.PretriangulatedStructure
import Canon.Lemmas.InfinityCat.Stable.SuspensionShift

/-!
# Idempotents split in cocomplete stable infinity-categories

The homotopy category of a stable infinity-category with small colimits is pretriangulated by
cofibre sequences and has countable coproducts, so its idempotents split.

See more: Lurie, *Higher algebra*, Lemma 1.2.4.6.

## Main results

* `InfinityCat.isIdempotentComplete_of_stable`: split idempotents.
-/

universe w u

open CategoryTheory SSet Limits InfinityFoundations

namespace InfinityCat

/-- Idempotents split in the homotopy category of a cocomplete stable infinity-category. -/
theorem isIdempotentComplete_of_stable [UnivLE.{w, u}] {C : SSet.{u}} (hC : IsStableCategory C)
    (hcoc : SSet.IsCocomplete.{w} C) :
    IsIdempotentComplete ((truncation 2).obj C).HomotopyCategory := by
  have := hC.quasicategory
  let : Preadditive (hoFunctor.obj C) := hoPreadditive hC
  let : HasShift (hoFunctor.obj C) ℤ := suspensionHasShift hC
  have : HasZeroObject (hoFunctor.obj C) := hasZeroObject_hoFunctor hC.exists_zero
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive :=
    additive_shiftFunctor_hoFunctor hC
  let : Pretriangulated (hoFunctor.obj C) := cofiberPretriangulated hC (suspensionShiftIso hC)
  let _ : Preadditive ((truncation 2).obj C).HomotopyCategory := ‹Preadditive (hoFunctor.obj C)›
  let _ : HasShift ((truncation 2).obj C).HomotopyCategory ℤ := ‹HasShift (hoFunctor.obj C) ℤ›
  have : HasZeroObject ((truncation 2).obj C).HomotopyCategory := ‹HasZeroObject (hoFunctor.obj C)›
  have : ∀ n : ℤ, (shiftFunctor ((truncation 2).obj C).HomotopyCategory n).Additive :=
    additive_shiftFunctor_hoFunctor hC
  let _ : Pretriangulated ((truncation 2).obj C).HomotopyCategory :=
    ‹Pretriangulated (hoFunctor.obj C)›
  exact isIdempotentComplete_homotopyCategory.{w} hcoc

end InfinityCat
