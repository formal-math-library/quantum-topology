import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.Lemmas.InfinityCat.LocalObjects.HomotopyLifting
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.SSet.JoyalHorn.Dual

/-!
# Reversed left fibrations lift homotopies from the end `1`

Reversing the simplices turns the left horns into the right ones, so the opposite of a left
fibration is a right fibration, and right fibrations lift homotopies from the end `1`.

## Main results

* `InfinityCat.isRightFibration_op`
* `InfinityCat.liftsHomotopiesFromOne_op`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X B : SSet.{u}} {q : X ⟶ B}

/-- The opposite of a left fibration is a right fibration. -/
theorem isRightFibration_op (hq : leftFibrations q) : IsRightFibration (opFunctor.map q) := by
  intro n i hi σ₀ τ h
  have hl : HasLiftingProperty
      (Λ[n + 1, i.rev] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι q :=
    hq _ ⟨i.rev, by simpa [← Fin.rev_zero] using Fin.rev_lt_rev.2 hi⟩
  have : opFunctor.{u}.IsEquivalence := opEquivalence.{u}.isEquivalence_functor
  have : HasLiftingProperty (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
      (opFunctor.map q) := by
    refine (HasLiftingProperty.iff_of_arrow_iso_left
      (JoyalHorn.opHornArrowIso i.rev ≪≫ eqToIso (by rw [Fin.rev_rev])) _).1 ?_
    refine ⟨fun {a b} sq => ?_⟩
    have sq' : CommSq (opFunctor.preimage a)
        (Λ[n + 1, i.rev] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι q (opFunctor.preimage b) :=
      ⟨opFunctor.map_injective (by simpa using sq.w)⟩
    refine ⟨⟨⟨opFunctor.map sq'.lift, ?_, ?_⟩⟩⟩
    · rw [← Functor.map_comp, sq'.fac_left, Functor.map_preimage]
    · rw [← Functor.map_comp, sq'.fac_right, Functor.map_preimage]
  have sq : CommSq σ₀ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι (opFunctor.map q) τ :=
    ⟨h⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- The opposite of a left fibration lifts homotopies from the end `1`. -/
theorem liftsHomotopiesFromOne_op (hq : leftFibrations q) :
    LiftsHomotopiesFromOne (opFunctor.map q) := by
  intro C A H g f hg hf hgf
  obtain ⟨L, hL, hLA, hL₁⟩ := exists_homotopy_lift (isRightFibration_op hq) A.ι H g f hg hf hgf.symm
  exact ⟨L, hLA, hL₁, hL⟩

end InfinityCat
