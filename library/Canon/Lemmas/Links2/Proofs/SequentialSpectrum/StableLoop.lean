/-
Loops that die, or come from the source of a map of spectra, after suspensions.
-/
import Canon.Lemmas.CobordismProgram.StableGluing.Loops
import Canon.Lemmas.Links2.StableLoop

/-!
# Stable properties of loops

The proofs on the gluing of weak equivalences of spectra define inductively when a loop in a level
of a spectrum dies after suspensions, and when it lifts along a map of spectra after suspensions.
These are the official notions, which take a number of suspensions at once.

## Main results

* `Published2.Links.SequentialSpectrum.suspend_eq`: one suspension of a loop.
* `Published2.Links.SequentialSpectrum.nullStably_iff`: loops that die.
* `Published2.Links.SequentialSpectrum.liftsLoop_iff`: loops that lift.
-/

universe u

open CategoryTheory Published2.StableLoop
open CobordismProgram.StableGluing hiding suspend

namespace Published2.Links.SequentialSpectrum

variable {X Y : _root_.SequentialSpectrum.{u}} {k m : ℕ}

/-- The proofs suspend any map of a cube into a level of a spectrum.  On loops, this is the passage
from `j` suspensions to `j + 1`. -/
theorem suspend_eq (γ : GenLoop (Fin m) (X.space k) (X.base k)) (j : ℕ) :
    CobordismProgram.StableGluing.suspend (suspend γ j) = suspend γ (j + 1) :=
  rfl

/-- A loop dies after suspensions, in the inductive sense of the proofs, exactly when it is stably
null. -/
theorem nullStably_iff (γ : GenLoop (Fin m) (X.space k) (X.base k)) :
    NullStably k m γ ↔ IsNull γ := by
  refine ⟨fun h => ?_, fun ⟨j, hj⟩ => ?_⟩
  · induction h with
    | null h => exact ⟨0, h⟩
    | @suspended k m γ _ ih =>
      obtain ⟨j, hj⟩ := ih
      exact ⟨j + 1, (suspend_suspendLoop (fun _ _ δ => GenLoop.Homotopic δ GenLoop.const) γ j).1 hj⟩
  · have h : NullStably (k + j) (m + j) (suspend γ j) := .null hj
    clear hj
    induction j with
    | zero => exact h
    | succ j ih => exact ih (.suspended h)

/-- A loop is an image after suspensions, in the inductive sense of the proofs, exactly when it
lifts stably. -/
theorem liftsLoop_iff (f : X ⟶ Y) (γ : GenLoop (Fin m) (Y.space k) (Y.base k)) :
    LiftsLoop f k m γ ↔ Lifts f γ := by
  refine ⟨fun h => ?_, fun ⟨j, δ, hj⟩ => ?_⟩
  · induction h with
    | lifted δ h => exact ⟨0, δ, h⟩
    | @suspended k m γ _ ih =>
      obtain ⟨j, hj⟩ := ih
      exact ⟨j + 1, (suspend_suspendLoop (fun k m β => ∃ δ : GenLoop (Fin m) (X.space k) (X.base k),
        GenLoop.Homotopic (f.mapLoop k δ) β) γ j).1 hj⟩
  · have h : LiftsLoop f (k + j) (m + j) (suspend γ j) := .lifted δ hj
    clear hj δ
    induction j with
    | zero => exact h
    | succ j ih => exact ih (.suspended h)

end Published2.Links.SequentialSpectrum
