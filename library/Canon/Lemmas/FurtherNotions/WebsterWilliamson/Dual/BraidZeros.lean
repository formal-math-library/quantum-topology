import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SmoothZeros
import Canon.StatementNotions.WebsterWilliamson.OpenCell
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# The closures of the strata of a closed braid are smooth

The closure of a stratum is where the entries below the diagonal of some of the crossings are zero.
The other entries are free there, as long as the matrices are invertible.

## Main results

* `FurtherNotions.WebsterWilliamson.hasSmoothZeros_letter`
-/

open WebsterWilliamson QuotientStack

namespace FurtherNotions.WebsterWilliamson

/-- The closures of the strata of a closed braid are smooth. -/
theorem hasSmoothZeros_letter {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k]
    (T : Set (Fin w.length)) : HasSmoothZeros (braidStack.letter w k '' T) := by
  refine hasSmoothZeros_of_lift fun A _ _ I hI y hy ↦ ?_
  obtain ⟨s, hs, hs₀⟩ : ∃ s : A ⧸ I → A, (∀ a, Ideal.Quotient.mk I (s a) = a) ∧ s 0 = 0 := by
    classical
    choose s hs using Ideal.Quotient.mk_surjective (I := I)
    exact ⟨Function.update s 0 0, fun a ↦ by by_cases h : a = 0 <;> simp [h, hs], by simp⟩
  let M (a) := ((y : LevelMatrices w (A ⧸ I)) a).1.1
  have hM (a) : (Ideal.Quotient.mk I).mapMatrix ((M a).map s) = M a := Matrix.ext fun _ _ ↦ hs _
  have h (a) : IsUnit ((M a).map s).det := by
    refine (IsNilpotent.isUnit_quotient_mk_iff ⟨2, hI⟩).1 ?_
    rw [RingHom.map_det, hM]
    exact (Matrix.isUnit_iff_isUnit_det _).1 ((y : LevelMatrices w (A ⧸ I)) a).1.isUnit
  let z : LevelMatrices w A := fun a ↦ ⟨.mk'' _ (h a), fun p q hpq ↦
    (congrArg s (((y : LevelMatrices w (A ⧸ I)) a).2 p q hpq)).trans hs₀⟩
  refine ⟨z, funext fun a ↦ Subtype.ext (Units.ext (hM a)), ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact (congrArg s (hy _ ⟨a, ha, rfl⟩)).trans hs₀

end FurtherNotions.WebsterWilliamson
