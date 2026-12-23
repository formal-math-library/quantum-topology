/-
The term of degree two of the powers of the inverse of the integral of the hump.
-/
import Canon.Lemmas.Kontsevich.StringLinkTerms
import Canon.Lemmas.Kontsevich.FramedHump
import Canon.Lemmas.LMO.UnknotClass

/-!
# The term of degree two of the normalisation

The series `Z^fr(H) ^ (-n)` of the hump has in degree two `n / 24` times two chords side by side
minus two crossing chords, and the normalisation of a strand inserts this term.

## Main results

* `Kontsevich.stringLinkIntegral.humpPower_apply_two`: the term of degree two of `humpPower`.
* `Kontsevich.stringLinkIntegral.normalize_apply_two`: the effect of the normalisation in degree
  two.
-/

noncomputable section

namespace Kontsevich.stringLinkIntegral

open Jacobi ChordDiagram

variable {m : ℕ}

/-- The term of degree two of `Z^fr(H) ^ (-n)`: `n / 24` times two chords side by side minus two
crossing chords. -/
theorem humpPower_apply_two (n : ℕ) :
    humpPower n 2 = ((n : ℂ) / 24) •
      (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords
        - TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords) := by
  rw [humpPower, ← framedIntegral_knot_zero,
    Space.Completed.pow_apply_two inverse_framedIntegral_hump_apply_zero
      inverse_framedIntegral_hump_apply_one, map_nsmul,
    inverse_framedIntegral_hump_apply_two, map_smul, map_sub, ofChordSpace_of_parallel,
    ofChordSpace_of_cross, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  ring

/-- In degree two the normalisation adds the term of degree two of the inverse power of the
integral of the hump, inserted into the term of degree zero. -/
theorem normalize_apply_two (i : Fin m) (n : ℕ)
    (y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    normalize i n y 2 = y 2 +
      TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl)
        (humpPower n 2) (y 0) := by
  unfold normalize
  have h : Finset.HasAntidiagonal.antidiagonal 2 =
      ({(0, 2), (1, 1), (2, 0)} : Finset (ℕ × ℕ)) := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    humpPower_apply_zero, humpPower_apply_one, map_zero, LinearMap.zero_apply, zero_add]
  congr 1
  exact TangleSpace.connSum_empty_left ℂ _ i _ _

end Kontsevich.stringLinkIntegral

end
