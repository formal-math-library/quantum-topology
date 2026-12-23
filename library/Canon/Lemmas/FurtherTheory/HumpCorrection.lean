/-
The powers of the integral of the hump, and their action on a strand, in degree two.
-/
import Canon.Jacobi.StrandAlgebra
import Canon.Lemmas.Jacobi.OneComponent
import Canon.Lemmas.Jacobi.ProductLaws
import Canon.Lemmas.Kontsevich.FramedHump
import Canon.Lemmas.Kontsevich.Nu
import Canon.Lemmas.LMO.UnknotClass

/-!
# The correction by the hump in degree two

The integral `Z(H)` of the hump, lifted to framed diagrams, begins with `1 + (X - Θ²) / 24`, where
`X` is the diagram of two crossing chords and `Θ²` that of two chords side by side. The file gives
the terms of its inverse power `-n` up to degree two, and the effect in degree two of a series of
chord diagrams that acts on one of `m` strands by connected sum.

## Main results

* `FurtherTheory.HumpCorrection.inverse_pow_apply_two`: the term of degree two of the power `-n`.
* `FurtherTheory.HumpCorrection.sum_connSum_two`: the action of a series in degree two.
-/

noncomputable section

namespace FurtherTheory.HumpCorrection

open Jacobi ChordDiagram Kontsevich

/-- The power `-n` of the integral of the hump, lifted to framed diagrams, begins with `1`. -/
theorem inverse_pow_apply_zero (n : ℕ) :
    ((Ring.inverse (framedIntegral.toFramed (integral hump)) ^ n) 0 :
      ChordDiagram.Space ℂ 1) = 1 := by
  rw [← framedIntegral_knot_zero]
  exact Space.Completed.pow_apply_zero inverse_framedIntegral_hump_apply_zero n

/-- The power `-n` of the integral of the hump has no term of degree one. -/
theorem inverse_pow_apply_one (n : ℕ) :
    ((Ring.inverse (framedIntegral.toFramed (integral hump)) ^ n) 1 :
      ChordDiagram.Space ℂ 1) = 0 := by
  rw [← framedIntegral_knot_zero, Space.Completed.pow_apply_one
    inverse_framedIntegral_hump_apply_zero, inverse_framedIntegral_hump_apply_one, smul_zero]

/-- The term of degree two of the power `-n` of the integral of the hump is `n / 24` times the
difference of two chords side by side and two crossing chords. -/
theorem inverse_pow_apply_two (n : ℕ) :
    ofChordSpace ℂ ((Ring.inverse (framedIntegral.toFramed (integral hump)) ^ n) 2 :
      ChordDiagram.Space ℂ 1) = ((n : ℂ) / 24) •
      (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords
        - TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords) := by
  rw [← framedIntegral_knot_zero, Space.Completed.pow_apply_two
    inverse_framedIntegral_hump_apply_zero inverse_framedIntegral_hump_apply_one, map_nsmul,
    inverse_framedIntegral_hump_apply_two, map_smul, map_sub, ofChordSpace_of_parallel,
    ofChordSpace_of_cross, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  ring

/-- The integral of the hump, lifted to framed diagrams, begins with `1`, has no term of degree
one, and has in degree two `1/24` times the difference of two crossing chords and two chords side
by side. -/
theorem toFramed_apply_le_two :
    (framedIntegral.toFramed (integral hump) 0 : ChordDiagram.Space ℂ 1) = 1 ∧
      (framedIntegral.toFramed (integral hump) 1 : ChordDiagram.Space ℂ 1) = 0 ∧
      ofChordSpace ℂ (framedIntegral.toFramed (integral hump) 2 : ChordDiagram.Space ℂ 1) =
        (1 / 24 : ℂ) •
          (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords
            - TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords) := by
  rw [← framedIntegral_knot_zero]
  exact ⟨framedIntegral_apply_zero hump 0, framedIntegral_hump_apply_one,
    ofChordSpace_framedIntegral_hump_apply_two⟩

/-- A series of chord diagrams on a circle that begins with `1 + 0` acts on the `i`-th of `m`
strands, in degree two, by adding its term of degree two to the strand. -/
theorem sum_connSum_two {m : ℕ} (i : Fin m) {x : ChordDiagram.Space.Completed ℂ 1}
    (h0 : (x 0 : ChordDiagram.Space ℂ 1) = 1) (h1 : (x 1 : ChordDiagram.Space ℂ 1) = 0)
    (y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 2,
        TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl)
          (ofChordSpace ℂ (x p.1 : ChordDiagram.Space ℂ 1)) (y p.2) =
      y 2 + TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl)
        (ofChordSpace ℂ (x 2 : ChordDiagram.Space ℂ 1)) (y 0) := by
  have h : Finset.HasAntidiagonal.antidiagonal 2 =
      ({(0, 2), (1, 1), (2, 0)} : Finset (ℕ × ℕ)) := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    h0, h1, map_zero, map_zero, LinearMap.zero_apply, zero_add, ofChordSpace_one]
  congr 1
  exact TangleSpace.connSum_empty_left ℂ _ i _ _

/-- On one strand the difference of two chords side by side and two crossing chords is not zero,
nor is any multiple of it by a number that is not zero. -/
theorem smul_connSum_ne_zero {c : ℂ} (hc : c ≠ 0) :
    c • TangleSpace.connSum ℂ (fun _ : Fin 1 => SiteKind.interval) 0 (Or.inl rfl)
      (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords
        - TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords) 1 ≠ 0 :=
  smul_ne_zero hc (TangleSpace.connSum_empty_ne_zero ℂ _ (Or.inl rfl)
    (TangleSpace.of_parallelChords_sub_of_crossedChords_ne_zero ℂ))

end FurtherTheory.HumpCorrection

end
