/-
The powers of the value of the combinatorial integral at the hump.
-/
import Canon.Lemmas.Checks.Kontsevich.MaximaDependence

/-!
# Powers of the value at the hump

For every associator over a field of characteristic zero the value at the hump has infinite order:
its term of degree two is not `0` modulo isolated chords.

## Main results

* `Kontsevich.ParenthesizedDiagram.humpValue_pow_ne_one`
-/

open ChordDiagram StrandChord Checks.MaximaDependence

namespace Kontsevich.ParenthesizedDiagram

/-- **No power of the value at the hump is `1`**, other than the power `0`. -/
theorem humpValue_pow_ne_one {K : Type*} [Field K] [CharZero K]
    {Φ : CompletedChordAlgebra K (Fin 3)} (hΦ : IsAssociator K Φ) {n : ℕ} (hn : n ≠ 0) :
    humpValue Φ ^ n ≠ 1 := by
  intro h
  have h0 : (Space.Completed.toReduced K 1 (humpValue Φ) 0 : ReducedSpace K 1) = 1 := by
    rw [Space.Completed.toReduced_apply, humpValue_apply_zero hΦ.component_zero,
      Space.toReduced_one]
  have h2 := (crossCoeff_pow_two h0 n).2
  rw [← Space.Completed.toReduced_pow, h, Space.Completed.toReduced_one, Completed.one_apply,
    if_neg two_ne_zero, map_zero, crossCoeff_humpValue hΦ, nsmul_eq_mul] at h2
  exact mul_ne_zero (Nat.cast_ne_zero.2 hn) (by norm_num) h2.symm

end Kontsevich.ParenthesizedDiagram
