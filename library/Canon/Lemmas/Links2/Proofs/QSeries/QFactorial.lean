import Canon.Lemmas.QuiverSeries.Efimov
import Canon.Algebra.BigOperators.QPochhammer

/-!
# The denominators of the motivic series of a quiver

The proof of Efimov's theorem divides by `QuiverSeries.qFactorial q n = (q² ; q²) n`.  This is the
official q-Pochhammer symbol `qPochhammerSelf` at the square of `q`.

## Main results

* `Published2.Links.QSeries.qFactorial_eq`: the proof's factorial at a unit `q` of a field is the
  official symbol at `q ^ 2`.
* `Published2.Links.QSeries.qPochhammerSelf_eq_qFactorial_iff`: the official symbols of `x` and the
  factorials of `q` agree for all `n` only for `x = q ^ 2`.
-/

namespace Published2.Links.QSeries

variable {K : Type*} [Field K]

/-- The proof's factorial at a unit `q` of a field and the official q-Pochhammer symbol at the
square of `q` are the same element of the field, for every `n`. -/
theorem qFactorial_eq (q : Kˣ) (n : ℕ) :
    QuiverSeries.qFactorial q n = qPochhammerSelf ((q : K) ^ 2) n := by
  induction n with
  | zero => simp [QuiverSeries.qFactorial, qPochhammerSelf]
  | succ n ih =>
    rw [QuiverSeries.qFactorial, qPochhammerSelf] at ih ⊢
    rw [Finset.prod_range_succ, ih, Finset.prod_Icc_succ_top (by omega), pow_mul]

/-- The square of `q` is the only argument at which the official q-Pochhammer symbols are the
factorials of the proof at `q`. -/
theorem qPochhammerSelf_eq_qFactorial_iff (q : Kˣ) (x : K) :
    (∀ n, qPochhammerSelf x n = QuiverSeries.qFactorial q n) ↔ x = (q : K) ^ 2 := by
  refine ⟨fun h => ?_, fun h n => by rw [h, qFactorial_eq]⟩
  have h1 := h 1
  rw [qFactorial_eq] at h1
  simpa [qPochhammerSelf] using h1

end Published2.Links.QSeries
