/-
The standard vectors of a basis with a tight vector.
-/
import Canon.Lemmas.Greene.Tight.Shapes
import Canon.Lemmas.Greene.VertexBasis.Standard

/-!
# The vectors of a standard basis with a tight vector

The tight vector and the just right ones beside it, as combinations of segments.

## Main statements

* `Greene.Tight.stdVec_tight`, `Greene.Tight.JustRightExcept.stdVec_eq`: the vectors.
-/

namespace Greene.Tight

open Finset Gappy

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {low : ℕ → ℕ} {T : Idx n}

/-- The tight vector. -/
theorem stdVec_tight (hT : IsTightAt σ T) :
    stdVec σ ((T : Fin (n + 1)) : ℕ) =
      unit 0 + seg 0 ((T : Fin (n + 1)) : ℕ) - unit ((T : Fin (n + 1)) : ℕ) :=
  stdVec_eq_of_isTightAt (Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.2 T.2))
    (Nat.lt_succ_iff.1 (T : Fin (n + 1)).isLt) hT

/-- A vector other than the tight one. -/
theorem JustRightExcept.stdVec_eq
    (hJ : JustRightExcept (supports σ) low ((T : Fin (n + 1)) : ℕ) n)
    (hnt : ∀ i : Idx n, i ≠ T → ¬ IsTightAt σ i) {j : ℕ} (h1 : 1 ≤ j) (hjn : j ≤ n)
    (hjt : j ≠ ((T : Fin (n + 1)) : ℕ)) : stdVec σ j = seg (low j) j - unit j :=
  stdVec_eq_of_supports hjn
    (hnt (idx j ⟨h1, hjn⟩) fun e => hjt (congrArg (fun x : Idx n => ((x : Fin (n + 1)) : ℕ)) e))
    (hJ j h1 hjn hjt).2

/-- A vector of norm two other than the tight one. -/
theorem JustRightExcept.stdVec_eq_stepVec
    (hJ : JustRightExcept (supports σ) low ((T : Fin (n + 1)) : ℕ) n)
    (hnt : ∀ i : Idx n, i ≠ T → ¬ IsTightAt σ i) {j : ℕ} (h1 : 1 ≤ j) (hjn : j ≤ n)
    (hjt : j ≠ ((T : Fin (n + 1)) : ℕ)) (hs : low j + 1 = j) : stdVec σ j = stepVec j := by
  rw [hJ.stdVec_eq hnt h1 hjn hjt, stepVec, show low j = j - 1 by omega]
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, seg_self_succ]

end Greene.Tight
