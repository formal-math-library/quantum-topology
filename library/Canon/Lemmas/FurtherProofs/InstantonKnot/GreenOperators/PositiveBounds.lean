/-
Positive bounds from other ones.
-/
import Mathlib.Data.Real.Basic

/-!
# Positive bounds

A statement holds for some positive number if it follows from statements which do.

## Main results

* `FurtherProofs.InstantonKnot.exists_pos_imp`: from one statement.
* `FurtherProofs.InstantonKnot.exists_pos_imp₂`: from two statements, with the smaller bound.
-/

namespace FurtherProofs.InstantonKnot

variable {p p' q : ℝ → Prop}

/-- **A positive bound** from another statement with the same bound. -/
theorem exists_pos_imp (h : ∃ ε > 0, p ε) (hq : ∀ ε, p ε → q ε) : ∃ ε > 0, q ε :=
  h.imp fun ε h => ⟨h.1, hq ε h.2⟩

/-- **A positive bound** from two statements: the smaller of their bounds. -/
theorem exists_pos_imp₂ (h : ∃ ε > 0, p ε) (h' : ∃ ε > 0, p' ε)
    (hq : ∀ ε ε', p ε → p' ε' → q (min ε ε')) : ∃ ε > 0, q ε :=
  let ⟨ε, hε, h⟩ := h
  let ⟨ε', hε', h'⟩ := h'
  ⟨min ε ε', lt_min hε hε', hq ε ε' h h'⟩

end FurtherProofs.InstantonKnot
