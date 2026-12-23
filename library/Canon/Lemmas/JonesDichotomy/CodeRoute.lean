import Canon.Lemmas.JonesDichotomy.CodeOps

/-!
# The order of the two blocks of a code operator

The equality and the disjunction of two blocks are diagonal operators whose weights are
symmetric in the two bits (`JonesDichotomy.gE_comm`, `JonesDichotomy.gO_comm`), so the operator
does not depend on the order in which the two blocks are named
(`JonesDichotomy.placeDiag_comm`). Routing such an operator through neighbouring blocks names
the lower block first; these statements bring a pair of blocks given in the other order to that
form. They hold over any field.
-/

namespace JonesDichotomy

variable {K : Type*} [Field K]

/-- The diagonal operator of two blocks with a symmetric weight does not depend on the order of
the blocks. -/
theorem placeDiag_comm (B a b : ℕ) {G : Bool → Bool → K} (hG : ∀ x y, G x y = G y x) :
    placeDiag B a b G = placeDiag B b a G := by
  unfold placeDiag
  refine congrArg Matrix.diagonal (funext fun s => ?_)
  by_cases h : a < B ∧ b < B
  · rw [dif_pos h, dif_pos ⟨h.2, h.1⟩, hG]
  · rw [dif_neg h, dif_neg fun h' => h ⟨h'.2, h'.1⟩]

/-- The weight of the equality operator is symmetric. -/
theorem gE_comm (δ : K) (x y : Bool) : gE δ x y = gE δ y x := by
  cases x <;> cases y <;> rfl

/-- The weight of the disjunction operator is symmetric. -/
theorem gO_comm (δ : K) (x y : Bool) : gO δ x y = gO δ y x := by
  cases x <;> cases y <;> rfl

end JonesDichotomy
