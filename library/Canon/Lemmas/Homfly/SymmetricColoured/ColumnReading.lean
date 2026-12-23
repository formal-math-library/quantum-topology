/-
The transposed readings of rows and columns.
-/
import Canon.Combinatorics.Young.Diagram
import Canon.Hecke.JonesWenzl
import Canon.Lemmas.Garside.PermBraid

/-!
# The transposed readings of rows and columns

For a diagram with one row and for its column the transposed reading is the reading, and the
positive braid of the identity permutation is trivial.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.transposeReading_row`, `Homfly.SymColour.transposeReading_column`: the
  readings;
* `Homfly.SymColour.positivePermBraid_one'`: the braid of the identity.
-/

noncomputable section

open Braid

namespace Homfly.SymColour

/-- For a single row the transposed reading is the reading. -/
theorem transposeReading_row {μ : YoungDiagram} (hμ : ∀ c ∈ μ, c.1 = 0) {n : ℕ}
    (h : μ.cells.card = n) : μ.transposeReading h = 1 := by
  have hmono : StrictMono (μ.transposeReading h) := by
    intro a b hab
    have hlt : ((μ.readingEquiv h a : ℕ ×ₗ ℕ)) < (μ.readingEquiv h b : ℕ ×ₗ ℕ) :=
      Subtype.coe_lt_coe.2 ((μ.readingEquiv h).strictMono hab)
    have hcell : ∀ x, (ofLex (μ.readingEquiv h x : ℕ ×ₗ ℕ)) ∈ μ := fun x => by
      have := (μ.readingEquiv h x).2
      simpa using this
    simp only [YoungDiagram.transposeReading, Equiv.trans_apply, OrderIso.coe_toEquiv,
      OrderIso.lt_iff_lt]
    show (toLex ((ofLex (μ.readingEquiv h a : ℕ ×ₗ ℕ)).swap) : ℕ ×ₗ ℕ) <
      toLex ((ofLex (μ.readingEquiv h b : ℕ ×ₗ ℕ)).swap)
    rw [← toLex_ofLex (μ.readingEquiv h a : ℕ ×ₗ ℕ), ← toLex_ofLex (μ.readingEquiv h b : ℕ ×ₗ ℕ),
      Prod.Lex.toLex_lt_toLex] at hlt
    rw [Prod.Lex.toLex_lt_toLex, Prod.fst_swap, Prod.fst_swap, Prod.snd_swap, Prod.snd_swap]
    rcases hlt with h1 | ⟨-, h2⟩
    · rw [hμ _ (hcell a), hμ _ (hcell b)] at h1
      exact absurd h1 (lt_irrefl 0)
    · exact Or.inl h2
  exact Equiv.ext fun a => congrFun ((hmono.range_inj strictMono_id).1 (by
    rw [Set.range_id]; exact (Equiv.range_eq_univ _))) a

/-- For a single row the transposed reading of the column is the reading. -/
theorem transposeReading_column {μ : YoungDiagram} (hμ : ∀ c ∈ μ, c.1 = 0) {n : ℕ}
    (h : μ.transpose.cells.card = n) : μ.transpose.transposeReading h = 1 := by
  have hmono : StrictMono (μ.transpose.transposeReading h) := by
    intro a b hab
    have hlt : ((μ.transpose.readingEquiv h a : ℕ ×ₗ ℕ)) < (μ.transpose.readingEquiv h b : ℕ ×ₗ ℕ) :=
      Subtype.coe_lt_coe.2 ((μ.transpose.readingEquiv h).strictMono hab)
    have hcell : ∀ x, (ofLex (μ.transpose.readingEquiv h x : ℕ ×ₗ ℕ)).2 = 0 := fun x => by
      have h1 := (μ.transpose.readingEquiv h x).2
      have h2 : (ofLex (μ.transpose.readingEquiv h x : ℕ ×ₗ ℕ)) ∈ μ.transpose := by simpa using h1
      exact hμ _ (YoungDiagram.mem_transpose.1 h2)
    simp only [YoungDiagram.transposeReading, Equiv.trans_apply, OrderIso.coe_toEquiv,
      OrderIso.lt_iff_lt]
    show (toLex ((ofLex (μ.transpose.readingEquiv h a : ℕ ×ₗ ℕ)).swap) : ℕ ×ₗ ℕ) <
      toLex ((ofLex (μ.transpose.readingEquiv h b : ℕ ×ₗ ℕ)).swap)
    rw [← toLex_ofLex (μ.transpose.readingEquiv h a : ℕ ×ₗ ℕ),
      ← toLex_ofLex (μ.transpose.readingEquiv h b : ℕ ×ₗ ℕ), Prod.Lex.toLex_lt_toLex] at hlt
    rw [Prod.Lex.toLex_lt_toLex, Prod.fst_swap, Prod.fst_swap, Prod.snd_swap, Prod.snd_swap]
    rcases hlt with h1 | ⟨-, h2⟩
    · exact Or.inr ⟨(hcell a).trans (hcell b).symm, h1⟩
    · rw [hcell a, hcell b] at h2
      exact absurd h2 (lt_irrefl 0)
  exact Equiv.ext fun a => congrFun ((hmono.range_inj strictMono_id).1 (by
    rw [Set.range_id]; exact (Equiv.range_eq_univ _))) a

/-- The positive braid of the identity is trivial. -/
theorem positivePermBraid_one' : ∀ n : ℕ, Hecke.positivePermBraid (1 : Equiv.Perm (Fin n)) = 1
  | 0 => rfl
  | m + 1 => by
    have hlen : Garside.Perm.invCount (1 : Equiv.Perm (Fin (m + 1))) = 0 := by
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ hx => ?_)
      exact absurd hx.1 (not_lt.2 hx.2.le)
    have h := (Garside.Perm.exists_isReduced (1 : Equiv.Perm (Fin (m + 1)))).choose_spec
    have h0 : (Garside.Perm.exists_isReduced (1 : Equiv.Perm (Fin (m + 1)))).choose = [] :=
      List.length_eq_zero_iff.1 (by rw [← h.2, h.1]; exact hlen)
    rw [Hecke.positivePermBraid, Garside.Perm.permBraid]
    rw [h0]
    rfl

end Homfly.SymColour
