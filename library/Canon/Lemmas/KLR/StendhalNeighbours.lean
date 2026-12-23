/-
Neighbouring black strands of a Stendhal triple, after Webster, Knot invariants and higher
representation theory, §4.
-/
import Canon.KLR.StendhalDiagram

/-!
# Neighbouring strands and the generators of `T̃̃`

Two black strands with no red strand between them are neighbours in a black block, so the
generators of the algebra of Stendhal diagrams are local pictures.

## Main statements

* `KLR.StendhalTriple.neighbours_of_adjacent`, `KLR.StendhalTriple.adjacent_of_neighbours`.
-/

universe u

namespace KLR.StendhalTriple

open KLRAlgebra (hi)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- Two black strands with no red strand between them are consecutive in a black block. -/
theorem neighbours_of_adjacent {s : StendhalTriple lam ν} {a : Fin (Multiset.card ν - 1)}
    (h : s.Adjacent a) : StendhalDiagram.Neighbours s a := by
  classical
  have hhi : ((hi a : Fin (Multiset.card ν)) : ℕ) = a + 1 := rfl
  have ha : (a : ℕ) + 1 < Multiset.card ν := by
    have := a.isLt
    omega
  have hex : ∃ m, (a : ℕ) < s.blockStart (m + 1) := by
    refine ⟨l, ?_⟩
    rw [blockStart, dif_neg (lt_irrefl l)]
    omega
  have hm : Nat.find hex < l + 1 := Nat.lt_succ_of_le <| Nat.find_le <| by
    rw [blockStart, dif_neg (lt_irrefl l)]
    omega
  obtain ⟨hstart, hend⟩ :
      s.blockStart (Nat.find hex) ≤ a ∧ (a : ℕ) + 1 < s.blockStart (Nat.find hex + 1) := by
    constructor
    · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
      · rw [h0, blockStart]
        omega
      · have := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
        rw [Nat.sub_add_cancel h0] at this
        omega
    · have h1 := Nat.find_spec hex
      rw [blockStart] at h1 ⊢
      split_ifs at h1 ⊢ with hl
      · have := h ⟨_, hl⟩
        omega
      · omega
  refine ⟨⟨Nat.find hex, hm⟩, a - s.blockStart (Nat.find hex), ?_, ?_⟩
  · rw [blackBlock, List.length_drop, List.length_take, List.length_ofFn]
    simp only
    omega
  · simp only
    omega

/-- Consecutive members of a black block have no red strand between them. -/
theorem adjacent_of_neighbours {s : StendhalTriple lam ν} {a : Fin (Multiset.card ν - 1)}
    (h : StendhalDiagram.Neighbours s a) : s.Adjacent a := by
  obtain ⟨m, j, hj, ha⟩ := h
  intro m' e
  have hhi : ((hi a : Fin (Multiset.card ν)) : ℕ) = a + 1 := rfl
  rw [blackBlock, List.length_drop, List.length_take, List.length_ofFn] at hj
  have hm := m.isLt
  rcases lt_or_ge (m' : ℕ) m with h1 | h1
  · obtain ⟨p, hp⟩ := Nat.exists_eq_add_one_of_ne_zero (show (m : ℕ) ≠ 0 by omega)
    rw [hp, blockStart, dif_pos (show p < l by omega)] at ha
    have : (s.kappa m' : ℕ) ≤ s.kappa ⟨p, by omega⟩ :=
      s.kappa.monotone (Fin.mk_le_mk.2 (show (m' : ℕ) ≤ p by omega))
    omega
  · have hm' : (m : ℕ) < l := lt_of_le_of_lt h1 m'.isLt
    rw [blockStart, dif_pos hm'] at hj
    have : (s.kappa ⟨m, hm'⟩ : ℕ) ≤ s.kappa m' := s.kappa.monotone h1
    omega

end KLR.StendhalTriple
