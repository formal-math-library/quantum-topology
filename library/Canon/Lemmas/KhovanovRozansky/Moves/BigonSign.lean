import Canon.Lemmas.KhovanovRozansky.Moves.RenameWiring
import Canon.Lemmas.KhovanovRozansky.Moves.StrandForm
import Canon.Lemmas.KhovanovRozansky.Moves.WiringStages

/-!
# Move II for two strands with opposite directions: one sign is enough

The wiring of move II for two strands with opposite directions has the six variables `0, …, 5`
and the crossings `crossing s 4 3 0 5`, `crossing (!s) 5 2 1 4`.  The permutation
`(0 1)(2 3)(4 5)` of the variables exchanges the two crossings of the wiring for `s` with those
of the wiring for `!s`, and it induces the permutation `(0 1)(2 3)` of the four ends, which
keeps the potential of the two strands and exchanges the two arcs.  So the move for `s = false`
gives the move for `s = true`.

## Main results

* `KhovanovRozansky.wiringBigonAntiparallel_of_false`: the move for the sign `false` gives the
  move for both signs.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

variable {n : ℕ}

/-- The permutation `(0 1)(2 3)` of the four ends of two strands. -/
def bigonEndSwap : Equiv.Perm (Fin (2 + 2)) :=
  (Equiv.swap 0 1).trans (Equiv.swap 2 3)

/-- The permutation `(0 1)(2 3)(4 5)` of the six variables of the wiring of move II. -/
def bigonVarSwap : Equiv.Perm (Fin 6) :=
  ((Equiv.swap 0 1).trans (Equiv.swap 2 3)).trans (Equiv.swap 4 5)

/-- The potential of two strands does not change when the two strands are exchanged. -/
theorem rename_bigonEndSwap_strandPotential :
    MvPolynomial.rename bigonEndSwap (strandPotential n 2) = strandPotential n 2 := by
  simp only [strandPotential, Fin.sum_univ_two, map_add, map_sub, map_pow, MvPolynomial.rename_X]
  have h0 : bigonEndSwap (Fin.natAdd 2 (0 : Fin 2)) = Fin.natAdd 2 (1 : Fin 2) := by decide
  have h1 : bigonEndSwap (Fin.natAdd 2 (1 : Fin 2)) = Fin.natAdd 2 (0 : Fin 2) := by decide
  have h2 : bigonEndSwap (Fin.castAdd 2 (0 : Fin 2)) = Fin.castAdd 2 (1 : Fin 2) := by decide
  have h3 : bigonEndSwap (Fin.castAdd 2 (1 : Fin 2)) = Fin.castAdd 2 (0 : Fin 2) := by decide
  rw [h0, h1, h2, h3]
  ring

/-- **Move II for two strands with opposite directions: one sign is enough.**  If the complex of
the wiring with the lower crossing of sign `false` and the upper crossing of sign `true` is
equivalent to the complex of the two arcs, then so is the complex of the wiring with the two
signs exchanged: the exchange of the two strands carries one wiring to the other. -/
theorem wiringBigonAntiparallel_of_false
    (h : ComplexEquiv
      (wiringComplex n [PieceCode.crossing false (4 : Fin 6) 3 0 5, .crossing true 5 2 1 4]
        (Fin.castLE (by norm_num) : Fin (2 + 2) → Fin 6) (strandPotential n 2))
      (wiringComplex n [PieceCode.arc (0 : Fin (2 + 2)) 2, .arc 1 3] id (strandPotential n 2))) :
    WiringBigonAntiparallel n := by
  intro s
  cases s
  · exact h
  · have hc : Function.Injective (Fin.castLE (by norm_num) : Fin (2 + 2) → Fin 6) :=
      Fin.castLE_injective _
    have h1 := complexEquiv_wiringComplex_map_equiv (n := n) bigonVarSwap
      [PieceCode.crossing true (4 : Fin 6) 3 0 5, .crossing false 5 2 1 4]
      (Fin.castLE (by norm_num) : Fin (2 + 2) → Fin 6) (strandPotential n 2)
    have h2 := complexEquiv_wiringComplex_of_perm (n := n)
      (List.Perm.swap (PieceCode.crossing false (4 : Fin 6) 3 0 5)
        (PieceCode.crossing true (5 : Fin 6) 2 1 4) [])
      (bigonVarSwap ∘ (Fin.castLE (by norm_num) : Fin (2 + 2) → Fin 6)) (strandPotential n 2)
    have hσ : (bigonVarSwap ∘ (Fin.castLE (by norm_num) : Fin (2 + 2) → Fin 6)) =
        (Fin.castLE (by norm_num) : Fin (2 + 2) → Fin 6) ∘ bigonEndSwap := by
      funext i
      revert i
      decide
    have h' := h
    rw [← rename_bigonEndSwap_strandPotential] at h'
    have h3 := complexEquiv_wiringComplex_comp_of _ _ _ _ hc Function.injective_id
      bigonEndSwap bigonEndSwap.injective (strandPotential n 2) h'
    have h4 := complexEquiv_wiringComplex_map_equiv (n := n) bigonEndSwap
      [PieceCode.arc (0 : Fin (2 + 2)) 2, .arc 1 3] (id ∘ bigonEndSwap) (strandPotential n 2)
    have h5 := complexEquiv_wiringComplex_of_perm (n := n)
      (List.Perm.swap (PieceCode.arc (0 : Fin (2 + 2)) 2) (PieceCode.arc (1 : Fin (2 + 2)) 3) [])
      id (strandPotential n 2)
    have hτ : (bigonEndSwap ∘ id ∘ bigonEndSwap : Fin (2 + 2) → Fin (2 + 2)) = id := by
      funext i
      revert i
      decide
    rw [hτ] at h4
    rw [← hσ] at h3
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

end KhovanovRozansky
