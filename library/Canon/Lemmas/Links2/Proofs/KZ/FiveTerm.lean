/-
Five-term families and the pure sphere braid Lie algebra with five strings.
-/
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.FiveTermChart
import Canon.Published2.SphereBraid.Relations
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Sym.Sym2

/-!
# Five-term families

The proof of the pentagon equation uses five elements of a complex Banach algebra of which the
neighbours in a circle commute and whose other commutators add up to zero.  These are the values of
the five generators `X₁₂`, `X₃₄`, `X₅₁`, `X₂₃`, `X₄₅` in a family with the relations of the pure
sphere braid Lie algebra with five strings; the five other generators are determined by them.

## Main results

* `Published2.Links.FiveTerm.isFiveTermFamily_iff`: five elements form a five-term family exactly if
  they extend, in one way, to a family with the official relations.
* `Published2.Links.FiveTerm.isFamily_ofSides` and `Published2.Links.FiveTerm.eq_ofSides`: the
  families in a Lie ring in terms of five of their elements.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published2.Links.FiveTerm

open Published2.SphereBraid

/-- Two pairs without a common element, from five indices in a circle, are, up to the order, two
sides, a side and a diagonal, or two diagonals, each in one position up to a rotation. -/
theorem disjoint_pairs : ∀ i j k l : Fin 5, i ≠ k → i ≠ l → j ≠ k → j ≠ l → i = j ∨ k = l ∨
    ∃ s : Fin 5, (s(i, j) = s(s, s + 1) ∧ s(k, l) = s(s + 2, s + 3) ∨
      s(i, j) = s(s, s + 1) ∧ s(k, l) = s(s + 2, s + 4) ∨
      s(i, j) = s(s, s + 2) ∧ s(k, l) = s(s + 1, s + 3)) ∨
    (s(k, l) = s(s, s + 1) ∧ s(i, j) = s(s + 2, s + 3) ∨
      s(k, l) = s(s, s + 1) ∧ s(i, j) = s(s + 2, s + 4) ∨
      s(k, l) = s(s, s + 2) ∧ s(i, j) = s(s + 1, s + 3)) := by
  decide

section LieRing

variable {L : Type*} [LieRing L]

/-- The family `X` with given sides `X i (i + 1) = S i`: the relations determine the diagonals. -/
def ofSides (S : Fin 5 → L) (i j : Fin 5) : L :=
  if j = i + 1 then S i else if i = j + 1 then S j
  else if j = i + 2 then S (i + 3) - S i - S (i + 1)
  else if i = j + 2 then S (j + 3) - S j - S (j + 1) else 0

/-- The sides of the family are the given ones. -/
theorem ofSides_side (S : Fin 5 → L) (i : Fin 5) : ofSides S i (i + 1) = S i := if_pos rfl

/-- The diagonals of the family. -/
theorem ofSides_diagonal (S : Fin 5 → L) (i : Fin 5) :
    ofSides S i (i + 2) = S (i + 3) - S i - S (i + 1) := by
  fin_cases i <;> rfl

/-- The two indices of a side or a diagonal are not ordered. -/
theorem ofSides_symm (S : Fin 5 → L) (i j : Fin 5) : ofSides S i j = ofSides S j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Five elements `S i` such that `S i` and `S (i + 2)` commute and the brackets of `S i` and
`S (i + 1)` add up to zero are the sides of a family with the relations of the pure sphere braid Lie
algebra. -/
theorem isFamily_ofSides {S : Fin 5 → L} (hS : ∀ i, ⁅S i, S (i + 2)⁆ = 0)
    (hc : ∑ i, ⁅S i, S (i + 1)⁆ = 0) : IsFamily (ofSides S) where
  self i := by fin_cases i <;> rfl
  symm := ofSides_symm S
  sum_eq_zero i := by
    have h0 : ofSides S i (i + 0) = 0 := by fin_cases i <;> rfl
    have h3 : ofSides S i (i + 3) = S (i + 1) - S (i + 3) - S (i + 4) := by fin_cases i <;> rfl
    have h4 : ofSides S i (i + 4) = S (i + 4) := by fin_cases i <;> rfl
    rw [← Equiv.sum_comp (Equiv.addLeft i), Fin.sum_univ_five]
    simp only [Equiv.coe_addLeft, h0, ofSides_side, ofSides_diagonal, h3, h4]
    abel
  lie_eq_zero i j k l h1 h2 h3 h4 := by
    have hX : ∀ {i j i' j' : Fin 5}, s(i, j) = s(i', j') → ofSides S i j = ofSides S i' j' :=
      fun h => (Sym2.eq_iff.1 h).elim (fun h => by rw [h.1, h.2])
        fun h => by rw [h.1, h.2, ofSides_symm]
    have h0 : ∀ i, ofSides S i i = 0 := fun i => by fin_cases i <;> rfl
    have hskew : ∀ x y : L, ⁅x, y⁆ = 0 → ⁅y, x⁆ = 0 := fun x y h => by rw [← lie_skew, h, neg_zero]
    have key : ∀ s, ⁅ofSides S s (s + 1), ofSides S (s + 2) (s + 3)⁆ = 0 ∧
      ⁅ofSides S s (s + 1), ofSides S (s + 2) (s + 4)⁆ = 0 ∧
      ⁅ofSides S s (s + 2), ofSides S (s + 1) (s + 3)⁆ = 0 := fun s => by
      have e1 : ofSides S (s + 2) (s + 3) = S (s + 2) := by fin_cases s <;> rfl
      have e2 : ofSides S (s + 2) (s + 4) = S s - S (s + 2) - S (s + 3) := by fin_cases s <;> rfl
      have e3 : ofSides S (s + 1) (s + 3) = S (s + 4) - S (s + 1) - S (s + 2) := by
        fin_cases s <;> rfl
      have a13 : ⁅S (s + 1), S (s + 3)⁆ = 0 := by simpa [add_assoc] using hS (s + 1)
      have a30 : ⁅S (s + 3), S s⁆ = 0 := by simpa [add_assoc] using hS (s + 3)
      have a41 : ⁅S (s + 4), S (s + 1)⁆ = 0 := by simpa [add_assoc] using hS (s + 4)
      have hc' : ⁅S s, S (s + 1)⁆ + ⁅S (s + 1), S (s + 2)⁆ + ⁅S (s + 2), S (s + 3)⁆ +
          ⁅S (s + 3), S (s + 4)⁆ + ⁅S (s + 4), S s⁆ = 0 := by
        rw [← hc, ← Equiv.sum_comp (Equiv.addLeft s), Fin.sum_univ_five]
        simp [add_assoc]
      refine ⟨by rw [ofSides_side, e1, hS], ?_, ?_⟩
      · rw [ofSides_side, e2, lie_sub, lie_sub, lie_self, hS, hskew _ _ a30, sub_zero, sub_zero]
      · rw [ofSides_diagonal, e3, ← hc']
        simp only [lie_sub, sub_lie, lie_self, hskew _ _ a41, hskew _ _ a13, hS]
        rw [← lie_skew (S s) (S (s + 4)), ← lie_skew (S (s + 3)) (S (s + 2))]
        abel
    rcases disjoint_pairs i j k l h1 h2 h3 h4 with rfl | rfl | ⟨s, (h | h | h) | h | h | h⟩
    · rw [h0, zero_lie]
    · rw [h0, lie_zero]
    · rw [hX h.1, hX h.2, (key s).1]
    · rw [hX h.1, hX h.2, (key s).2.1]
    · rw [hX h.1, hX h.2, (key s).2.2]
    · rw [hX h.1, hX h.2, hskew _ _ (key s).1]
    · rw [hX h.1, hX h.2, hskew _ _ (key s).2.1]
    · rw [hX h.1, hX h.2, hskew _ _ (key s).2.2]

variable {X : Fin 5 → Fin 5 → L} (h : IsFamily X) (h2 : ∀ x : L, x + x = 0 → x = 0)

include h h2

/-- The diagonals of a family are determined by its sides. -/
theorem diagonal_eq (i : Fin 5) :
    X i (i + 2) = X (i + 3) (i + 4) - X i (i + 1) - X (i + 1) (i + 2) := by
  have key : ∀ j, X j j + X j (j + 1) + X j (j + 2) + X j (j + 3) + X j (j + 4) = 0 := fun j => by
    rw [← h.sum_eq_zero j, ← Equiv.sum_comp (Equiv.addLeft j), Fin.sum_univ_five]
    simp
  have k0 := key i
  have k1 := key (i + 1)
  have k2 := key (i + 2)
  have k3 := key (i + 3)
  have k4 := key (i + 4)
  simp only [h.self, add_assoc, Fin.reduceAdd, add_zero] at k0 k1 k2 k3 k4
  rw [h.symm (i + 1) i] at k1
  rw [h.symm (i + 2) i, h.symm (i + 2) (i + 1)] at k2
  rw [h.symm (i + 3) i, h.symm (i + 3) (i + 1), h.symm (i + 3) (i + 2)] at k3
  rw [h.symm (i + 4) i, h.symm (i + 4) (i + 1), h.symm (i + 4) (i + 2),
    h.symm (i + 4) (i + 3)] at k4
  refine sub_eq_zero.1 (h2 _ ?_)
  linear_combination (norm := abel) k0 + k1 + k2 - k3 - k4

/-- A family is determined by its sides. -/
theorem eq_ofSides : X = ofSides fun i => X i (i + 1) := by
  have h1 : ∀ i, X i (i + 1) = ofSides (fun i => X i (i + 1)) i (i + 1) := fun i =>
    (ofSides_side (fun i => X i (i + 1)) i).symm
  have h3 : ∀ i, X i (i + 2) = ofSides (fun i => X i (i + 1)) i (i + 2) := fun i => by
    rw [ofSides_diagonal, diagonal_eq h h2, add_assoc i 3, add_assoc i 1]
    rfl
  refine funext fun i => funext fun j => ?_
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, (add_sub_cancel i j).symm⟩
  fin_cases d
  · exact (congrArg (X i) (add_zero i)).trans ((h.self i).trans (by fin_cases i <;> rfl))
  · exact h1 i
  · exact h3 i
  · rw [h.symm, ofSides_symm]
    simpa [add_assoc] using h3 (i + 3)
  · rw [h.symm, ofSides_symm]
    simpa [add_assoc] using h1 (i + 4)

/-- The brackets of the neighbouring sides of a family add up to zero. -/
theorem sum_lie_sides :
    ⁅X 0 1, X 1 2⁆ + ⁅X 1 2, X 2 3⁆ + ⁅X 2 3, X 3 4⁆ + ⁅X 3 4, X 4 0⁆ + ⁅X 4 0, X 0 1⁆ = 0 := by
  have key := h.lie_eq_zero 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
  have e0 : X 0 2 = X 3 4 - X 0 1 - X 1 2 := diagonal_eq h h2 0
  have e1 : X 1 3 = X 4 0 - X 1 2 - X 2 3 := diagonal_eq h h2 1
  have z0 := h.lie_eq_zero 1 2 4 0 (by decide) (by decide) (by decide) (by decide)
  have z1 := h.lie_eq_zero 3 4 1 2 (by decide) (by decide) (by decide) (by decide)
  have z2 := h.lie_eq_zero 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
  rw [e0, e1] at key
  simp only [lie_sub, sub_lie, lie_self, z0, z1, z2] at key
  rw [← lie_skew (X 0 1) (X 4 0), ← lie_skew (X 3 4) (X 2 3)] at key
  linear_combination (norm := abel) key

end LieRing

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {I : Submodule ℂ 𝔸} {a b c d e : 𝔸}

/-- **Five-term families are the families of the pure sphere braid Lie algebra with five strings.**
Five elements of a subspace of a complex normed algebra form a five-term family in the sense of the
proofs exactly if there is a family of elements with the official relations, for five strings, that
has these elements at the pairs `01`, `23`, `40`, `12` and `34`; this family is unique. -/
theorem isFiveTermFamily_iff : Canon.NilpotentODE.IsFiveTermFamily I a b c d e ↔
    (a ∈ I ∧ b ∈ I ∧ c ∈ I ∧ d ∈ I ∧ e ∈ I) ∧ ∃! X : Fin 5 → Fin 5 → 𝔸, IsFamily X ∧
      X 0 1 = a ∧ X 2 3 = b ∧ X 4 0 = c ∧ X 1 2 = d ∧ X 3 4 = e := by
  have h2 : ∀ x : 𝔸, x + x = 0 → x = 0 := fun x hx => by
    rw [← two_smul ℂ x] at hx
    exact (smul_eq_zero.1 hx).resolve_left two_ne_zero
  have hl : ∀ x y : 𝔸, ⁅x, y⁆ = 0 ↔ Commute x y := fun x y => by
    rw [LieRing.of_associative_ring_bracket, sub_eq_zero]
    rfl
  constructor
  · intro h
    refine ⟨⟨h.mem_a, h.mem_b, h.mem_c, h.mem_d, h.mem_e⟩, ofSides ![a, d, b, e, c],
      ⟨isFamily_ofSides (fun i => (hl _ _).2 ?_) ?_, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    · fin_cases i
      exacts [h.comm_ab, h.comm_de, h.comm_bc, h.comm_ea, h.comm_cd]
    · rw [Fin.sum_univ_five]
      show ⁅a, d⁆ + ⁅d, b⁆ + ⁅b, e⁆ + ⁅e, c⁆ + ⁅c, a⁆ = 0
      simp only [LieRing.of_associative_ring_bracket]
      linear_combination (norm := abel) -h.cyclic
    · rintro X ⟨hX, rfl, rfl, rfl, rfl, rfl⟩
      refine (eq_ofSides hX h2).trans (congrArg ofSides (funext fun i => ?_))
      fin_cases i <;> rfl
  · rintro ⟨⟨ha, hb, hc, hd, he⟩, X, ⟨hX, rfl, rfl, rfl, rfl, rfl⟩, -⟩
    have hz : ∀ {i j k l}, i ≠ k → i ≠ l → j ≠ k → j ≠ l → Commute (X i j) (X k l) :=
      fun h1 h2 h3 h4 => (hl _ _).1 (hX.lie_eq_zero _ _ _ _ h1 h2 h3 h4)
    refine ⟨ha, hb, hc, hd, he, hz ?_ ?_ ?_ ?_, hz ?_ ?_ ?_ ?_, hz ?_ ?_ ?_ ?_, hz ?_ ?_ ?_ ?_,
      hz ?_ ?_ ?_ ?_, ?_⟩
    any_goals decide
    have hs := sum_lie_sides hX h2
    simp only [LieRing.of_associative_ring_bracket] at hs
    linear_combination (norm := abel) -hs

end Published2.Links.FiveTerm
