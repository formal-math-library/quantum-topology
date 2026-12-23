import Canon.Lemmas.FurtherTheorems.TriplyGraded.Basepoint

/-!
# Triply graded homology over the differences of the variables, up to a shift

The triply graded homology of the Rouquier complex of a braid word over `ℚ[x_1, …, x_n]` is that
of its Rouquier complex over the differences of the variables, tensored with a polynomial ring and
an exterior algebra in one variable. So its dimensions determine those over the differences, and
two words with the same homology over all the variables, up to a shift of the three gradings, have
the same homology over the differences, up to the same shift.

## Main results

* `FurtherTheorems.TriplyGraded.finrank_tripleHomology_rouquierEH_sub`: the recursion for the
  dimensions.
* `FurtherTheorems.TriplyGraded.nonempty_tripleHomology_diffModel_of_shift`: the comparison of two
  words.
* `FurtherTheorems.TriplyGraded.nonempty_tripleHomology_rouquierComplex`: the homology of Khovanov's
  complex of a word in terms of the word with the inverse letters.
-/

open Soergel Soergel.BimoduleComplex
open KhovanovRozansky.Rasmussen (writhe)

namespace FurtherTheorems.TriplyGraded

variable {k : Type} [Field k] [CharZero k]

/-- The triply graded homology over the differences of the variables is finite-dimensional in
every tridegree. -/
theorem moduleFinite_tripleHomology_diffModel (N : ℕ) (w : List (Fin (N + 1 - 1) × Bool))
    (i p b : ℤ) : Module.Finite k (tripleHomology (diffModel k (N + 1) w) i p b) := by
  have h := (finrank_HHH_diffModel_add (k := k) N w (p - 2 * (N - i)) (N - i) b).1
  have e := HHH.equivTripleHomology (diffModel k (N + 1) w) (p - 2 * (N - i)) (N - i) b
  have h0 : ((N + 1 - 1 : ℕ) : ℤ) - (N - i) = i := by rw [Nat.add_sub_cancel, sub_sub_cancel]
  rw [h0, sub_add_cancel] at e
  exact Module.Finite.equiv e

/-- The dimensions of the triply graded homology of a word over all the variables, in the
polynomial degrees `p` and `p - 2`, differ by the sum of two dimensions over the differences of
the variables. -/
theorem finrank_tripleHomology_rouquierEH_sub (N : ℕ) (w : List (Fin (N + 1 - 1) × Bool))
    (i p b : ℤ) :
    (Module.finrank k (tripleHomology (rouquierEH k (N + 1) w) i p b) : ℤ) -
        Module.finrank k (tripleHomology (rouquierEH k (N + 1) w) i (p - 2) b) =
      Module.finrank k (tripleHomology (diffModel k (N + 1) w) i p b) +
        Module.finrank k (tripleHomology (diffModel k (N + 1) w) (i - 1) p b) := by
  have h := (finrank_HHH_diffModel_add (k := k) N w (p - 2 * (N + 1 - i)) (N + 1 - i) b).2
  rw [(HHH.equivTripleHomology _ _ _ _).finrank_eq, (HHH.equivTripleHomology _ _ _ _).finrank_eq,
    (HHH.equivTripleHomology _ _ _ _).finrank_eq, (HHH.equivTripleHomology _ _ _ _).finrank_eq] at h
  have h1 : ((N + 1 : ℕ) : ℤ) - (N + 1 - i) = i := by push_cast; ring
  have h2 : ((N + 1 - 1 : ℕ) : ℤ) - (N + 1 - i) = i - 1 := by
    rw [Nat.add_sub_cancel]
    ring
  have h3 : ((N + 1 - 1 : ℕ) : ℤ) - (N + 1 - i - 1) = i := by
    rw [Nat.add_sub_cancel]
    ring
  have h4 : p - 2 * ((N : ℤ) + 1 - i) + 2 * (N + 1 - i) = p := by ring
  have h5 : p - 2 * ((N : ℤ) + 1 - i) - 2 + 2 * (N + 1 - i) = p - 2 := by ring
  have h6 : p - 2 * ((N : ℤ) + 1 - i) + 2 + 2 * (N + 1 - i - 1) = p := by ring
  rw [h1, h2, h3, h4, h5, h6] at h
  rw [h, add_comm]

/-- If the triply graded homology of two words over all the variables agrees up to a shift of the
three gradings, then the homology over the differences of the variables agrees up to this shift. -/
theorem nonempty_tripleHomology_diffModel_of_shift {N N' : ℕ} {w : List (Fin (N + 1 - 1) × Bool)}
    {w' : List (Fin (N' + 1 - 1) × Bool)} {a b c : ℤ}
    (h : ∀ i p j : ℤ, Nonempty (tripleHomology (rouquierEH k (N + 1) w) i p j ≃ₗ[k]
      tripleHomology (rouquierEH k (N' + 1) w') (i + a) (p + b) (j + c))) (i p j : ℤ) :
    Nonempty (tripleHomology (diffModel k (N + 1) w) i p j ≃ₗ[k]
      tripleHomology (diffModel k (N' + 1) w') (i + a) (p + b) (j + c)) := by
  have := moduleFinite_tripleHomology_diffModel (k := k) N w i p j
  have := moduleFinite_tripleHomology_diffModel (k := k) N' w' (i + a) (p + b) (j + c)
  have hneg {n : ℕ} (M : BimoduleComplex k n) {i : ℤ} (hi : i < 0) (p j : ℤ) :
      Module.finrank k (tripleHomology M i p j) = 0 := by
    have := subsingleton_hochschildHomology_of_degree M p j (Or.inl hi)
    have := subsingleton_tripleHomology M i p j
    exact Module.finrank_zero_of_subsingleton
  have key (m : ℕ) : ∀ i : ℤ, i + max 0 a < m →
      Module.finrank k (tripleHomology (diffModel k (N + 1) w) i p j) =
        Module.finrank k (tripleHomology (diffModel k (N' + 1) w') (i + a) (p + b) (j + c)) := by
    induction m with
    | zero => exact fun i hi => (hneg _ (by omega) p j).trans (hneg _ (by omega) _ _).symm
    | succ m ih =>
      intro i hi
      have h1 := finrank_tripleHomology_rouquierEH_sub (k := k) N w i p j
      have h2 := finrank_tripleHomology_rouquierEH_sub (k := k) N' w' (i + a) (p + b) (j + c)
      have h3 := ih (i - 1) (by push_cast at hi; omega)
      rw [sub_add_eq_add_sub] at h3
      obtain ⟨e⟩ := h i p j
      obtain ⟨e'⟩ := h i (p - 2) j
      rw [sub_add_eq_add_sub] at e'
      rw [e.finrank_eq, e'.finrank_eq] at h1
      omega
  exact ⟨LinearEquiv.ofFinrankEq _ _ (key (i + max 0 a + 1).toNat i (by omega))⟩

/-- The triply graded homology of Khovanov's complex of a braid word is that of the model, over the
differences of the variables, for the word with the inverse letters. -/
theorem nonempty_tripleHomology_rouquierComplex {m : ℕ} (σ : List (Fin (m - 1) × Bool))
    (i q j : ℤ) :
    Nonempty (tripleHomology (rouquierComplex m σ) i q j ≃ₗ[ℚ]
      tripleHomology (diffModel ℚ m (σ.map fun l => (l.1, !l.2))) i (q - writhe σ) j) := by
  obtain ⟨e₁⟩ := tripleHomology_equiv_of_homotopyEquivalent
    ((htpyEquiv_rouquierCartan_diffModel ℚ (σ.map fun l => (l.1, !l.2))).shift
      (writhe σ) 0).homotopyEquivalent i q j
  obtain ⟨e₂⟩ := nonempty_tripleHomology_shift (diffModel ℚ m (σ.map fun l => (l.1, !l.2)))
    (writhe σ) i q j
  exact ⟨e₁.trans e₂⟩

end FurtherTheorems.TriplyGraded
