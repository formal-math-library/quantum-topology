import Canon.Lemmas.Fermionic.QSystem
import Canon.Published2.Fermionic

/-!
# Q-systems

The proof of the fermionic formula has its own couplings `Fermionic.coupling` and its own solutions
`Fermionic.QSystem` of the normalised Q-system, with rational coefficients that stay bounded. The
official `Published2.Fermionic.coupling` is the same function, as a matrix, and the official
`Published2.Fermionic.IsConvergentSolution` asks that the coefficients become constant.
-/

open Finset MvPolynomial

namespace Published2.Links.Fermionic

variable {I : Type*} [DecidableEq I]

/-- **The couplings agree**: for every matrix `A` and all levels `(i, k)` and `(j, l)` the coupling
of the proof is the entry of the official matrix. -/
theorem coupling_eq (A : Matrix I I ℤ) (i j : I) (k l : ℕ) :
    _root_.Fermionic.coupling A i k j l = Published2.Fermionic.coupling A (i, k) (j, l) := by
  simp only [_root_.Fermionic.coupling, Published2.Fermionic.coupling, Matrix.of_apply,
    eq_comm (a := i)]

variable [Fintype I]

/-- The product in the recursion of the proof is the official last term of the Q-system, when the
diagonal entry is not negative. -/
theorem neighborTerm_eq {M : Type*} [CommMonoid M] {A : Matrix I I ℤ} (Q : I → ℕ → M) {i : I}
    (hi : 0 ≤ A i i) (k : ℕ) :
    ∏ j ∈ univ.filter (fun j => A i j < 0), ∏ t ∈ range (-A i j).toNat,
        Q j (((-A j i).toNat * k + t) / (-A i j).toNat) =
      Published2.Fermionic.neighborTerm A Q i k := by
  refine prod_subset (fun j hj => mem_erase.2 ⟨?_, mem_univ j⟩) fun j _ hj => ?_
  · rintro rfl
    exact absurd (mem_filter.1 hj).2 hi.not_gt
  · rw [mem_filter, and_iff_right (mem_univ j), not_lt] at hj
    rw [Int.toNat_eq_zero.2 (neg_nonpos.2 hj), range_zero, prod_empty]

/-- **The Q-systems agree**: for a matrix `A` whose diagonal is not negative, as for every
generalised Cartan matrix, a family of polynomials with rational coefficients is a solution of the
normalised Q-system with bounded coefficients in the sense of the proof exactly if it is an official
convergent solution. -/
theorem qSystem_iff {A : Matrix I I ℤ} (hA : ∀ i, 0 ≤ A i i) {Q : I → ℕ → MvPolynomial I ℚ} :
    _root_.Fermionic.QSystem A Q ↔ Published2.Fermionic.IsConvergentSolution A Q where
  mp h :=
    { zero := h.zero
      constantCoeff := h.coeff_zero
      sq := fun i k => by rw [h.recursion, neighborTerm_eq Q (hA i)]
      limit := fun i m => ⟨coeff m (Q i (Finsupp.degree m)), by
        filter_upwards [Filter.eventually_ge_atTop (Finsupp.degree m)] with k hk
        induction k, hk using Nat.le_induction with
        | base => rfl
        | succ k hk ih => rw [h.coeff_succ_eq i m k hk, ih]⟩ }
  mpr h :=
    { zero := h.zero
      coeff_zero := h.constantCoeff
      recursion := fun i k => by rw [h.sq, neighborTerm_eq Q (hA i)]
      bounded := fun i m => by
        obtain ⟨c, hc⟩ := h.limit i m
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hc
        refine ⟨|c| + ∑ k ∈ range N, |coeff m (Q i k)|, fun k => ?_⟩
        rcases lt_or_ge k N with hk | hk
        · exact (single_le_sum (f := fun k => |coeff m (Q i k)|) (fun _ _ => abs_nonneg _)
            (mem_range.2 hk)).trans (le_add_of_nonneg_left (abs_nonneg c))
        · rw [hN k hk]
          exact le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _) }

end Published2.Links.Fermionic
