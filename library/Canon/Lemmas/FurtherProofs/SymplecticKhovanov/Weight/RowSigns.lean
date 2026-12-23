/-
The sign of the resultant of the first row near a point of the fibre.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleResidue
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.RowBlowDown

/-!
# Signs of the resultant

If the first row of a point of a fibre is not zero at any root of the determinant, then its
resultant is not zero, and near the point the values of the resultant lie in one half plane.

## Main results

* `SymplecticKhovanov.coeffResultant_rowCoeff_ne_zero`
* `SymplecticKhovanov.IsFirstRow.exists_nhds_re_pos`
-/

open Polynomial FurtherProofs.SeidelSmith SeidelSmith Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace SymplecticKhovanov

/-- **The resultant of the first row** is not zero if the row is not zero at the roots of the
determinant. -/
theorem coeffResultant_rowCoeff_ne_zero {n : ℕ} (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ} {y : Slice n}
    (hy : y ∈ fibre n μ) (h : ∀ k, rootValue μ y k 0 ≠ 0) : coeffResultant (rowCoeff y) ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  intro h0
  obtain ⟨t, P, Q, -, -, -, h1, h2⟩ := exists_rowPolynomial_eq h0
  have h3 : ∀ b, (blockPolynomial y 0 b).eval t = 0 := Fin.forall_fin_two.2
    ⟨by simp [← rowPolynomial_rowCoeff, h1], by simp [← rowPolynomial_rowCoeff, h2]⟩
  have h4 := congrArg (eval t) (mem_fibre_iff.1 hy)
  rw [Matrix.det_fin_two, eval_sub, eval_mul, eval_mul, h3, h3, zero_mul, zero_mul, sub_zero,
    fibrePolynomial, eval_prod, eq_comm, Finset.prod_eq_zero_iff] at h4
  obtain ⟨k, -, hk⟩ := h4
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hk
  rw [hk] at h3
  exact h k (_root_.funext h3)

/-- **The sign of the resultant** near such a point of the total space. -/
theorem IsFirstRow.exists_nhds_re_pos {n N : ℕ} {M P X B : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin (2 * n) → ℂ) M] [TopologicalSpace P] [ChartedSpace (Fin (2 * n) → ℂ) P]
    [TopologicalSpace X] [ChartedSpace (Fin (2 * n) → ℂ) X] {ι : M → Slice n} {κ : P → Slice n}
    {j : M → X} {i : P → X} {r : X → Fin 2 → Fin n → ℂ} (hr : IsFirstRow ι κ j i r) (hn : n ≠ 0)
    (hj : Continuous j) {μ : Fin (2 * n) → ℂ} (hY : range ι = fibre n μ) {q : M × (Fin N → ℂ)}
    (hq : ∀ k, rootValue μ (ι q.1) k 0 ≠ 0) :
    ∃ β : ℂ, β ≠ 0 ∧ ∃ W ∈ 𝓝 q, ∀ p : (X × (Fin N → ℂ)) × B, p.1 ∈ Prod.map j id '' W →
      0 < (coeffResultant (r p.1.1) / β).re := by
  have h0 : coeffResultant (r (j q.1)) ≠ 0 := hr.apply_left q.1 ▸
    coeffResultant_rowCoeff_ne_zero hn (hY ▸ mem_range_self _) hq
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h1 : Continuous fun q' : M × (Fin N → ℂ) =>
      (coeffResultant (r (j q'.1)) / coeffResultant (r (j q.1))).re :=
    Complex.continuous_re.comp ((contDiff_coeffResultant.continuous.comp
      (hr.contMDiff.continuous.comp (hj.comp continuous_fst))).div_const _)
  refine ⟨_, h0, _, h1.continuousAt.eventually_const_lt (u := 0) (by simp [div_self h0]), ?_⟩
  rintro ⟨-, -⟩ ⟨q', hq', rfl⟩
  exact hq'

end SymplecticKhovanov
