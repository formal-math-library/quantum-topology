import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.ChartFibres

/-!
# Points of the fibres

## Main results

* `SeidelSmith.nonempty_fibre`: the fibres of the adjoint quotient are not empty.
-/

open Matrix Polynomial SymplecticKhovanov FurtherProofs.SeidelSmith

namespace SeidelSmith

/-- The fibres are not empty. -/
theorem nonempty_fibre {n : ℕ} (hn : 1 ≤ n) (c : Fin (2 * n) → ℂ) : (fibre n c).Nonempty := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let e : ℂ := -(∑ k, c k) / (2 * m + 2)
  let s : Fin (m + 1 + (m + 1)) ≃ Fin (2 * (m + 1)) := finCongr (two_mul _).symm
  let p : (Fin (m + 1) → Fin (m + 1 + (m + 1))) → ℂ[X] := fun f => ∏ k, (X - C (c (s (f k)) + e))
  have hp : ∀ f, (p f).natDegree = m + 1 ∧ (p f).coeff (m + 1) = 1 := fun f => by
    have h1 : (p f).natDegree = m + 1 := by
      rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
      simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
    have h2 : (p f).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
    exact ⟨h1, h1 ▸ h2.coeff_natDegree⟩
  have hq : ∀ a, (![p (Fin.castAdd _), p (Fin.natAdd _)] a).natDegree = m + 1 ∧
      (![p (Fin.castAdd _), p (Fin.natAdd _)] a).coeff (m + 1) = 1 :=
    Fin.forall_fin_two.2 ⟨hp _, hp _⟩
  have h0 : (2 * (m : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 2 ≠ 0)
  refine ⟨_, (slicePoint_mem_fibre (e := e)
    (P := Matrix.diagonal ![p (Fin.castAdd _), p (Fin.natAdd _)]) ⟨fun a b => ?_, fun a b => ?_⟩
    ?_ ?_).2⟩
  · rw [Matrix.diagonal_apply]
    split_ifs
    · exact (hq a).1.le
    · simp
  · rw [Matrix.diagonal_apply]
    split_ifs
    · exact (hq a).2
    · simp
  · simp only [e]
    field_simp
  · rw [Matrix.det_diagonal, Fin.prod_univ_two, ← s.prod_comp, Fin.prod_univ_add]
    rfl

end SeidelSmith
