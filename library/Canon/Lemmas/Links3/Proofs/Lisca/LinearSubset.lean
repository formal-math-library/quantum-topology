/-
Configurations are the linear subsets of the diagonal lattice.
-/
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Columns
import Canon.Lemmas.Links3.Proofs.Lisca.Subset

/-!
# Configurations as linear subsets

In increasing order, the rows of a configuration form a linear subset of the diagonal lattice.  The
numbers of the rows may leave gaps, over which the rows are orthogonal.  Rows are neighbours when
they are joined by an edge of the intersection graph.

## Main results

* `Published3.Links.LiscaSubset.isConfig_iff`: configurations and linear subsets.
* `Published3.Links.LiscaSubset.intersectionGraph_adj_iff`: neighbours and the intersection graph.
-/

namespace Published3.Links.LiscaSubset

open Finset Matrix Knot.SliceRibbon

variable {n : ℕ} {v : ℕ → ℕ → ℤ} {R C : Finset ℕ}

/-- A table is a configuration exactly when its rows, in increasing order, form a linear subset of
the diagonal lattice and are orthogonal where the numbers of the rows leave a gap. -/
theorem isConfig_iff (ρ : Fin n ≃o R) (γ : Fin n ≃ C) : Lisca.IsConfig v R C ↔
    Published3.Lisca.IsLinearSubset (vectors v ρ.toEquiv γ) ∧
      ∀ i j : Fin n, (ρ i : ℕ) + 1 < ρ j →
        vectors v ρ.toEquiv γ i ⬝ᵥ vectors v ρ.toEquiv γ j = 0 := by
  have hlt : ∀ {i j : Fin n}, (i : ℕ) + 1 < j → (ρ i : ℕ) + 1 < ρ j := fun {i j} hij => by
    have h1 : (ρ i : ℕ) < ρ ⟨i + 1, by omega⟩ := ρ.strictMono (Nat.lt_succ_self i)
    have h2 : (ρ ⟨i + 1, by omega⟩ : ℕ) < ρ j := ρ.strictMono hij
    omega
  have hdot : ∀ i j, vectors v ρ.toEquiv γ i ⬝ᵥ vectors v ρ.toEquiv γ j =
      Lisca.ip v C (ρ i) (ρ j) := vectors_dotProduct ρ.toEquiv γ
  constructor
  · intro h
    have h0 : ∀ i j : Fin n, (ρ i : ℕ) + 1 < ρ j →
        vectors v ρ.toEquiv γ i ⬝ᵥ vectors v ρ.toEquiv γ j = 0 := fun i j hij =>
      (hdot i j).trans (h.ip_eq_zero _ (ρ i).2 _ (ρ j).2 (by omega) (by omega) (by omega))
    refine ⟨⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩, h0⟩
    · exact hdot i i ▸ neg_le_neg (h.two_le _ (ρ i).2)
    · have h1 : (ρ i : ℕ) < ρ j := ρ.strictMono (Fin.lt_def.2 (by omega))
      rcases h.ip_cases (ρ i).2 (ρ j).2 h1.ne with h2 | h2
      · exact .inl (neg_eq_zero.2 ((hdot i j).trans h2))
      · exact .inr (neg_eq_iff_eq_neg.2 ((hdot i j).trans h2.1))
    · exact neg_eq_zero.2 (h0 i j (hlt hij))
  · rintro ⟨hS, h0⟩
    have hρ : ∀ r ∈ R, ∃ i, (ρ i : ℕ) = r := fun r hr => ⟨ρ.symm ⟨r, hr⟩, by simp⟩
    refine ⟨?_, fun r hr => ?_, fun r hr s hs hrs h1 h2 => ?_, fun r hr hs => ?_⟩
    · rw [← Fintype.card_coe, ← Fintype.card_coe, ← Fintype.card_congr ρ.toEquiv,
        Fintype.card_congr γ]
    · obtain ⟨i, rfl⟩ := hρ r hr
      exact hdot i i ▸ neg_le_neg_iff.1 (hS.square_le i)
    · obtain ⟨i, rfl⟩ := hρ r hr
      obtain ⟨j, rfl⟩ := hρ s hs
      rcases lt_or_gt_of_ne hrs with h | h
      · exact hdot i j ▸ h0 i j (by omega)
      · exact Lisca.ip_comm v C _ _ ▸ hdot j i ▸ h0 j i (by omega)
    · obtain ⟨i, rfl⟩ := hρ r hr
      obtain ⟨j, hj⟩ := hρ _ hs
      have hij : i < j := ρ.lt_iff_lt.1 (Subtype.coe_lt_coe.1 (by omega))
      have hj' : ¬ (i : ℕ) + 1 < j := fun h => by
        have := hlt h
        omega
      have h1 := hS.neighbour i j (by have := Fin.lt_def.1 hij; omega)
      rw [hdot] at h1
      rw [← hj]
      exact h1.imp neg_eq_zero.1 neg_eq_iff_eq_neg.1

/-- Two vectors of a configuration are joined by an edge of the intersection graph exactly when the
rows are neighbours. -/
theorem intersectionGraph_adj_iff (h : Lisca.IsConfig v R C) (ρ : Fin n ≃ R) (γ : Fin n ≃ C)
    (i j : Fin n) : (Published3.Lisca.intersectionGraph (vectors v ρ γ)).Adj i j ↔
      Lisca.Adj v R C (ρ i) (ρ j) := by
  constructor
  · rintro ⟨hij, h1⟩
    rw [vectors_dotProduct] at h1
    rcases h.ip_cases (ρ i).2 (ρ j).2 fun e => hij (ρ.injective (Subtype.ext e)) with h2 | h2
    · omega
    · exact h2.2
  · intro ha
    refine ⟨fun e => ha.spec.2.2.1 (by rw [e]), ?_⟩
    rw [vectors_dotProduct, ha.spec.2.2.2.1, neg_neg]

end Published3.Links.LiscaSubset
