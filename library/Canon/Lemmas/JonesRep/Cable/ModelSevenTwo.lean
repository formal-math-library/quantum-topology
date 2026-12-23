import Canon.Lemmas.JonesRep.Cable.ChaseStep
import Canon.Lemmas.JonesRep.Cable.LamNe
import Canon.Lemmas.JonesRep.Cable.WalkCount

/-!
# The coarse model of two-strand cables at `r = 7`

The coarse walks for `r = 7`, `m = 2` visit the vertices `1`, `3`, `5`, with the edges `1 - 3`,
`3 - 3`, `3 - 5`, `5 - 5`. Their numbers are counted in
`Canon.Lemmas.JonesRep.Cable.WalkCount`.

For the step of the induction on the number of cables (`JonesRep.Cable.dense_succ_of_table`) the
sector of the vertex `1` has the single block `3`; the sectors of `3` and `5` have the seed
block `3`, the vertex `1` whose only neighbour is `3`, and the vertex `3`, a neighbour of every
block with the top channel to `3` and to `5` (`JonesRep.Cable.sector_seven_two`). The sectors
are separated by their numbers of walks (`JonesRep.Cable.card_seven_two_ne`).

* `JonesRep.Cable.dense_seven_two`: the claim of the induction for three cables gives it for
  every number of cables from three on. The scalars of the crossing of two cables are those of
  `JonesRep.Cable.cableBraid_mulVec_two_of_eq`, and the scalar of the top channel differs from
  the other two by `JonesRep.Cable.lam_seven_two_ne_lam_zero`.
-/

namespace JonesRep.Cable

open Matrix Face

/-- From two cables on, the sectors `1`, `3`, `5` for `r = 7`, `m = 2` have coarse walks. -/
theorem nonempty_cpath_seven_two {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (CPath 7 2 n 1) ∧ Nonempty (CPath 7 2 n 3) ∧ Nonempty (CPath 7 2 n 5) := by
  simp only [← Fintype.card_pos_iff]
  rcases Nat.eq_or_lt_of_le hn with rfl | h
  · obtain ⟨h1, h3, h5⟩ := card_seven_two_two
    omega
  · obtain ⟨h1, h5, h3⟩ := card_seven_two_lt (n := n) h
    omega

/-- **The table of the model `r = 7`, `m = 2`.** A sector of at least four cables has no coarse
walk, or a single block (the sector of `1`), or the data of the chase (the sectors of `3` and
`5`: the seed block `3`, the vertex `1` and the vertex `3`). -/
theorem sector_seven_two {n : ℕ} (hn : 2 ≤ n) (ℓ : ℕ) :
    Fintype.card (CPath 7 2 (n + 2) ℓ) ≤ 1 ∨
      (∀ p q : CPath 7 2 (n + 2) ℓ, p.vertex (n + 1) = q.vertex (n + 1)) ∨
      ∃ c₀ a₀ a₁ : ℕ, Adm 7 2 c₀ ℓ ∧ 3 ≤ Fintype.card (CPath 7 2 (n + 1) c₀) ∧ Adm 7 2 a₀ c₀ ∧
        Nonempty (CPath 7 2 n a₀) ∧ (∀ x, Adm 7 2 a₀ x → Adm 7 2 x ℓ → x = c₀) ∧
        Adm 7 2 a₁ c₀ ∧ Nonempty (CPath 7 2 n a₁) ∧ TopAdm 7 2 a₁ ℓ ∧
        (∀ x, Adm 7 2 x ℓ → Nonempty (CPath 7 2 (n + 1) x) → Adm 7 2 a₁ x) ∧
        ∀ x x', Adm 7 2 x ℓ → Adm 7 2 x' ℓ → Fintype.card (CPath 7 2 (n + 1) x) = 1 →
          Fintype.card (CPath 7 2 (n + 1) x') = 1 → x = x' := by
  have hone : ∀ x x', Fintype.card (CPath 7 2 (n + 1) x) = 1 →
      Fintype.card (CPath 7 2 (n + 1) x') = 1 → x = x' := fun x x' h h' => by
    rw [(card_seven_two_eq_one (by omega) h).2, (card_seven_two_eq_one (by omega) h').2]
  by_cases hℓ : ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5
  swap
  · exact Or.inl (by rw [card_seven_two_eq_zero hℓ]; exact Nat.zero_le 1)
  have g3 : 3 ≤ Fintype.card (CPath 7 2 (n + 1) 3) := by
    obtain ⟨t1, t5, t3⟩ := card_seven_two_lt (n := n + 1) (by omega)
    omega
  obtain ⟨e1, e3, -⟩ := nonempty_cpath_seven_two hn
  have hsing : ∀ x, Adm 7 2 1 x → x = 3 := fun x h => by
    unfold Adm at h
    omega
  rcases hℓ with rfl | rfl | rfl
  · refine Or.inr (Or.inl fun p q => ?_)
    have h : ∀ x, Adm 7 2 x 1 → x = 3 := fun x h => hsing x h.symm
    rw [h _ p.adm_last, h _ q.adm_last]
  · exact Or.inr (Or.inr ⟨3, 1, 3, by decide, g3, by decide, e1, fun x h _ => hsing x h,
      by decide, e3, by decide, fun x h _ => h.symm, fun x x' _ _ => hone x x'⟩)
  · refine Or.inr (Or.inr ⟨3, 1, 3, by decide, g3, by decide, e1, fun x h _ => hsing x h,
      by decide, e3, by decide, fun x h _ => ?_, fun x x' _ _ => hone x x'⟩)
    unfold Adm at h ⊢
    omega

/-- **The model `r = 7`, `m = 2`.** If the claim of the induction holds for three cables, it
holds for any number of cables from three on. -/
theorem dense_seven_two (hd : Dense 7 (Adm 7 2) (lastBlock 7 2) 3) :
    ∀ n, 3 ≤ n → Dense 7 (Adm 7 2) (lastBlock 7 2) n
  | 0, h | 1, h | 2, h => absurd h (by omega)
  | 3, _ => hd
  | n + 4, _ => by
    have ih := dense_seven_two hd (n + 3) (by omega)
    refine dense_succ_of_table (n := n + 2) (μ := lam 7 2)
      (fun j hj w hw => cableBraid_mulVec_two_of_eq (by omega) (Or.inl (by norm_num)) hw)
      (by norm_num) (lam_zero 7 2) (fun j h0 hj => lam_seven_two_ne_lam_zero h0 hj) ih
      (fun ℓ => ?_) fun ℓ ℓ' hne => ?_
    · rcases sector_seven_two (n := n + 2) (by omega) ℓ with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    rcases card_seven_two_ne (n := n + 2 + 2) (by omega) ℓ ℓ' hne with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

end JonesRep.Cable
