import Canon.Lemmas.JonesRep.Cable.ChaseStep
import Canon.Lemmas.JonesRep.Cable.LamNe
import Canon.Lemmas.JonesRep.Cable.WalkCount

/-!
# The coarse model of three-strand cables at `r = 9`

The coarse walks for `r = 9`, `m = 3` visit the odd vertices `1`, `3`, `5`, `7` after an even
number of cables and the even vertices `2`, `4`, `6`, `8` after an odd number, with the edges
`1 - 4`, `3 - 2`, `3 - 4`, `3 - 6`, `5 - 2`, `5 - 4`, `5 - 6`, `5 - 8`, `7 - 4`, `7 - 6`. Their
numbers are counted in `Canon.Lemmas.JonesRep.Cable.WalkCount`.

For the step of the induction on the number of cables (`JonesRep.Cable.dense_succ_of_table`) the
sectors of the vertices `1` and `8` have a single block (`4`, respectively `5`). The sectors of
`3`, `5`, `7` have the seed block `4` and the vertex `1`, whose only neighbour is `4`; a
neighbour of every block with the top channel to the sector is `5` for the sectors of `3` and
`5`, and `3` for the sector of `7`. The sectors of `2`, `4`, `6` have the seed block `5` and the
vertex `8`, whose only neighbour is `5`; a neighbour of every block with the top channel to the
sector is `6` for the sector of `2`, and `4` for the sectors of `4` and `6`
(`JonesRep.Cable.sector_nine_three`). The sectors are separated by their numbers of walks
(`JonesRep.Cable.card_nine_three_ne`).

* `JonesRep.Cable.dense_nine_three`: the claim of the induction for three cables gives it for
  every number of cables from three on. The scalars of the crossing of two cables are those of
  `JonesRep.Cable.cableBraid_mulVec_two_of_eq`, and the scalar of the top channel differs from
  the other three by `JonesRep.Cable.lam_nine_three_ne_lam_zero`.
-/

namespace JonesRep.Cable

open Matrix Face

/-- For `r = 9`, `m = 3` and at least two cables, every vertex among `1, …, 8` of the parity of
the number of cables plus one is the end of a coarse walk. -/
theorem nonempty_cpath_nine_three {n ℓ : ℕ} (hn : 2 ≤ n) (h0 : 0 < ℓ) (h9 : ℓ < 9)
    (hpar : (ℓ + n) % 2 = 1) : Nonempty (CPath 9 3 n ℓ) := by
  refine Fintype.card_pos_iff.1 ?_
  rcases Nat.lt_or_ge n 4 with h4 | h4
  · obtain rfl | rfl : n = 2 ∨ n = 3 := by omega
    · obtain ⟨t1, t3, t5, t7⟩ := card_nine_three_two
      obtain rfl | rfl | rfl | rfl : ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7 := by omega
      all_goals omega
    · obtain ⟨t2, t4, t6, t8⟩ := card_nine_three_three
      obtain rfl | rfl | rfl | rfl : ℓ = 2 ∨ ℓ = 4 ∨ ℓ = 6 ∨ ℓ = 8 := by omega
      all_goals omega
  · have h3 := three_le_card_nine_three h4 h0 h9 hpar
    omega

/-- **The table of the model `r = 9`, `m = 3`.** A sector of at least four cables has no coarse
walk, or a single block (the sectors of `1` and `8`), or the data of the chase: the seed block
`4` and the vertices `1` and `5` (sectors of `3` and `5`) or `1` and `3` (sector of `7`), the
seed block `5` and the vertices `8` and `6` (sector of `2`) or `8` and `4` (sectors of `4` and
`6`). -/
theorem sector_nine_three {n : ℕ} (hn : 2 ≤ n) (ℓ : ℕ) :
    Fintype.card (CPath 9 3 (n + 2) ℓ) ≤ 1 ∨
      (∀ p q : CPath 9 3 (n + 2) ℓ, p.vertex (n + 1) = q.vertex (n + 1)) ∨
      ∃ c₀ a₀ a₁ : ℕ, Adm 9 3 c₀ ℓ ∧ 3 ≤ Fintype.card (CPath 9 3 (n + 1) c₀) ∧ Adm 9 3 a₀ c₀ ∧
        Nonempty (CPath 9 3 n a₀) ∧ (∀ x, Adm 9 3 a₀ x → Adm 9 3 x ℓ → x = c₀) ∧
        Adm 9 3 a₁ c₀ ∧ Nonempty (CPath 9 3 n a₁) ∧ TopAdm 9 3 a₁ ℓ ∧
        (∀ x, Adm 9 3 x ℓ → Nonempty (CPath 9 3 (n + 1) x) → Adm 9 3 a₁ x) ∧
        ∀ x x', Adm 9 3 x ℓ → Adm 9 3 x' ℓ → Fintype.card (CPath 9 3 (n + 1) x) = 1 →
          Fintype.card (CPath 9 3 (n + 1) x') = 1 → x = x' := by
  have hone : ∀ x x', Fintype.card (CPath 9 3 (n + 1) x) = 1 →
      Fintype.card (CPath 9 3 (n + 1) x') = 1 → x = x' := fun x x' h h' => by
    rw [(card_nine_three_eq_one (by omega) h).2, (card_nine_three_eq_one (by omega) h').2]
  by_cases hℓ : ℓ = 0 ∨ 9 ≤ ℓ ∨ (ℓ + (n + 2)) % 2 = 0
  · exact Or.inl (by rw [card_nine_three_eq_zero hℓ]; exact Nat.zero_le 1)
  by_cases hpar : n % 2 = 0
  · -- an even number of cables: the sectors `1`, `3`, `5`, `7`
    have h3 : 3 ≤ Fintype.card (CPath 9 3 (n + 1) 4) := by
      obtain ⟨e1, e2, e3, e4⟩ := (card_nine_three_lt (n := n + 1) (by omega)).1 (by omega)
      omega
    have hne : ∀ a, a = 1 ∨ a = 3 ∨ a = 5 → Nonempty (CPath 9 3 n a) := fun a ha =>
      nonempty_cpath_nine_three hn (by omega) (by omega) (by omega)
    have hsing : ∀ x, Adm 9 3 1 x → x = 4 := fun x h => by
      unfold Adm at h
      omega
    obtain rfl | rfl | rfl | rfl : ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7 := by omega
    · refine Or.inr (Or.inl fun p q => ?_)
      have h : ∀ x, Adm 9 3 x 1 → x = 4 := fun x h => hsing x h.symm
      rw [h _ p.adm_last, h _ q.adm_last]
    · refine Or.inr (Or.inr ⟨4, 1, 5, by decide, h3, by decide, hne 1 (by omega),
        fun x h _ => hsing x h, by decide, hne 5 (by omega), by decide, fun x h _ => ?_,
        fun x x' _ _ => hone x x'⟩)
      unfold Adm at h ⊢
      omega
    · refine Or.inr (Or.inr ⟨4, 1, 5, by decide, h3, by decide, hne 1 (by omega),
        fun x h _ => hsing x h, by decide, hne 5 (by omega), by decide, fun x h _ => h.symm,
        fun x x' _ _ => hone x x'⟩)
    · refine Or.inr (Or.inr ⟨4, 1, 3, by decide, h3, by decide, hne 1 (by omega),
        fun x h _ => hsing x h, by decide, hne 3 (by omega), by decide, fun x h _ => ?_,
        fun x x' _ _ => hone x x'⟩)
      unfold Adm at h ⊢
      omega
  · -- an odd number of cables: the sectors `2`, `4`, `6`, `8`
    have h3 : 3 ≤ Fintype.card (CPath 9 3 (n + 1) 5) :=
      three_le_card_nine_three (by omega) (by omega) (by omega) (by omega)
    have hne : ∀ a, a = 4 ∨ a = 6 ∨ a = 8 → Nonempty (CPath 9 3 n a) := fun a ha =>
      nonempty_cpath_nine_three hn (by omega) (by omega) (by omega)
    have hsing : ∀ x, Adm 9 3 8 x → x = 5 := fun x h => by
      unfold Adm at h
      omega
    obtain rfl | rfl | rfl | rfl : ℓ = 2 ∨ ℓ = 4 ∨ ℓ = 6 ∨ ℓ = 8 := by omega
    · refine Or.inr (Or.inr ⟨5, 8, 6, by decide, h3, by decide, hne 8 (by omega),
        fun x h _ => hsing x h, by decide, hne 6 (by omega), by decide, fun x h _ => ?_,
        fun x x' _ _ => hone x x'⟩)
      unfold Adm at h ⊢
      omega
    · refine Or.inr (Or.inr ⟨5, 8, 4, by decide, h3, by decide, hne 8 (by omega),
        fun x h _ => hsing x h, by decide, hne 4 (by omega), by decide, fun x h _ => h.symm,
        fun x x' _ _ => hone x x'⟩)
    · refine Or.inr (Or.inr ⟨5, 8, 4, by decide, h3, by decide, hne 8 (by omega),
        fun x h _ => hsing x h, by decide, hne 4 (by omega), by decide, fun x h _ => ?_,
        fun x x' _ _ => hone x x'⟩)
      unfold Adm at h ⊢
      omega
    · refine Or.inr (Or.inl fun p q => ?_)
      have h : ∀ x, Adm 9 3 x 8 → x = 5 := fun x h => hsing x h.symm
      rw [h _ p.adm_last, h _ q.adm_last]

/-- **The model `r = 9`, `m = 3`.** If the claim of the induction holds for three cables, it
holds for any number of cables from three on. -/
theorem dense_nine_three (hd : Dense 9 (Adm 9 3) (lastBlock 9 3) 3) :
    ∀ n, 3 ≤ n → Dense 9 (Adm 9 3) (lastBlock 9 3) n
  | 0, h | 1, h | 2, h => absurd h (by omega)
  | 3, _ => hd
  | n + 4, _ => by
    have ih := dense_nine_three hd (n + 3) (by omega)
    refine dense_succ_of_table (n := n + 2) (μ := lam 9 3)
      (fun j hj w hw => cableBraid_mulVec_two_of_eq (by omega) (Or.inl (by norm_num)) hw)
      (by norm_num) (lam_zero 9 3) (fun j h0 hj => lam_nine_three_ne_lam_zero h0 hj) ih
      (fun ℓ => ?_) fun ℓ ℓ' hne => ?_
    · rcases sector_nine_three (n := n + 2) (by omega) ℓ with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    rcases card_nine_three_ne (n := n + 2 + 2) (by omega) ℓ ℓ' hne with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

end JonesRep.Cable
