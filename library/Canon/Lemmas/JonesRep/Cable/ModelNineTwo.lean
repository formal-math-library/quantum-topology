import Canon.Lemmas.JonesRep.Cable.ChaseStep
import Canon.Lemmas.JonesRep.Cable.ExceptNineTwo
import Canon.Lemmas.JonesRep.Cable.LamNe
import Canon.Lemmas.JonesRep.Cable.WalkCount

/-!
# The coarse model of two-strand cables at `r = 9`

The coarse walks for `r = 9`, `m = 2` visit the vertices `1`, `3`, `5`, `7`, with the edges
`1 - 3`, `3 - 3`, `3 - 5`, `5 - 5`, `5 - 7`, `7 - 7`; their numbers are counted in
`Canon.Lemmas.JonesRep.Cable.WalkCount`. This file runs the induction on the number of cables
for this model.

For the step (`JonesRep.Cable.dense_succ_of_table`) the sector of the vertex `1` has the single
block `3`. The sectors of `3` and `5` have the seed block `3` and the vertex `1`, whose only
neighbour is `3`; the vertex `3`, respectively `5`, is a neighbour of every block and has the top
channel with the sector. The sector of `7` has the seed block `5`, the vertex `3`, whose only
common neighbour with `7` is `5`, and the vertex `5` (`JonesRep.Cable.sector_nine_two`); at four
cables its blocks have two walks and one walk, and it is treated in
`Canon.Lemmas.JonesRep.Cable.ExceptNineTwo`.

Two sectors are separated by a block with at least two walks that lies in one of them only: the
block `3` for the sector `7` against the others, the block `5` for the sector `1` against `3`
and `5`, and the block `1` for the sectors `3` and `5` (`JonesRep.Cable.sep_nine_two`); at four
cables the block `1` is a single walk, and the sectors `3` and `5` are separated in
`Canon.Lemmas.JonesRep.Cable.ExceptNineTwo`.

* `JonesRep.Cable.mem_sectorImage_nine_two_three`: the sector `3` of four cables, the input of
  the separation of the sectors `3` and `5` of four cables.
* `JonesRep.Cable.dense_nine_two`: the claim of the induction for three cables gives it for
  every number of cables from three on. The scalars of the crossing of two cables are those of
  `JonesRep.Cable.cableBraid_mulVec_two_of_eq`, and the scalar of the top channel differs from
  the other two by `JonesRep.Cable.lam_nine_two_ne_lam_zero`.
-/

namespace JonesRep.Cable

open Matrix Face

/-- From three cables on, the sectors `3` and `5` for `r = 9`, `m = 2` have at least three and
at least two coarse walks. -/
theorem card_cpath_nine_two_ge {n : ℕ} (hn : 3 ≤ n) :
    3 ≤ Fintype.card (CPath 9 2 n 3) ∧ 2 ≤ Fintype.card (CPath 9 2 n 5) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | h
  · obtain ⟨-, h3, h5, -⟩ := card_nine_two_three
    omega
  · have h3 := three_le_card_nine_two (n := n) h (ℓ := 3) (by norm_num)
    have h5 := three_le_card_nine_two (n := n) h (ℓ := 5) (by norm_num)
    omega

/-- From two cables on, the sectors `1`, `3`, `5` for `r = 9`, `m = 2` have coarse walks. -/
theorem nonempty_cpath_nine_two {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (CPath 9 2 n 1) ∧ Nonempty (CPath 9 2 n 3) ∧ Nonempty (CPath 9 2 n 5) := by
  simp only [← Fintype.card_pos_iff]
  rcases Nat.eq_or_lt_of_le hn with rfl | h
  · obtain ⟨h1, h3, h5, -⟩ := card_nine_two_two
    omega
  · obtain ⟨h1, h3, h5, -⟩ := card_nine_two_pos (n := n) h
    exact ⟨h1, h3, h5⟩

/-- There is no coarse walk for `r = 9`, `m = 2` to a vertex other than `1`, `3`, `5`, `7`. -/
theorem card_cpath_nine_two_le_one {n ℓ : ℕ} (hℓ : ¬ (ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7)) :
    Fintype.card (CPath 9 2 n ℓ) ≤ 1 :=
  (card_nine_two_eq_zero (n := n) hℓ).le.trans (Nat.zero_le 1)

/-- **The sectors for `r = 9`, `m = 2`.** For `n ≥ 2`, every sector of `n + 2` cables other than
the sector `7` of four cables has no coarse walk (the vertices other than `1`, `3`, `5`, `7`),
or a single block (the vertex `1`), or the data of the chase: for the vertices `3` and `5` the
seed block `3`, the fibre of `1` and the top fibre of `3`, respectively `5`; for the vertex `7`
the seed block `5`, the fibre of `3` and the top fibre of `5`. -/
theorem sector_nine_two {n : ℕ} (hn : 2 ≤ n) {ℓ : ℕ} (h7 : ℓ = 7 → 3 ≤ n) :
    Fintype.card (CPath 9 2 (n + 2) ℓ) ≤ 1 ∨
      (∀ p q : CPath 9 2 (n + 2) ℓ, p.vertex (n + 1) = q.vertex (n + 1)) ∨
      ∃ c₀ a₀ a₁ : ℕ, Adm 9 2 c₀ ℓ ∧ 3 ≤ Fintype.card (CPath 9 2 (n + 1) c₀) ∧ Adm 9 2 a₀ c₀ ∧
        Nonempty (CPath 9 2 n a₀) ∧ (∀ x, Adm 9 2 a₀ x → Adm 9 2 x ℓ → x = c₀) ∧
        Adm 9 2 a₁ c₀ ∧ Nonempty (CPath 9 2 n a₁) ∧ TopAdm 9 2 a₁ ℓ ∧
        (∀ x, Adm 9 2 x ℓ → Nonempty (CPath 9 2 (n + 1) x) → Adm 9 2 a₁ x) ∧
        ∀ x x', Adm 9 2 x ℓ → Adm 9 2 x' ℓ → Fintype.card (CPath 9 2 (n + 1) x) = 1 →
          Fintype.card (CPath 9 2 (n + 1) x') = 1 → x = x' := by
  obtain ⟨g3, g5⟩ := card_cpath_nine_two_ge (n := n + 1) (by omega)
  obtain ⟨e1, e3, e5⟩ := nonempty_cpath_nine_two hn
  have hsing : ∀ x, Adm 9 2 1 x → x = 3 := fun x h => by
    unfold Adm at h
    omega
  by_cases hℓ : ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7
  · rcases hℓ with rfl | rfl | rfl | rfl
    · refine Or.inr (Or.inl fun p q => ?_)
      have h : ∀ x, Adm 9 2 x 1 → x = 3 := fun x h => hsing x h.symm
      rw [h _ p.adm_last, h _ q.adm_last]
    · refine Or.inr (Or.inr ⟨3, 1, 3, by decide, g3, by decide, e1, fun x h _ => hsing x h,
        by decide, e3, by decide, fun x h _ => h.symm, ?_⟩)
      have key : ∀ x, Adm 9 2 x 3 → Fintype.card (CPath 9 2 (n + 1) x) = 1 → x = 1 := by
        intro x h hc
        obtain rfl | rfl | rfl : x = 1 ∨ x = 3 ∨ x = 5 := by
          unfold Adm at h
          omega
        · rfl
        · omega
        · omega
      intro x x' hx hx' hc hc'
      rw [key x hx hc, key x' hx' hc']
    · refine Or.inr (Or.inr ⟨3, 1, 5, by decide, g3, by decide, e1, fun x h _ => hsing x h,
        by decide, e5, by decide, fun x h _ => h.symm, ?_⟩)
      have key : ∀ x, Adm 9 2 x 5 → Fintype.card (CPath 9 2 (n + 1) x) = 1 → x = 7 := by
        intro x h hc
        obtain rfl | rfl | rfl : x = 3 ∨ x = 5 ∨ x = 7 := by
          unfold Adm at h
          omega
        · omega
        · omega
        · rfl
      intro x x' hx hx' hc hc'
      rw [key x hx hc, key x' hx' hc']
    · have hn4 : 4 ≤ n + 1 := by
        have := h7 rfl
        omega
      have t5 : 3 ≤ Fintype.card (CPath 9 2 (n + 1) 5) :=
        three_le_card_nine_two hn4 (by norm_num)
      have t7 : 3 ≤ Fintype.card (CPath 9 2 (n + 1) 7) :=
        three_le_card_nine_two hn4 (by norm_num)
      refine Or.inr (Or.inr ⟨5, 3, 5, by decide, t5, by decide, e3, fun x h h' => ?_,
        by decide, e5, by decide, fun x h _ => ?_, ?_⟩)
      · unfold Adm at h h'
        omega
      · obtain rfl | rfl : x = 5 ∨ x = 7 := by
          unfold Adm at h
          omega
        · decide
        · decide
      · have key : ∀ x, Adm 9 2 x 7 → Fintype.card (CPath 9 2 (n + 1) x) = 1 → False := by
          intro x h hc
          obtain rfl | rfl : x = 5 ∨ x = 7 := by
            unfold Adm at h
            omega
          · omega
          · omega
        intro x x' hx _ hc _
        exact (key x hx hc).elim
  · exact Or.inl (card_cpath_nine_two_le_one hℓ)

/-- **Separation of the sectors for `r = 9`, `m = 2`.** For `n ≥ 3`, of two different sectors
of `n + 1` cables one has no coarse walk, or a block with at least two walks lies in exactly one
of them: the block `3` if one of the sectors is `7`, else the block `5` if one of them is `1`,
and the block `1`, from four cables on, for the sectors `3` and `5`. The sectors `3` and `5` of
four cables are left out. -/
theorem sep_nine_two {n : ℕ} (hn : 3 ≤ n) {ℓ ℓ' : Fin 9} (hne : ℓ ≠ ℓ')
    (h35 : n = 3 → ¬ ((ℓ : ℕ) = 3 ∧ (ℓ' : ℕ) = 5) ∧ ¬ ((ℓ : ℕ) = 5 ∧ (ℓ' : ℕ) = 3)) :
    Fintype.card (CPath 9 2 (n + 1) ℓ) ≤ 1 ∨ Fintype.card (CPath 9 2 (n + 1) ℓ') ≤ 1 ∨
      (∃ a : Fin 9, 2 ≤ Fintype.card (CPath 9 2 n a) ∧ Adm 9 2 a ℓ ∧ ¬ Adm 9 2 a ℓ') ∨
      ∃ a : Fin 9, 2 ≤ Fintype.card (CPath 9 2 n a) ∧ ¬ Adm 9 2 a ℓ ∧ Adm 9 2 a ℓ' := by
  obtain ⟨g3, g5⟩ := card_cpath_nine_two_ge hn
  have b3 : 2 ≤ Fintype.card (CPath 9 2 n (3 : Fin 9)) := le_trans (by norm_num) g3
  have b5 : 2 ≤ Fintype.card (CPath 9 2 n (5 : Fin 9)) := g5
  have hne' : (ℓ : ℕ) ≠ ℓ' := fun h => hne (Fin.ext h)
  by_cases hℓ : (ℓ : ℕ) = 1 ∨ (ℓ : ℕ) = 3 ∨ (ℓ : ℕ) = 5 ∨ (ℓ : ℕ) = 7
  swap
  · exact Or.inl (card_cpath_nine_two_le_one hℓ)
  by_cases hℓ' : (ℓ' : ℕ) = 1 ∨ (ℓ' : ℕ) = 3 ∨ (ℓ' : ℕ) = 5 ∨ (ℓ' : ℕ) = 7
  swap
  · exact Or.inr (Or.inl (card_cpath_nine_two_le_one hℓ'))
  -- the block `3` separates the sector `7` from the others
  by_cases h7 : (ℓ : ℕ) = 7
  · refine Or.inr (Or.inr (Or.inr ⟨3, b3, ?_, ?_⟩))
    · rw [h7]
      decide
    · rcases hℓ' with e | e | e | e
      · rw [e]
        decide
      · rw [e]
        decide
      · rw [e]
        decide
      · omega
  by_cases h7' : (ℓ' : ℕ) = 7
  · refine Or.inr (Or.inr (Or.inl ⟨3, b3, ?_, ?_⟩))
    · rcases hℓ with e | e | e | e
      · rw [e]
        decide
      · rw [e]
        decide
      · rw [e]
        decide
      · omega
    · rw [h7']
      decide
  -- the block `5` separates the sector `1` from the sectors `3` and `5`
  by_cases h1 : (ℓ : ℕ) = 1
  · refine Or.inr (Or.inr (Or.inr ⟨5, b5, ?_, ?_⟩))
    · rw [h1]
      decide
    · rcases hℓ' with e | e | e | e
      · omega
      · rw [e]
        decide
      · rw [e]
        decide
      · omega
  by_cases h1' : (ℓ' : ℕ) = 1
  · refine Or.inr (Or.inr (Or.inl ⟨5, b5, ?_, ?_⟩))
    · rcases hℓ with e | e | e | e
      · omega
      · rw [e]
        decide
      · rw [e]
        decide
      · omega
    · rw [h1']
      decide
  -- the block `1` separates the sectors `3` and `5`, from four cables on
  have hn4 : 4 ≤ n := by
    by_contra hlt
    have h := h35 (by omega)
    omega
  have b1 : 2 ≤ Fintype.card (CPath 9 2 n (1 : Fin 9)) :=
    le_trans (by norm_num) (three_le_card_nine_two (n := n) hn4 (ℓ := 1) (by norm_num))
  rcases hℓ with e | e | e | e
  · omega
  · refine Or.inr (Or.inr (Or.inl ⟨1, b1, ?_, ?_⟩))
    · rw [e]
      decide
    · rw [show (ℓ' : ℕ) = 5 by omega]
      decide
  · refine Or.inr (Or.inr (Or.inr ⟨1, b1, ?_, ?_⟩))
    · rw [e]
      decide
    · rw [show (ℓ' : ℕ) = 3 by omega]
      decide
  · omega

/-- The scalars of the crossing of two cables of two strands at `r = 9`, in the form asked by
the step of the induction. -/
theorem cableBraid_mulVec_nine_two (j : ℕ) (hj : j ≤ 2)
    (w : Path 9 (2 * 2) (2 * 2 + 1 - 2 * j) → ℂ) (hw : w ∈ cableSpace 9 2 2 (2 * 2 + 1 - 2 * j)) :
    cableBraid 9 2 2 (2 * 2 + 1 - 2 * j) 0 *ᵥ w = lam 9 2 j • w :=
  cableBraid_mulVec_two_of_eq (by omega) (Or.inl (by norm_num)) hw

/-- **The sector `3` of four cables for `r = 9`, `m = 2`.** If the claim of the induction holds
for three cables, every traceless skew-Hermitian matrix on the sector `3` of four cables is the
component of a traceless skew-Hermitian family of the Lie algebra: the chase with the seed block
`3`, the fibre of `1` and the top fibre of `3`. -/
theorem mem_sectorImage_nine_two_three (hd : Dense 9 (Adm 9 2) (lastBlock 9 2) 3)
    (Z : Matrix (CPath 9 2 4 (3 : Fin 9)) (CPath 9 2 4 (3 : Fin 9)) ℂ) (hZ : Zᴴ = -Z)
    (hZt : Z.trace = 0) : Z ∈ Face.sectorImage 9 (Adm 9 2) (lastBlock 9 2) 4 3 := by
  have hblock : ∀ p q : CPath 9 2 4 (3 : Fin 9), p.vertex 3 = q.vertex 3 → p ≠ q →
      Linked (Face.sectorImage 9 (Adm 9 2) (lastBlock 9 2) 4 3) p q := fun p q h hpq =>
    hd.linked_of_vertex_eq 3 hpq h
  rcases sector_nine_two (n := 2) le_rfl (ℓ := ((3 : Fin 9) : ℕ)) (by decide) with
    h | h | ⟨c₀, a₀, a₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  · exact mem_sectorImage_of_card_le_one h hZt
  · exact mem_of_forall_vertex_eq (Face.lieClosed_sectorImage 3) hblock h Z hZ hZt
  · exact chase (Face.lieClosed_sectorImage 3) (gen_mem_unitaryGroup le_rfl)
      (fun X hX => gen_conj_mem_sectorImage (le_refl _) (fun ℓ => gen_mem_unitaryGroup le_rfl)
        3 hX)
      (exists_topGen_eq_aeval cableBraid_mulVec_nine_two (by norm_num) (lam_zero 9 2)
        (fun j h0 hj => lam_nine_two_ne_lam_zero h0 hj) le_rfl)
      hblock (by decide) h1 h2 h3 h4 h5 h6 h7 (fun x hx hx' => topVec_ne_zero h8 hx hx') h9 h10
      Z hZ hZt

/-- **The model `r = 9`, `m = 2`.** If the claim of the induction holds for three cables, it
holds for any number of cables from three on. The step from three to four cables uses the two
exceptional facts of `Canon.Lemmas.JonesRep.Cable.ExceptNineTwo`, for the sector `7` and for the
separation of the sectors `3` and `5`. -/
theorem dense_nine_two (hd : Dense 9 (Adm 9 2) (lastBlock 9 2) 3) :
    ∀ n, 3 ≤ n → Dense 9 (Adm 9 2) (lastBlock 9 2) n
  | 0, h | 1, h | 2, h => absurd h (by omega)
  | 3, _ => hd
  | n + 4, _ => by
    have ih := dense_nine_two hd (n + 3) (by omega)
    refine dense_succ_of_table (n := n + 2) cableBraid_mulVec_nine_two (by norm_num)
      (lam_zero 9 2) (fun j h0 hj => lam_nine_two_ne_lam_zero h0 hj) ih (fun ℓ => ?_)
      fun ℓ ℓ' hne => ?_
    · -- the sectors
      by_cases h7 : (ℓ : ℕ) = 7 ∧ n = 0
      · obtain ⟨h7, rfl⟩ := h7
        obtain rfl : ℓ = 7 := Fin.ext h7
        exact Or.inr (Or.inr (Or.inr fun Z hZ hZt => mem_sectorImage_lastBlock_seven hd hZ hZt))
      · rcases sector_nine_two (n := n + 2) (by omega) (ℓ := ℓ) (by omega) with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
    · -- the separation
      by_cases h35 : n = 0 ∧ (((ℓ : ℕ) = 3 ∧ (ℓ' : ℕ) = 5) ∨ ((ℓ : ℕ) = 5 ∧ (ℓ' : ℕ) = 3))
      · obtain ⟨rfl, h35⟩ := h35
        obtain ⟨X, hX, hX3, hX5⟩ := exists_mem_su_lastBlock hd (mem_sectorImage_nine_two_three hd)
        rcases h35 with ⟨e, e'⟩ | ⟨e, e'⟩
        · obtain rfl : ℓ = 3 := Fin.ext e
          obtain rfl : ℓ' = 5 := Fin.ext e'
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨X, hX, hX3, hX5⟩)))))
        · obtain rfl : ℓ = 5 := Fin.ext e
          obtain rfl : ℓ' = 3 := Fin.ext e'
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨X, hX, hX5, hX3⟩)))))
      · rcases sep_nine_two (n := n + 2 + 1) (by omega) hne
            (fun h0 => ⟨fun h => h35 ⟨by omega, Or.inl h⟩, fun h => h35 ⟨by omega, Or.inr h⟩⟩)
          with h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

end JonesRep.Cable
