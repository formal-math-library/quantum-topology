/-
The Jucys–Murphy elements commute with the idempotents of the first column.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Counting
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Degenerate
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Monodromy
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Transposed

/-!
# The first column is separated by the Jucys–Murphy elements

`jm n` commutes with the idempotent of `[1 ^ n]`: for `q ≠ ±1` by the monodromy, and at `q = ±1`
because, by induction on `n`, the step down the column and the step to the side have different
eigenvalues, so that the idempotent of the step down is a polynomial in elements that commute.

* `TubaWenzl.Tower.IsLabelled.goodAt_of_forall_ne`: the induction.
* `TubaWenzl.Tower.IsLabelled.colVal_ne_up_two`,
  `TubaWenzl.Tower.IsLabelled.colVal_ne_up_three`: the eigenvalues differ at two and at three
  boxes.
* `TubaWenzl.Tower.IsLabelled.goodAt`: the conclusion.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat

universe w v u

namespace TubaWenzl.Tower.IsLabelled

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] {S : Set YoungDiagram} {Y : YoungDiagram → C} {P : Param k}
  {T : Tower P fun n => End (lpow (Y oneBox) n)}
  {p : ExactPairing (Y oneBox) (Y oneBox)} {γ : k} {c : T.IsLabelled p γ S}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Two levels above the step back up the column commutes with the Jucys–Murphy element. -/
theorem commute_jm_incl_colPrev {n : ℕ} (h0 : colDiagram n ∈ S) (hn1 : colDiagram (n + 1) ∈ S)
    (hg : c.GoodAt n h0) (hg1 : c.GoodAt (n + 1) hn1) :
    Commute (T.jm (n + 2)) (T.incl (n + 2) (c.colEdge (n + 1) hn1 (colPrev h0))) := by
  obtain ⟨-, hw, hU, -⟩ := (c.isSplitting n h0).back (c.isSplitting (n + 1) hn1)
    (i := colNext hn1) (j := colPrev h0) (hsupp_colIdem h0 hn1)
    (c.cond_colEdge n h0 (colNext hn1)) (jm_mul_colEdge hg (colNext hn1))
    (colEdge_mul_jm hg (colNext hn1))
  have hz : Commute (T.jm (n + 2)) (T.incl (n + 2) (T.incl (n + 1) (c.colIdem (n + 1) hn1))) :=
    T.commute_jm_incl_incl hg1
  have h : Commute (T.jm (n + 2))
      (T.incl (n + 2) (c.colWeight n h0 (colNext hn1).1 • c.colEdge (n + 1) hn1 (colPrev h0))) := by
    rw [← hU, map_mul, map_mul]
    exact (hz.mul_right (T.commute_jm_e n)).mul_right hz
  rw [← inv_smul_smul₀ hw (c.colEdge (n + 1) hn1 (colPrev h0)), map_smul]
  exact h.smul_right _

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The separation of one step. -/
theorem goodAt_add_two {n : ℕ} (hn : colDiagram (n + 2) ∈ S) (hn1 : colDiagram (n + 1) ∈ S)
    (h0 : colDiagram n ∈ S) (hg : c.GoodAt n h0) (hg1 : c.GoodAt (n + 1) hn1)
    (hne : colHook n ∈ S → c.colVal (n + 1) hn1 (colHook n) ≠ P.up (n + 1)) :
    c.GoodAt (n + 2) hn := by
  classical
  set v : k := if colHook n ∈ S then c.colVal (n + 1) hn1 (colHook n) else P.up (n + 1) + 1
  have hv : P.up (n + 1) - v ≠ 0 := sub_ne_zero.2 fun e => by
    by_cases h : colHook n ∈ S
    · exact hne h (by simpa [v, h] using e.symm)
    · simp [v, h] at e
  set E := T.incl (n + 1) (c.colIdem (n + 1) hn1)
  set pd := c.colEdge (n + 1) hn1 (colPrev h0)
  have hE : Commute (T.jm (n + 2)) (T.incl (n + 2) E) := T.commute_jm_incl_incl hg1
  have hd : Commute (T.jm (n + 2)) (T.incl (n + 2) pd) := commute_jm_incl_colPrev h0 hn1 hg hg1
  have hj : Commute (T.jm (n + 2)) (T.incl (n + 2) (T.jm (n + 1) * E)) := by
    rw [map_mul]
    exact (T.commute_jm_succ (n + 1)).mul_right hE
  have key : T.jm (n + 1) * E - v • E - (P.down (n + 1) - v) • pd =
      (P.up (n + 1) - v) • c.colIdem (n + 2) hn := by
    simp only [E, ← (c.isSplitting (n + 1) hn1).sum, Finset.mul_sum, Finset.smul_sum,
      jm_mul_colEdge hg1, ← Finset.sum_sub_distrib, ← sub_smul]
    rw [Finset.sum_eq_add (colNext hn) (colPrev h0)
      (fun e => by have := colDiagram_injective (congrArg Subtype.val e); omega)]
    · rw [colVal_next hg1 hn, colVal_back h0 hn1 hg hg1, c.colEdge_next]
      exact add_sub_cancel_right _ _
    · intro σ _ hσ
      rcases (adjacent_colDiagram_iff n _).1 σ.2.2 with e | e | e
      · exact absurd (Subtype.ext e) hσ.2
      · exact absurd (Subtype.ext e) hσ.1
      · have h : colHook n ∈ S := e ▸ σ.2.1
        simp [v, h, e]
    · exact fun e => absurd (Finset.mem_univ _) e
    · exact fun e => absurd (Finset.mem_univ _) e
  have h : Commute (T.jm (n + 2))
      (T.incl (n + 2) ((P.up (n + 1) - v) • c.colIdem (n + 2) hn)) := by
    rw [← key, map_sub, map_sub, map_smul, map_smul]
    exact (hj.sub_right (hE.smul_right _)).sub_right (hd.smul_right _)
  rw [GoodAt, ← inv_smul_smul₀ hv (c.colIdem (n + 2) hn), map_smul]
  exact h.smul_right _

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The induction along the column.** -/
theorem goodAt_of_forall_ne (N : ℕ)
    (hne : ∀ j, j + 2 ≤ N → ∀ hj : colDiagram (j + 1) ∈ S, colDiagram (j + 2) ∈ S →
      colHook j ∈ S → (∀ m ≤ j + 1, ∀ hm, c.GoodAt m hm) →
        c.colVal (j + 1) hj (colHook j) ≠ P.up (j + 1)) :
    ∀ n ≤ N, ∀ hn, c.GoodAt n hn := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hN hn
    rcases n with _ | _ | j
    · exact c.goodAt_zero hn
    · exact c.goodAt_one hn
    · have h1 := c.colDiagram_mem_of_le hn (show j + 1 ≤ j + 2 by omega)
      have h0 := c.colDiagram_mem_of_le hn (show j ≤ j + 2 by omega)
      exact goodAt_add_two hn h1 h0 (ih j (by omega) (by omega) h0)
        (ih (j + 1) (by omega) (by omega) h1)
        fun h => hne j (by omega) h1 hn h fun m hm hm' => ih m (by omega) (by omega) hm'

omit [IsAlgClosed k] [IsTensor k C] in
/-- Away from `q = ±1` the monodromy gives the commutation. -/
theorem goodAt_of_eta_ne_zero (hη : P.eta ≠ 0) (n : ℕ) (hn : colDiagram n ∈ S) :
    c.GoodAt n hn :=
  c.power.commute_jm_incl hη n _

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- At `[1]` the two eigenvalues differ as `q ^ 2 ≠ -1`. -/
theorem colVal_ne_up_one (hn : colDiagram 1 ∈ S) : c.colVal 1 hn (colHook 0) ≠ P.up 1 := by
  rw [colVal_one, P.up_succ, show P.up 0 = 0 from rfl, Param.below, mul_zero, add_zero]
  intro e
  refine c.q_sq_ne ?_
  rw [sq]
  nth_rw 2 [e]
  rw [mul_neg, mul_inv_cancel₀ P.q.ne_zero]

variable [IsSemisimple C] [CharZero k] (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S)
  (h₃ : (threeRow ∈ S ∧ hookThree ∈ S ∧ YoungDiagram.ofRowLens [3, 1] (by decide) ∈ S) ∨
    (hookThree ∈ S ∧ threeCol ∈ S ∧ YoungDiagram.ofRowLens [2, 1, 1] (by decide) ∈ S) ∨
    (threeRow ∈ S ∧ hookThree ∈ S ∧ threeCol ∈ S))
  (hHook : ∀ j, colDiagram (j + 2) ∈ S → colHook j ∈ S)
  (hHook' : ∀ j, rowDiagram (j + 2) ∈ S → rowHook j ∈ S)

include h₂ h₁₁ h₃ in
/-- At `[1, 1]` the two eigenvalues differ. -/
theorem colVal_ne_up_two (hη : P.eta = 0) (hn : colDiagram 2 ∈ S) (hg2 : c.GoodAt 2 hn) :
    c.colVal 2 hn (colHook 1) ≠ P.up 2 := fun hv =>
  c.labelling.false_of_hom_twoRow_twoCol_eq_zero k h₂ h₁₁ h₃ (Or.inl fun _ hμ hc =>
    hom_eq_zero_of_colVal_two hη hn (colHook_zero ▸ h₂) hg2 hv hμ hc)

include h₂ h₁₁ h₃ in
/-- The commutation up to three boxes. -/
theorem goodAt_of_le_three : ∀ n ≤ 3, ∀ hn, c.GoodAt n hn := by
  by_cases hη : P.eta = 0
  swap
  · exact fun n _ => goodAt_of_eta_ne_zero hη n
  refine goodAt_of_forall_ne 3 fun j hj hj1 _ _ hg => ?_
  rcases j with _ | _ | j
  · exact colVal_ne_up_one hj1
  · exact colVal_ne_up_two h₂ h₁₁ h₃ hη hj1 (hg 2 le_rfl hj1)
  · omega

include h₂ h₁₁ h₃ hHook hHook' in
/-- At `[1, 1, 1]` the two eigenvalues differ. -/
theorem colVal_ne_up_three (hη : P.eta = 0) (hn : colDiagram 3 ∈ S) (hh : colHook 2 ∈ S)
    (h1 : P.shifted 1 ≠ 0) : c.colVal 3 hn (colHook 2) ≠ P.up 3 := by
  intro hv
  have hn2 := c.colDiagram_mem_of_le hn (show 2 ≤ 3 by omega)
  have h21 : hookThree ∈ S := by rcases h₃ with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ <;> exact h
  have hg := goodAt_of_le_three (c := c) h₂ h₁₁ h₃
  by_cases h3 : threeRow ∈ S
  · exact c.labelling.false_of_hom_twoRow_twoCol_eq_zero k h₂ h₁₁ h₃ (Or.inr ⟨h3,
      colDiagram_three ▸ hn, hh, hom_eq_zero_of_colVal_three hη hn2 (colHook_zero ▸ h₂) hn
        (hHook 1 hn) hh hHook hg h1 hv⟩)
  have h2 := P.qz_two_ne_zero_of_sq_ne c.q_sq_ne
  obtain ⟨C, -, -, -, hval⟩ := exists_column_of_goodAt (show 2 ≤ 3 by omega) hn hHook hg
  have e := ((C.gen 3 (by omega) le_rfl).merge_up ((hval 2 hn le_rfl).trans hv)).eq_colPoly
    (P.q : k)
  rw [sub_self, mul_zero, mul_zero, zero_mul, zero_mul, add_zero, add_zero, P.colPoly_side] at e
  have hs0 : P.shifted (1 - ((3 : ℕ) : ℤ)) = 0 :=
    (mul_eq_zero.1 e.symm).resolve_left (mul_ne_zero (mul_ne_zero
      (mul_ne_zero P.q.ne_zero (inv_ne_zero P.r.ne_zero)) (C.shifted_two_add_one_ne h2 h1).1)
      (C.qz_ne_zero h2 h1 (by omega) le_rfl))
  obtain ⟨s, hs, -, hE⟩ := Column.shifted_eq_of_eq_zero hs0
  obtain ⟨p', T', c'⟩ := c.exists_transpose
  have hc2 : colDiagram 2 ∈ YoungDiagram.transpose ⁻¹' S := by
    show (colDiagram 2).transpose ∈ S
    rwa [colDiagram_two, twoCol_transpose]
  have hh1 : colHook 1 ∈ YoungDiagram.transpose ⁻¹' S := by
    show (colHook 1).transpose ∈ S
    rwa [show (colHook 1).transpose = hookThree from YoungDiagram.ext (by decide)]
  have hc3 : colDiagram 3 ∉ YoungDiagram.transpose ⁻¹' S := fun h => h3 (by
    rw [show threeRow = (colDiagram 3).transpose from YoungDiagram.ext (by decide)]
    exact h)
  have hg' : ∀ m ≤ 2, ∀ hm, c'.GoodAt m hm := goodAt_of_forall_ne 2 fun j hj hj1 _ _ _ => by
    obtain rfl : j = 0 := by omega
    exact colVal_ne_up_one hj1
  obtain ⟨R, -, hR, hRo, -⟩ := exists_column_of_goodAt (c := c') le_rfl hc2 hHook' hg'
  have h2' := P.transpose.qz_two_ne_zero_of_sq_ne c'.q_sq_ne
  have h1' : P.transpose.shifted 1 ≠ 0 := by
    rw [P.transpose_shifted, hE]
    rcases hs with rfl | rfl <;> simp
  obtain ⟨-, hd, -⟩ := R.symplectic_bound h2' h1' (hRo hc3) (hR hh1)
  have hd3 : P.d = 1 + s * P.qz 2 := by
    have := hE 0
    rw [P.shifted_zero, show (0 : ℤ) + ((3 : ℕ) : ℤ) - 1 = 2 by norm_num] at this
    linear_combination this
  have hqq := Param.q_mul_q_of_eta hη
  have hη' : P.transpose.eta = 0 := P.transpose_eta.trans hη
  have hqq' := Param.q_mul_q_of_eta hη'
  have hq5 : P.transpose.qz 5 = 5 := by
    have h := P.transpose.up_eq 5
    rw [Param.up_of_eta hη' 5, zpow_natCast] at h
    have := P.transpose.q.ne_zero
    field_simp at h
    push_cast at h
    linear_combination h + 5 * ((P.transpose.q : k) ^ 4 + (P.transpose.q : k) ^ 2 + 1) * hqq'
  have hq2 : P.qz 2 = 2 * P.q := by
    have := sub_eq_zero.1 hη
    rw [P.qz_two, ← this]
    ring
  rw [Param.transpose_d, hd3, show 2 * ((2 : ℕ) : ℤ) + 1 = 5 by norm_num, hq5, hq2] at hd
  have : (4 : k) = 25 := by
    rcases hs with rfl | rfl
    · linear_combination (2 * (P.q : k) - 5) * hd - 4 * hqq
    · linear_combination (-2 * (P.q : k) - 5) * hd - 4 * hqq
  norm_num at this

include h₂ h₁₁ h₃ hHook hHook' in
/-- **The commutation along the whole column.** -/
theorem goodAt (h1 : P.shifted 1 ≠ 0) (n : ℕ) (hn : colDiagram n ∈ S) : c.GoodAt n hn := by
  by_cases hη : P.eta = 0
  swap
  · exact goodAt_of_eta_ne_zero hη n hn
  refine goodAt_of_forall_ne n (fun j hj hj1 _ hh hg => ?_) n le_rfl hn
  rcases j with _ | _ | _ | j
  · exact colVal_ne_up_one hj1
  · exact colVal_ne_up_two h₂ h₁₁ h₃ hη hj1 (hg 2 le_rfl hj1)
  · exact colVal_ne_up_three h₂ h₁₁ h₃ hHook hHook' hη hj1 hh h1
  · exact colVal_ne_up hη hj1 hh hHook hg h1

end TubaWenzl.Tower.IsLabelled
