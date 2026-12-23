/-
The degrees of the membranes in the surfaces of sl2 foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.LetterMoves
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Levels
import Canon.Lemmas.FoamCategories.Sl2.Webs.Movies

/-!
# The degrees of membranes between the rows of a ladder

The surface of an elementary foam between drawn ladders is a membrane, or two for an exchange.  The
degree of a membrane labelled `1` counts the lines labelled `1` that reach its brick.  So the
surface has the degree of the foam.

* `FoamCat.Sl2.thinDegree_slide`: rungs that move.
* `FoamCat.Sl2.IsTwoRow.thinDegree_eq`: foams that change the labels between two rows.
* `FoamCat.Sl2.thinDegree_exchange`: exchanges.
-/

open PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)

noncomputable section

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m : ℕ} {ℓ : Labels m} {w w' p q : Rows m} {H H' H'' : ℤ × ℤ →₀ ℤ}

/-- The degree of a membrane labelled `1`, from the heights round the brick. -/
theorem thinDegree_eq (H : ℤ × ℤ →₀ ℤ) (i j : ℤ) : thinDegree H (i, j) =
    ((H (i, j - 1) - H (i - 1, j)) % 2 + (H (i + 1, j - 1) - H (i, j - 1)) % 2 +
      (H (i + 1, j) - H (i + 1, j - 1)) % 2 + (H (i, j + 1) - H (i + 1, j)) % 2 +
      (H (i - 1, j + 1) - H (i, j + 1)) % 2 + (H (i - 1, j) - H (i - 1, j + 1)) % 2) / 2 - 1 := by
  have h : ∀ z : ℤ, (if Odd z then 1 else 0 : ℕ) = z % 2 := fun z => by
    split_ifs with hz
    · rw [Int.odd_iff.1 hz]; rfl
    · rw [Int.even_iff.1 (Int.not_odd_iff_even.1 hz)]; rfl
  rw [thinDegree, Finset.card_filter, Int.natCast_div, Nat.cast_sum]
  simp only [h]
  rw [Fin.sum_univ_six]
  rfl

/-- A membrane between two lines that go straight on has degree zero. -/
theorem thinDegree_eq_zero {i j : ℤ} (h₀ : H (i, j + 1) = H (i, j + 2))
    (h₂ : H (i + 2, j) = H (i + 2, j + 1))
    (h₁ : H (i + 1, j) - H (i + 1, j + 2) = 1 ∨ H (i + 1, j) - H (i + 1, j + 2) = -1) :
    thinDegree H (i + 1, j + 1) = 0 := by
  rw [thinDegree_eq, add_sub_cancel_right, add_sub_cancel_right, add_assoc i, add_assoc j,
    one_add_one_eq_two]
  omega

/-- A membrane beside a line that turns there has degree one if there is a line labelled `1` on that
side, and zero otherwise. -/
theorem thinDegree_eq_mod {i j : ℤ} (h₀ : H (i, j + 1) = H (i, j + 2))
    (h₂ : H (i + 2, j) - H (i + 2, j + 1) = 1 ∨ H (i + 2, j) - H (i + 2, j + 1) = -1)
    (h₁ : H (i + 1, j) - H (i + 1, j + 2) = 1 ∨ H (i + 1, j) - H (i + 1, j + 2) = -1) :
    thinDegree H (i + 1, j + 1) = (H (i + 2, j + 1) - H (i + 1, j + 2)) % 2 := by
  rw [thinDegree_eq, add_sub_cancel_right, add_sub_cancel_right, add_assoc i, add_assoc j,
    one_add_one_eq_two]
  omega

/-- The labels of a web between two rows are at most `2`. -/
theorem Shows.label_bounds (hH : Shows ℓ w H) {j : ℕ} (hj : j ≤ w.length) {i : ℕ} (hi : i < m) :
    H (i, j) ≤ H ((i : ℤ) + 1, j) ∧ H ((i : ℤ) + 1, j) ≤ H (i, j) + 2 := by
  obtain ⟨ℓ', -, h⟩ := hH.succ hj
  have := h ⟨i, hi⟩
  have := (ℓ' ⟨i, hi⟩).2
  simp only at *
  omega

/-- The heights of a web at two rows in three columns. -/
theorem Shows.heights {x₁ x₂ : Option (Rung m)} (hH : Shows ℓ (w ++ [x₁, x₂] ++ w') H) {i : ℕ}
    (hi : i ≤ m) :
    H (i, w.length) - H (i, (w.length : ℤ) + 1) =
        x₁.elim 0 (fun r => if i = (r.step.2 : ℕ) + 1 then (r.step.1 : ℤ) * r.label else 0) ∧
      H (i, (w.length : ℤ) + 1) - H (i, (w.length : ℤ) + 2) =
        x₂.elim 0 (fun r => if i = (r.step.2 : ℕ) + 1 then (r.step.1 : ℤ) * r.label else 0) := by
  refine ⟨Shows.sub_row (w := w) (o := x₁) (w' := x₂ :: w') (by simpa using hH) hi, ?_⟩
  have := Shows.sub_row (w := w ++ [x₁]) (o := x₂) (w' := w') (by simpa using hH) hi
  simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one, add_assoc,
    one_add_one_eq_two] at this
  exact this

/-- A rung labelled `1` that moves to the next row sweeps a membrane of degree zero. -/
theorem thinDegree_slide {x₁ x₂ : Option (Rung m)} (hH : Shows ℓ (w ++ [x₁, x₂] ++ w') H)
    {a : Step m} (h : x₁ = none ∧ x₂ = some (.single a) ∨ x₁ = some (.single a) ∧ x₂ = none) :
    thinDegree H (((a.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) = 0 := by
  have ha := a.2.2
  have h₀ := hH.heights (i := a.2) (by omega)
  have h₁ := hH.heights (i := a.2 + 1) (by omega)
  have h₂ := hH.heights (i := a.2 + 2) (by omega)
  have e : (((a.2 : ℕ) : ℤ) + 1 + 1) = a.2 + 2 := by ring
  have e' : ((w.length : ℤ) + 1 + 1) = w.length + 2 := by ring
  rw [thinDegree_eq, add_sub_cancel_right, add_sub_cancel_right, e, e']
  push_cast at h₁ h₂
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [Rung.step, Rung.label] at h₀ h₁ h₂ <;>
    rcases Int.units_eq_one_or a.1 with h | h <;> simp only [h] at h₁ <;> push_cast at h₁ <;> omega

/-- Where a word of two rungs acts, its first rung does. -/
theorem exists_act_of_pair {r r' : Rung m} {ℓ : Labels m}
    (h : (wordAct Rung.act [r, r'] (some ℓ)).isSome) :
    ∃ ℓ₁ ℓ₂, r'.act (some ℓ) = some ℓ₁ ∧ r.act (some ℓ₁) = some ℓ₂ := by
  obtain ⟨ℓ₂, h⟩ := Option.isSome_iff_exists.1 h
  rcases h₁ : r'.act (some ℓ) with _ | ℓ₁
  · rw [wordAct_cons, wordAct_cons, wordAct_nil, h₁] at h
    exact absurd h (by simp)
  · exact ⟨ℓ₁, ℓ₂, rfl, by rw [← h₁]; exact h⟩

/-- The degree of an elementary foam that changes the labels between two rows is half the number of
uprights labelled `1` that it meets, less one. -/
theorem IsTwoRow.degree_eq {lo hi : List (Rung m)} {P : Piece m lo hi} (h : IsTwoRow P p q)
    (hP : P.IsFoam ℓ) {a : Step m} (ha : ∀ r ∈ lo ++ hi, r.step.2 = a.2) :
    P.degree ℓ = ((ℓ a.left : ℕ) : ℤ) % 2 + ((ℓ a.right : ℕ) : ℤ) % 2 - 1 := by
  have key : ∀ b : Step m, b.2 = a.2 → ((ℓ a.left : ℕ) : ℤ) % 2 + ((ℓ a.right : ℕ) : ℤ) % 2 =
      ((ℓ b.target : ℕ) : ℤ) % 2 + ((ℓ b.source : ℕ) : ℤ) % 2 := fun b h => by
    have h₁ : b.left = a.left := by simp [Step.left, h]
    have h₂ : b.right = a.right := by simp [Step.right, h]
    rw [Step.source, Step.target, h₁, h₂]
    split_ifs
    exacts [rfl, add_comm _ _]
  cases h with
  | create b =>
    obtain ⟨ℓ₁, ℓ₂, h₁, -⟩ := exists_act_of_pair (hP.2.1 ▸ hP.1)
    obtain ⟨b₁, b₂⟩ := act_bounds h₁
    simp only [Rung.step, Rung.label, Step.source_reverse, Step.target_reverse] at b₁ b₂
    rw [degree_create, key b (ha (.single b) (by simp))]
    omega
  | annihilate b =>
    obtain ⟨ℓ₁, ℓ₂, h₁, -⟩ := exists_act_of_pair hP.1
    obtain ⟨b₁, b₂⟩ := act_bounds h₁
    simp only [Rung.step, Rung.label, Step.source_reverse, Step.target_reverse] at b₁ b₂
    rw [degree_annihilate, key b (ha (.single b) (by simp))]
    omega
  | split b =>
    obtain ⟨ℓ₁, h₁⟩ := Option.isSome_iff_exists.1 hP.1
    obtain ⟨b₁, b₂⟩ := act_bounds (l := .double b) h₁
    simp only [Rung.step, Rung.label] at b₁ b₂
    rw [key b (ha (.single b) (by simp)), Piece.degree]
    omega
  | merge b =>
    obtain ⟨ℓ₁, h₁⟩ := Option.isSome_iff_exists.1 (hP.2.1 ▸ hP.1)
    obtain ⟨b₁, b₂⟩ := act_bounds (l := .double b) h₁
    simp only [Rung.step, Rung.label] at b₁ b₂
    rw [key b (ha (.single b) (by simp)), Piece.degree]
    omega

/-- The membrane of an elementary foam that changes the labels between two rows has its degree. -/
theorem IsTwoRow.thinDegree_eq {lo hi : List (Rung m)} {P : Piece m lo hi} (h : IsTwoRow P p q)
    (hH : Shows ℓ (w ++ p ++ w') H) {ℓ' : Labels m} (hP : P.IsFoam ℓ')
    (hw' : wordAct Rung.act w'.reduceOption (some ℓ) = some ℓ') {a : Step m}
    (ha : ∀ r ∈ lo ++ hi, r.step.2 = a.2) :
    thinDegree H (((a.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) = P.degree ℓ' := by
  have hn := a.2.2
  have hlen : p.length = 2 := by cases h <;> rfl
  have e : (((a.2 : ℕ) : ℤ) + 1 + 1) = a.2 + 2 := by ring
  have e' : ((w.length : ℤ) + 1 + 1) = w.length + 2 := by ring
  obtain ⟨ℓ₂, h₂, hs⟩ := hH.succ (j := (w ++ p).length) (by simp)
  rw [List.drop_left, hw'] at h₂
  obtain rfl := Option.some_injective _ h₂
  rw [List.length_append, hlen] at hs
  have s₀ := hs a.left
  have s₁ := hs a.right
  simp only [Step.left, Step.right] at s₀ s₁
  push_cast at s₀ s₁
  rw [e] at s₁
  rw [h.degree_eq hP ha, FoamCat.Sl2.thinDegree_eq, add_sub_cancel_right, add_sub_cancel_right, e,
    e', Step.left, Step.right]
  obtain ⟨x₁, x₂, rfl⟩ := List.length_eq_two.1 hlen
  have h₀ := hH.heights (i := a.2) (by omega)
  have h₁ := hH.heights (i := a.2 + 1) (by omega)
  have h₂ := hH.heights (i := a.2 + 2) (by omega)
  push_cast at h₁ h₂
  cases h with
  | create b =>
    simp at h₀ h₁ h₂
    omega
  | annihilate b =>
    have hb : b.2 = a.2 := ha (.single b) (by simp)
    simp [Rung.step, Rung.label, Step.reverse, hb] at h₀ h₁ h₂
    omega
  | split b =>
    have hb : b.2 = a.2 := ha (.single b) (by simp)
    simp [Rung.step, Rung.label, hb] at h₀ h₁ h₂
    omega
  | merge b =>
    have hb : b.2 = a.2 := ha (.single b) (by simp)
    simp [Rung.step, Rung.label, hb] at h₀ h₁ h₂
    omega

/-- The two membranes of an exchange have its degree. -/
theorem thinDegree_exchange {a b : Step m} (hab : a.2 ≠ b.2)
    (hH : Shows ℓ (w ++ [some (.single a), some (.single b)] ++ w') H)
    (hH'' : Shows ℓ (w ++ [some (.single b), some (.single a)] ++ w') H'')
    (hd : H' = H + single (((b.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) (-(b.1 : ℤ)))
    (hd' : H'' = H' + single (((a.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) (a.1 : ℤ)) (ℓ' : Labels m) :
    thinDegree H (((b.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) +
      thinDegree H' (((a.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) = (Piece.exchange a b).degree ℓ' := by
  have ha := a.2.2
  have hb := b.2.2
  have hne : (a.2 : ℕ) ≠ b.2 := fun h => hab (Fin.ext h)
  have v₁ : ∀ i j : ℤ, H' (i, j) = H (i, j) -
      if i = (b.2 : ℕ) + 1 ∧ j = w.length + 1 then (b.1 : ℤ) else 0 := fun i j => by
    rw [hd, Finsupp.add_apply, Finsupp.single_apply]
    simp only [Prod.mk.injEq, eq_comm]
    split_ifs <;> ring
  have v' : ∀ i j : ℤ, ¬(i = (b.2 : ℕ) + 1 ∧ j = w.length + 1) → H' (i, j) = H (i, j) :=
    fun i j hij => by rw [v₁, if_neg hij, sub_zero]
  have v₂ : ∀ i j : ℤ, H'' (i, j) = H' (i, j) +
      if i = (a.2 : ℕ) + 1 ∧ j = w.length + 1 then (a.1 : ℤ) else 0 := fun i j => by
    rw [hd', Finsupp.add_apply, Finsupp.single_apply]
    simp only [Prod.mk.injEq, eq_comm]
  have hsign := fun c : Step m => (Int.units_eq_one_or c.1).imp (congrArg Units.val)
    (congrArg Units.val)
  have ha' := hsign a
  have hb' := hsign b
  simp only [Units.val_one, Units.val_neg] at ha' hb'
  have h := fun (i : ℕ) (hi : i ≤ m) => hH.heights hi
  simp only [Option.elim_some, Rung.step, Rung.label, Nat.cast_one, mul_one] at h
  have a₀ := h a.2 (by omega)
  have a₁ := h (a.2 + 1) (by omega)
  have a₂ := h (a.2 + 2) (by omega)
  have b₀ := h b.2 (by omega)
  have b₁ := h (b.2 + 1) (by omega)
  have b₂ := h (b.2 + 2) (by omega)
  clear h
  push_cast at a₁ a₂ b₁ b₂
  have e : ((a.2 : ℕ) : ℤ) + 1 + 1 = a.2 + 2 := by ring
  have e' : ((b.2 : ℕ) : ℤ) + 1 + 1 = b.2 + 2 := by ring
  have hu : a.1 = b.1 ↔ (a.1 : ℤ) = b.1 := Units.ext_iff
  by_cases hn : (a.2 : ℕ) + 1 ≠ b.2 ∧ (b.2 : ℕ) + 1 ≠ a.2
  · simp (disch := omega) only [if_neg, if_true] at a₀ a₁ a₂ b₀ b₁ b₂
    rw [thinDegree_eq_zero (by omega) (by omega) (by omega), thinDegree_eq_zero
      (by rw [v' _ _ (by omega), v' _ _ (by omega)]; omega)
      (by rw [v' _ _ (by omega), v' _ _ (by omega)]; omega)
      (by rw [v' _ _ (by omega), v' _ _ (by omega)]; omega), Piece.degree, if_neg (by omega),
      add_zero]
  obtain hn | hn : (a.2 : ℕ) + 1 = b.2 ∨ (b.2 : ℕ) + 1 = a.2 := by omega
  · have k := hH''.label_bounds (j := w.length + 1) (by simp) (i := a.2 + 1) (by omega)
    have k₀ := hH.label_bounds (j := w.length) (by simp) (i := a.2 + 1) (by omega)
    have k₁ := hH.label_bounds (j := w.length + 1) (by simp) (i := a.2 + 1) (by omega)
    have k₂ := hH.label_bounds (j := w.length + 2) (by simp) (i := a.2 + 1) (by omega)
    push_cast at k k₀ k₁ k₂
    rw [e] at k k₀ k₁ k₂
    simp (disch := omega) only [if_neg, if_true, if_pos hn, if_pos hn.symm] at a₀ a₁ a₂ b₀ b₁ b₂
    have hv : H' ((a.2 : ℕ) + 2, w.length + 1) = H ((a.2 : ℕ) + 2, w.length + 1) - b.1 := by
      rw [v₁, if_pos (by omega)]
    rw [v₂, v₂, if_pos (by omega), if_neg (by omega), hv, v' _ _ (by omega)] at k
    rw [thinDegree_eq_zero (by omega) (by omega) (by omega), thinDegree_eq_mod
      (by rw [v' _ _ (by omega), v' _ _ (by omega)]; omega)
      (by rw [v' _ _ (by omega), hv]; omega)
      (by rw [v' _ _ (by omega), v' _ _ (by omega)]; omega), hv, v' _ _ (by omega), Piece.degree]
    simp only [hu]
    split_ifs <;> omega
  · have k := hH''.label_bounds (j := w.length + 1) (by simp) (i := b.2 + 1) (by omega)
    have k₀ := hH.label_bounds (j := w.length) (by simp) (i := b.2 + 1) (by omega)
    have k₁ := hH.label_bounds (j := w.length + 1) (by simp) (i := b.2 + 1) (by omega)
    have k₂ := hH.label_bounds (j := w.length + 2) (by simp) (i := b.2 + 1) (by omega)
    push_cast at k k₀ k₁ k₂
    rw [e'] at k k₀ k₁ k₂
    simp (disch := omega) only [if_neg, if_true, if_pos hn, if_pos hn.symm] at a₀ a₁ a₂ b₀ b₁ b₂
    have hv : H' ((a.2 : ℕ), w.length + 1) = H ((a.2 : ℕ), w.length + 1) - b.1 := by
      rw [v₁, if_pos (by omega)]
    have hv' : H' ((b.2 : ℕ) + 1, w.length + 1) = H ((b.2 : ℕ) + 1, w.length + 1) - b.1 := by
      rw [v₁, if_pos (by omega)]
    rw [v₂, v₂, if_neg (by omega), if_pos (by omega), hv', v' _ _ (by omega)] at k
    rw [thinDegree_eq_mod (by omega) (by omega) (by omega), thinDegree_eq_zero
      (by rw [hv, v' _ _ (by omega)]; omega)
      (by rw [v' _ _ (by omega), v' _ _ (by omega)]; omega)
      (by rw [v' _ _ (by omega), v' _ _ (by omega)]; omega), Piece.degree]
    simp only [hu]
    split_ifs <;> omega

end FoamCat.Sl2
