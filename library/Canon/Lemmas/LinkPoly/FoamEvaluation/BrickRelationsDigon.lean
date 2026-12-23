/-
Two changes of the height of a column in the same direction, one after the other.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSlide
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSwitchAlgebra

/-!
# Digons on brick webs

Three bricks lie above each other in a column, the height changes by `δ * m` and then by `δ`, where
`δ` is a sign, and on each side the neighbours of the middle brick are level and on the same side
of all three heights.  Giving the middle brick the height of the upper one merges the changes to
one of `δ * (m + 1)`.  The families of the first height are the families of the merged one with
one of the `m + 1` pigments that change in it; this pigment changes last.

## Main definitions

* `GlFoam.Brick.CanMerge`: the hypotheses of a digon.
* `GlFoam.Brick.changing`: the pigments that change between two bricks.
* `GlFoam.Brick.mergeEquiv`: the bijection of families.

## Main results

* `GlFoam.Brick.familyDegree_mergeEquiv`: the degree of a family before merging.
* `GlFoam.Brick.moyEvaluation_merged`: the evaluations differ by a quantum integer.
* `GlFoam.Brick.sum_digonDegree`: the degrees of the pigments that may change last are
  `m - 2 t` for `t ≤ m`.
* `GlFoam.Brick.eq_zero_of_digon_rows`: the powers of the last pigment separate the choices.
-/

namespace GlFoam

namespace Brick

open Finsupp (single)

variable {H : ℤ × ℤ →₀ ℤ} {N : ℕ}

/-- Where no pigment steps down, every pigment follows the rule of signs. -/
theorem sign_rule_of_nonneg {ι : Type*} [Fintype ι] {x : ι → ℤ} (hx : ∀ a, 0 ≤ x a ∧ x a ≤ 1)
    {J : ℤ} (hJ : ∑ a, x a = J) (a : ι) : x a = 0 ∨ x a = J.sign := by
  rcases eq_or_ne (x a) 0 with h | h
  · exact Or.inl h
  have h1 : x a = 1 := by have := hx a; omega
  have : x a ≤ J := hJ ▸ Finset.single_le_sum (fun b _ => (hx b).1) (Finset.mem_univ a)
  rw [Int.sign_eq_one_of_pos (by omega)]
  exact Or.inr h1

/-- The sign of a change of `δ * (k + 1)`, for a sign `δ`. -/
theorem sign_mul_succ {δ : ℤ} (hδ : δ = 1 ∨ δ = -1) (k : ℕ) :
    (δ * ((k : ℤ) + 1)).sign = δ := by
  have hk : ((k : ℤ) + 1).sign = 1 := Int.sign_eq_one_of_pos (by omega)
  rw [Int.sign_mul, hk, mul_one]
  rcases hδ with rfl | rfl <;> rfl

/-- The hypotheses of a digon at the brick `(i, j + 1)`. -/
structure CanMerge (H : ℤ × ℤ →₀ ℤ) (i j δ : ℤ) (m : ℕ) : Prop where
  sign : δ = 1 ∨ δ = -1
  first : H (i, j + 1) - H (i, j) = δ * m
  second : H (i, j + 2) - H (i, j + 1) = δ
  left : H (i - 1, j + 2) = H (i - 1, j + 1)
  right : H (i + 1, j + 1) = H (i + 1, j)
  left_le : H (i, j) ≤ H (i - 1, j + 1) ∧ H (i, j + 2) ≤ H (i - 1, j + 1)
  right_le : H (i + 1, j) ≤ H (i, j) ∧ H (i + 1, j) ≤ H (i, j + 2)

/-- The height after a digon: the middle brick has the value of the upper one. -/
noncomputable abbrev merged (H : ℤ × ℤ →₀ ℤ) (i j : ℤ) : ℤ × ℤ →₀ ℤ :=
  copyValue H (i, j + 1) (i, j + 2)

/-- The pigments that change from the brick `p` to the brick `q`. -/
def changing (h : Fin N → ℤ × ℤ →₀ ℤ) (p q : ℤ × ℤ) : Finset (Fin N) :=
  Finset.univ.filter fun a => h a p ≠ h a q

/-- The pigments that change, by definition. -/
@[simp]
theorem mem_changing {h : Fin N → ℤ × ℤ →₀ ℤ} {p q : ℤ × ℤ} {a : Fin N} :
    a ∈ changing h p q ↔ h a p ≠ h a q := by simp [changing]

/-- The families of a height have its values. -/
theorem IsHeightFamily.sum_apply {h : Fin N → ℤ × ℤ →₀ ℤ} (hh : IsHeightFamily H h) (p : ℤ × ℤ) :
    ∑ a, h a p = H p := by
  rw [← Finsupp.finsetSum_apply, hh.1]

/-- Two changes in the same direction at the middle brick never fall on one pigment: merging takes
families to families. -/
theorem IsHeightFamily.merge {h : Fin N → ℤ × ℤ →₀ ℤ} {i j δ : ℤ} {m : ℕ}
    (hc : CanMerge H i j δ m) (hh : IsHeightFamily H h) :
    IsHeightFamily (merged H i j) fun a => merged (h a) i j := by
  refine hh.add_single (hh.sum_copy _ _) fun a s hs => ?_
  show jump (copyValue (h a) _ _) s = 0 ∨
    jump (copyValue (h a) _ _) s = (jump (copyValue H _ _) s).sign
  have h1 := hh.2 a ((i, j + 1), 0)
  have h2 := hh.2 a ((i, j + 2), 0)
  have h3 := hh.2 a ((i, j), 2)
  have h4 := hh.2 a ((i, j + 2), 1)
  have h5 := hh.2 a ((i + 1, j + 1), 2)
  have h6 := hh.jump_eq_zero a (s := ((i - 1, j + 2), 0)) (by
    simp [jump, leftBrick, rightBrick, hc.left, show j + 2 - 1 = j + 1 by ring])
  have h7 := hh.jump_eq_zero a (s := ((i + 1, j + 1), 0)) (by
    simp [jump, leftBrick, rightBrick, hc.right])
  simp only [jump, leftBrick, rightBrick, show j + 1 - 1 = j by ring,
    show j + 1 + 1 = j + 2 by ring, show j + 2 - 1 = j + 1 by ring,
    add_sub_cancel_right] at h1 h2 h3 h4 h5 h6 h7
  rcases segment_at_brick hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [jump, leftBrick, rightBrick, copyValue_apply, Prod.mk.injEq,
      show j + 1 - 1 = j by ring, show j + 1 + 1 = j + 2 by ring,
      show j + 2 - 1 = j + 1 by ring, add_sub_cancel_right, show i - 1 ≠ i by omega,
      show i + 1 ≠ i by omega, show j ≠ j + 1 by omega, show j + 2 ≠ j + 1 by omega, false_and,
      and_false, and_self, if_true, if_false, sub_self]
  · have hsum : H (i, j + 2) - H (i, j) = δ * ((m : ℤ) + 1) := by
      linarith [hc.first, hc.second]
    have hl := hc.left
    have hlo := hc.left_le
    have hb := rule_bounds h3 (by linarith)
    have ht := rule_bounds h4 (by linarith)
    rw [hsum, sign_mul_succ hc.sign]
    rw [hc.second] at h2
    rw [hc.first] at h1
    rcases m with _ | k
    · simp at h1
      rcases hc.sign with rfl | rfl <;> simp at h2 <;> omega
    · rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; rfl, sign_mul_succ hc.sign] at h1
      rcases hc.sign with rfl | rfl <;> simp at h2 <;> omega
  · rw [hc.left] at h4
    rw [show h a (i - 1, j + 1) = h a (i - 1, j + 2) by linarith]
    exact h4
  · exact h4
  · exact Or.inl trivial
  · exact h5
  · rw [hc.right] at h5
    rw [show h a (i + 1, j) = h a (i + 1, j + 1) by linarith]
    exact h5

/-- In a family of the merged height no pigment steps up to a neighbour on the right or down to one
on the left. -/
theorem HeightFamily.merged_bounds {i j δ : ℤ} {m : ℕ} (hc : CanMerge H i j δ m)
    (h : HeightFamily (merged H i j) N) (b : Fin N) :
    ((0 ≤ h.1 b (i - 1, j + 1) - h.1 b (i, j) ∧ h.1 b (i - 1, j + 1) - h.1 b (i, j) ≤ 1) ∧
      0 ≤ h.1 b (i - 1, j + 1) - h.1 b (i, j + 1) ∧
        h.1 b (i - 1, j + 1) - h.1 b (i, j + 1) ≤ 1) ∧
    (0 ≤ h.1 b (i, j) - h.1 b (i + 1, j) ∧ h.1 b (i, j) - h.1 b (i + 1, j) ≤ 1) ∧
      0 ≤ h.1 b (i, j + 1) - h.1 b (i + 1, j) ∧
        h.1 b (i, j + 1) - h.1 b (i + 1, j) ≤ 1 := by
  have h1 := h.2.2 b ((i, j), 2)
  have h2 := h.2.2 b ((i, j + 1), 1)
  have h3 := h.2.2 b ((i + 1, j), 1)
  have h4 := h.2.2 b ((i + 1, j), 2)
  simp [jump, leftBrick, rightBrick, copyValue_apply] at h1 h2 h3 h4
  exact ⟨⟨rule_bounds h1 (by linarith [hc.left_le.1]), rule_bounds h2 (by linarith [hc.left_le.2])⟩,
    rule_bounds h3 (by linarith [hc.right_le.1]), rule_bounds h4 (by linarith [hc.right_le.2])⟩

/-- Splitting off the last of the merged changes, as a pigment, gives a family. -/
theorem IsHeightFamily.split {h : Fin N → ℤ × ℤ →₀ ℤ} {i j δ : ℤ} {m : ℕ}
    (hc : CanMerge H i j δ m) (hh : IsHeightFamily (merged H i j) h) {c : Fin N}
    (hcS : c ∈ changing h (i, j + 1) (i, j)) :
    IsHeightFamily H fun a => h a + single (i, j + 1) (if a = c then -δ else 0) := by
  have hsum : H (i, j + 2) - H (i, j) = δ * ((m : ℤ) + 1) := by linarith [hc.first, hc.second]
  have key := hh.add_single (p := (i, j + 1)) (m := -δ)
    (d := fun a => if a = c then -δ else 0) (by simp) fun a s hs => ?_
  · have hH : merged H i j + single (i, j + 1) (-δ) = H := by
      rw [merged, copyValue, add_assoc, ← Finsupp.single_add, hc.second, add_neg_cancel,
        Finsupp.single_zero, add_zero]
    rwa [hH] at key
  have h1 : ∀ b, h b (i, j + 1) - h b (i, j) = 0 ∨ h b (i, j + 1) - h b (i, j) = δ := fun b => by
    have := hh.2 b ((i, j + 1), 0)
    simp only [jump, leftBrick, rightBrick, copyValue_apply, show j + 1 - 1 = j by ring,
      Prod.mk.injEq, show j ≠ j + 1 by omega, and_false, if_true, if_false, hsum,
      sign_mul_succ hc.sign] at this
    exact this
  have hcd : h c (i, j + 1) - h c (i, j) = δ :=
    (h1 c).resolve_left (sub_ne_zero.2 (mem_changing.1 hcS))
  have h2 : ∀ b, h b (i, j + 2) = h b (i, j + 1) := fun b => by
    have := hh.jump_eq_zero b (s := ((i, j + 2), 0)) (by
      simp [jump, leftBrick, rightBrick, copyValue_apply, show j + 2 - 1 = j + 1 by ring])
    simp only [jump, leftBrick, rightBrick, show j + 2 - 1 = j + 1 by ring] at this
    linarith
  have hL : ∀ b, h b (i - 1, j + 2) = h b (i - 1, j + 1) := fun b => by
    have := hh.jump_eq_zero b (s := ((i - 1, j + 2), 0)) (by
      simp [jump, leftBrick, rightBrick, copyValue_apply, hc.left,
        show j + 2 - 1 = j + 1 by ring])
    simp only [jump, leftBrick, rightBrick, show j + 2 - 1 = j + 1 by ring] at this
    linarith
  have hR : ∀ b, h b (i + 1, j + 1) = h b (i + 1, j) := fun b => by
    have := hh.jump_eq_zero b (s := ((i + 1, j + 1), 0)) (by
      simp [jump, leftBrick, rightBrick, copyValue_apply, hc.right])
    simp only [jump, leftBrick, rightBrick, add_sub_cancel_right] at this
    linarith
  -- no pigment steps up to a neighbour on the right or down to one on the left
  have hl := fun b => (HeightFamily.merged_bounds hc ⟨h, hh⟩ b).1
  have hr := fun b => (HeightFamily.merged_bounds hc ⟨h, hh⟩ b).2
  -- the value of a pigment at the middle brick is that at one of the other two
  have hmid : ∀ b, h b (i, j + 1) + (if b = c then -δ else 0) = h b (i, j) ∨
      h b (i, j + 1) + (if b = c then -δ else 0) = h b (i, j + 1) := fun b => by
    split_ifs with hb
    · exact Or.inl (by rw [hb]; linarith)
    · exact Or.inr (add_zero _)
  have hH : ∑ b, (h b (i, j + 1) + if b = c then -δ else 0) = H (i, j + 1) := by
    rw [Finset.sum_add_distrib, hh.sum_apply, Finset.sum_ite_eq', if_pos (Finset.mem_univ c),
      copyValue_apply, if_pos rfl]
    linarith [hc.second]
  have hval : ∀ x, x ≠ (i, j + 1) → ∑ b, h b x = H x := fun x hx => by
    rw [hh.sum_apply, copyValue_apply, if_neg hx]
  rcases segment_at_brick hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [jump, leftBrick, rightBrick, copyValue_apply, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_apply, Prod.mk.injEq,
      show j + 1 - 1 = j by ring, show j + 1 + 1 = j + 2 by ring,
      show j + 2 - 1 = j + 1 by ring, add_sub_cancel_right, show i ≠ i - 1 by omega,
      show i ≠ i + 1 by omega, show j + 1 ≠ j by omega, show j + 1 ≠ j + 2 by omega,
      show i - 1 ≠ i by omega, show i + 1 ≠ i by omega, show j ≠ j + 1 by omega,
      show j + 2 ≠ j + 1 by omega, false_and, and_false, and_self, if_true, if_false, add_zero]
  · rw [show H (i, j + 2) + -δ - H (i, j) = δ * m by linarith]
    split_ifs with hb
    · exact Or.inl (by rw [hb]; linarith)
    · rcases m with _ | k
      · refine Or.inl ?_
        rw [add_zero]
        rcases h1 a with ha | ha
        · exact ha
        · exfalso
          have hne : ({a, c} : Finset (Fin N)).card = 2 := Finset.card_pair hb
          have hge : ∀ b, 0 ≤ δ * (h b (i, j + 1) - h b (i, j)) := fun b => by
            rcases hc.sign with rfl | rfl <;> rcases h1 b with h' | h' <;> simp [h']
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a, c})
            fun b _ _ => hge b
          rw [Finset.sum_pair hb, ha, hcd, ← Finset.mul_sum, Finset.sum_sub_distrib, hh.sum_apply,
            hh.sum_apply, copyValue_apply, if_pos rfl, copyValue_apply, if_neg (by simp), hsum]
            at hle
          rcases hc.sign with rfl | rfl <;> simp at hle
      · rw [add_zero, show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; rfl,
          sign_mul_succ hc.sign]
        exact h1 a
  · rw [show H (i - 1, j + 1) - (H (i, j + 2) + -δ) = H (i - 1, j + 1) - H (i, j + 1) by
      linarith [hc.second]]
    refine sign_rule_of_nonneg (x := fun b => h b (i - 1, j + 1) -
      (h b (i, j + 1) + if b = c then -δ else 0)) (fun b => ?_) ?_ a
    · rcases hmid b with h' | h' <;> simp only [h']
      exacts [(hl b).1, (hl b).2]
    · rw [Finset.sum_sub_distrib, hH, hval _ (by simp)]
  · rw [show H (i - 1, j + 2) - (H (i, j + 2) + -δ) = H (i - 1, j + 1) - H (i, j + 1) by
      linarith [hc.second, hc.left], hL a]
    refine sign_rule_of_nonneg (x := fun b => h b (i - 1, j + 1) -
      (h b (i, j + 1) + if b = c then -δ else 0)) (fun b => ?_) ?_ a
    · rcases hmid b with h' | h' <;> simp only [h']
      exacts [(hl b).1, (hl b).2]
    · rw [Finset.sum_sub_distrib, hH, hval _ (by simp)]
  · rw [h2 a, show H (i, j + 2) - (H (i, j + 2) + -δ) = δ by ring]
    split_ifs with hb
    · rcases hc.sign with rfl | rfl <;> simp
    · simp
  · rw [show H (i, j + 2) + -δ - H (i + 1, j + 1) = H (i, j + 1) - H (i + 1, j) by
      linarith [hc.second, hc.right], hR a]
    refine sign_rule_of_nonneg (x := fun b => (h b (i, j + 1) + if b = c then -δ else 0) -
      h b (i + 1, j)) (fun b => ?_) ?_ a
    · rcases hmid b with h' | h' <;> simp only [h']
      exacts [(hr b).1, (hr b).2]
    · rw [Finset.sum_sub_distrib, hH, hval _ (by simp)]
  · rw [show H (i, j + 2) + -δ - H (i + 1, j) = H (i, j + 1) - H (i + 1, j) by
      linarith [hc.second]]
    refine sign_rule_of_nonneg (x := fun b => (h b (i, j + 1) + if b = c then -δ else 0) -
      h b (i + 1, j)) (fun b => ?_) ?_ a
    · rcases hmid b with h' | h' <;> simp only [h']
      exacts [(hr b).1, (hr b).2]
    · rw [Finset.sum_sub_distrib, hH, hval _ (by simp)]

/-- In a family of the merged height `m + 1` pigments change at the digon. -/
theorem IsHeightFamily.card_changing {h : Fin N → ℤ × ℤ →₀ ℤ} {i j δ : ℤ} {m : ℕ}
    (hc : CanMerge H i j δ m) (hh : IsHeightFamily (merged H i j) h) :
    (changing h (i, j + 1) (i, j)).card = m + 1 := by
  have hsum : H (i, j + 2) - H (i, j) = δ * ((m : ℤ) + 1) := by linarith [hc.first, hc.second]
  have h1 : ∀ b, h b (i, j + 1) - h b (i, j) =
      if b ∈ changing h (i, j + 1) (i, j) then δ else 0 := fun b => by
    have := hh.2 b ((i, j + 1), 0)
    simp only [jump, leftBrick, rightBrick, copyValue_apply, show j + 1 - 1 = j by ring,
      Prod.mk.injEq, show j ≠ j + 1 by omega, and_false, if_true, if_false, hsum,
      sign_mul_succ hc.sign] at this
    split_ifs with hb <;> simp [sub_eq_zero] at hb this ⊢
    exacts [this.resolve_left hb, hb]
  have h2 := Finset.sum_congr rfl fun b (_ : b ∈ Finset.univ) => h1 b
  rw [Finset.sum_sub_distrib, hh.sum_apply, hh.sum_apply, copyValue_apply, if_pos rfl,
    copyValue_apply, if_neg (by simp), hsum, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul] at h2
  have hne : δ ≠ 0 := by rcases hc.sign with rfl | rfl <;> simp
  have h3 : ((changing h (i, j + 1) (i, j)).card : ℤ) = (m : ℤ) + 1 :=
    mul_left_cancel₀ hne (by linarith)
  omega

/-- In a family before merging one pigment makes the second change. -/
theorem IsHeightFamily.exists_second {h : Fin N → ℤ × ℤ →₀ ℤ} {i j δ : ℤ} {m : ℕ}
    (hc : CanMerge H i j δ m) (hh : IsHeightFamily H h) :
    ∃ c, ∀ a, h a (i, j + 2) - h a (i, j + 1) = if a = c then δ else 0 := by
  have hsign : δ.sign = δ := by rcases hc.sign with rfl | rfl <;> rfl
  have h1 : ∀ a, h a (i, j + 2) - h a (i, j + 1) = 0 ∨
      h a (i, j + 2) - h a (i, j + 1) = δ := fun a => by
    have := hh.2 a ((i, j + 2), 0)
    simp only [jump, leftBrick, rightBrick, show j + 2 - 1 = j + 1 by ring, hc.second,
      hsign] at this
    exact this
  have h2 : ∑ a, (h a (i, j + 2) - h a (i, j + 1)) = δ := by
    rw [Finset.sum_sub_distrib, hh.sum_apply, hh.sum_apply, hc.second]
  have hne : δ ≠ 0 := by rcases hc.sign with rfl | rfl <;> simp
  set T := Finset.univ.filter fun a => h a (i, j + 2) - h a (i, j + 1) = δ
  have hx : ∀ a, h a (i, j + 2) - h a (i, j + 1) = if a ∈ T then δ else 0 := fun a => by
    rcases h1 a with h' | h' <;> simp [T, h', Ne.symm hne]
  have h3 : (T.card : ℤ) * δ = 1 * δ := by
    rw [one_mul]
    refine Eq.trans ?_ h2
    rw [Finset.sum_congr rfl fun a _ => hx a, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
  obtain ⟨c, hc'⟩ := Finset.card_eq_one.1 (Nat.cast_eq_one.1 (mul_right_cancel₀ hne h3))
  exact ⟨c, fun a => by rw [hx a, hc']; simp⟩

/-- The family before merging that belongs to a family of the merged height and a pigment that
changes in it. -/
noncomputable def splitFamily {i j δ : ℤ} {m : ℕ} (hc : CanMerge H i j δ m)
    (x : Σ h : HeightFamily (merged H i j) N, ↥(changing h.1 (i, j + 1) (i, j))) :
    HeightFamily H N :=
  ⟨fun a => x.1.1 a + single (i, j + 1) (if a = x.2.1 then -δ else 0), x.1.2.split hc x.2.2⟩

/-- A family of the merged height is level above the middle brick. -/
theorem HeightFamily.merged_level {i j : ℤ} (h : HeightFamily (merged H i j) N) (a : Fin N) :
    h.1 a (i, j + 2) = h.1 a (i, j + 1) := by
  have := h.2.jump_eq_zero a (s := ((i, j + 2), 0)) (by
    simp [jump, leftBrick, rightBrick, copyValue_apply, show j + 2 - 1 = j + 1 by ring])
  simp only [jump, leftBrick, rightBrick, show j + 2 - 1 = j + 1 by ring] at this
  linarith

/-- Merging undoes splitting. -/
theorem merged_splitFamily {i j δ : ℤ} {m : ℕ} (hc : CanMerge H i j δ m)
    (x : Σ h : HeightFamily (merged H i j) N, ↥(changing h.1 (i, j + 1) (i, j))) (a : Fin N) :
    merged ((splitFamily hc x).1 a) i j = x.1.1 a := by
  ext r
  simp only [splitFamily, copyValue_apply, Finsupp.coe_add, Pi.add_apply]
  by_cases hr : r = (i, j + 1)
  · subst hr
    simp [x.1.merged_level a]
  · simp [hr, Finsupp.single_eq_of_ne hr]

/-- Splitting is a bijection of families. -/
theorem splitFamily_bijective {i j δ : ℤ} {m : ℕ} (hc : CanMerge H i j δ m) :
    Function.Bijective (splitFamily (N := N) hc) := by
  have hne : δ ≠ 0 := by rcases hc.sign with rfl | rfl <;> simp
  constructor
  · intro x y e
    have e1 : x.1 = y.1 := Subtype.ext (funext fun a => by
      rw [← merged_splitFamily hc x a, ← merged_splitFamily hc y a, e])
    obtain ⟨h, c⟩ := x
    obtain ⟨h', c'⟩ := y
    obtain rfl : h = h' := e1
    have := congrArg (fun f : HeightFamily H N => f.1 c.1 (i, j + 1)) e
    simp only [splitFamily, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at this
    by_cases hcc : c.1 = c'.1
    · rw [Subtype.ext hcc]
    · simp [hcc, hne] at this
  · intro h
    obtain ⟨c, hc'⟩ := h.2.exists_second hc
    have hmem : c ∈ changing (fun a => merged (h.1 a) i j) (i, j + 1) (i, j) := by
      have hd := hc' c
      rw [if_pos rfl] at hd
      have h1 := h.2.2 c ((i, j + 1), 0)
      simp only [jump, leftBrick, rightBrick, show j + 1 - 1 = j by ring, hc.first] at h1
      simp only [mem_changing, copyValue_apply, Prod.mk.injEq, show j ≠ j + 1 by omega,
        and_false, if_true, if_false]
      intro he
      have h0 : h.1 c (i, j + 1) - h.1 c (i, j) = -δ := by linarith
      rcases m with _ | k
      · simp [h0, hne] at h1
      · rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; rfl, sign_mul_succ hc.sign,
          h0] at h1
        rcases hc.sign with rfl | rfl <;> omega
    refine ⟨⟨⟨fun a => merged (h.1 a) i j, h.2.merge hc⟩, ⟨c, hmem⟩⟩,
      Subtype.ext (funext fun a => ?_)⟩
    have hd := hc' a
    ext r
    simp only [splitFamily, Finsupp.coe_add, Pi.add_apply, copyValue_apply]
    by_cases hr : r = (i, j + 1)
    · subst hr
      simp only [if_true, Finsupp.single_eq_same]
      split_ifs at hd ⊢ <;> linarith
    · simp [hr, Finsupp.single_eq_of_ne hr]

/-- The families before merging are the families of the merged height with a choice of one of the
pigments that change in it. -/
noncomputable def mergeEquiv {i j δ : ℤ} {m : ℕ} (hc : CanMerge H i j δ m) :
    (Σ h : HeightFamily (merged H i j) N, ↥(changing h.1 (i, j + 1) (i, j))) ≃ HeightFamily H N :=
  Equiv.ofBijective _ (splitFamily_bijective hc)

/-- The family that belongs to a choice, pigment by pigment. -/
@[simp]
theorem mergeEquiv_apply {i j δ : ℤ} {m : ℕ} (hc : CanMerge H i j δ m)
    (x : Σ h : HeightFamily (merged H i j) N, ↥(changing h.1 (i, j + 1) (i, j))) (a : Fin N) :
    (mergeEquiv hc x).1 a = x.1.1 a + single (i, j + 1) (if a = x.2.1 then -δ else 0) := rfl

/-- The sums over pairs in the degree, for a change at one pigment. -/
theorem sum_pairs_single (S : Finset (Fin N)) (c : Fin N) :
    (∑ a, ∑ b, if a < b then ((if b = c ∧ a ∈ S then 1 else 0) -
        if a = c ∧ b ∈ S then (1 : ℤ) else 0) else 0) = -switchDegree S ∅ c := by
  have h1 : ∀ a b : Fin N, (if a < b then ((if b = c ∧ a ∈ S then 1 else 0) -
      if a = c ∧ b ∈ S then (1 : ℤ) else 0) else 0) =
      (if b = c then (if a < c ∧ a ∈ S then 1 else 0) else 0) -
        if a = c then (if c < b ∧ b ∈ S then 1 else 0) else 0 := fun a b => by
    by_cases hb : b = c <;> by_cases ha : a = c <;> subst_vars <;> split_ifs <;> simp_all
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm (f := fun a b => if a = c then (if c < b ∧ b ∈ S then (1 : ℤ) else 0) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, switchDegree, Finset.sum_empty, sub_zero]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by simp [hx]]
  refine Finset.sum_congr rfl fun x hx => ?_
  rcases lt_trichotomy c x with h | rfl | h
  · simp [orderSign, hx, h, h.not_gt]
  · simp [orderSign]
  · simp [orderSign, hx, h, h.not_gt]

/-- Lowering the middle brick of a merged digon by a sign, for one pigment against another, moves
the rotation number against the sign if both change, and not otherwise. -/
theorem turning_lowered {g : ℤ × ℤ →₀ ℤ} {i j e : ℤ} (htop : g (i, j + 2) = g (i, j + 1))
    (hl : g (i - 1, j + 2) = g (i - 1, j + 1)) (hr : g (i + 1, j + 1) = g (i + 1, j))
    (he : e = 1 ∨ e = -1) :
    (g (i, j) = g (i, j + 1) - e →
      turning (g + single (i, j + 1) (-e)) = turning g) ∧
    (g (i, j) = g (i, j + 1) ∧ g (i - 1, j + 1) = g (i, j + 1) ∧ g (i + 1, j) = g (i, j + 1) →
      turning (g + single (i, j + 1) (-e)) = turning g - e) := by
  have key := turning_sub_at_brick (g := g + single (i, j + 1) (-e)) (g' := g) (i := i)
    (j := j + 1) fun r hr' => by simp [Finsupp.single_eq_of_ne hr']
  simp only [cornerTurn, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Prod.mk.injEq,
    show j + 1 - 1 = j by ring, show j + 1 + 1 = j + 2 by ring,
    show j + 2 - 1 = j + 1 by ring, show j + 2 + 1 = j + 3 by ring,
    add_sub_cancel_right,
    show i ≠ i - 1 by omega, show i ≠ i + 1 by omega, show j + 1 ≠ j by omega,
    show j + 1 ≠ j + 2 by omega, false_and, and_false, and_self, if_true, if_false, add_zero,
    htop, hl, hr, lt_self_iff_false] at key
  constructor
  · intro hA
    rw [hA] at key
    rcases he with rfl | rfl <;> split_ifs at key <;> omega
  · rintro ⟨hA, hL, hR⟩
    rw [hA, hL, hR] at key
    rcases he with rfl | rfl <;> split_ifs at key <;> omega

/-- The rotation number of two pigments before merging. -/
theorem turning_splitFamily {i j δ : ℤ} {m : ℕ} (hc : CanMerge H i j δ m)
    (x : Σ h : HeightFamily (merged H i j) N, ↥(changing h.1 (i, j + 1) (i, j))) (a b : Fin N) :
    turning ((splitFamily hc x).1 a - (splitFamily hc x).1 b) = turning (x.1.1 a - x.1.1 b) +
      δ * ((if b = x.2.1 ∧ a ∈ changing x.1.1 (i, j + 1) (i, j) then 1 else 0) -
        if a = x.2.1 ∧ b ∈ changing x.1.1 (i, j + 1) (i, j) then 1 else 0) := by
  obtain ⟨h, c, hcS⟩ := x
  rcases eq_or_ne a b with rfl | hab
  · simp
  have hA : ∀ b, h.1 b (i, j + 1) - h.1 b (i, j) =
      if b ∈ changing h.1 (i, j + 1) (i, j) then δ else 0 := fun b => by
    have := h.2.2 b ((i, j + 1), 0)
    simp only [jump, leftBrick, rightBrick, copyValue_apply, show j + 1 - 1 = j by ring,
      Prod.mk.injEq, show j ≠ j + 1 by omega, and_false, if_true, if_false,
      show H (i, j + 2) - H (i, j) = δ * ((m : ℤ) + 1) by linarith [hc.first, hc.second],
      sign_mul_succ hc.sign] at this
    split_ifs with hb <;> simp [sub_eq_zero] at hb this ⊢
    exacts [this.resolve_left hb, hb]
  have hlevel : ∀ b, h.1 b (i - 1, j + 2) = h.1 b (i - 1, j + 1) ∧
      h.1 b (i + 1, j + 1) = h.1 b (i + 1, j) := fun b => by
    have h1 := h.2.jump_eq_zero b (s := ((i - 1, j + 2), 0)) (by
      simp [jump, leftBrick, rightBrick, copyValue_apply, hc.left,
        show j + 2 - 1 = j + 1 by ring])
    have h2 := h.2.jump_eq_zero b (s := ((i + 1, j + 1), 0)) (by
      simp [jump, leftBrick, rightBrick, copyValue_apply, hc.right])
    simp only [jump, leftBrick, rightBrick, show j + 2 - 1 = j + 1 by ring,
      add_sub_cancel_right] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have key : ∀ e : ℤ, e = 1 ∨ e = -1 → _ := fun e he =>
    turning_lowered (g := h.1 a - h.1 b) (i := i) (j := j)
    (by simp [h.merged_level]) (by simp [hlevel]) (by simp [hlevel]) he
  have hsd := hc.sign
  obtain ⟨⟨⟨la, la'⟩, la₁, la₁'⟩, ⟨ra, ra'⟩, ra₁, ra₁'⟩ := h.merged_bounds hc a
  obtain ⟨⟨⟨lb, lb'⟩, lb₁, lb₁'⟩, ⟨rb, rb'⟩, rb₁, rb₁'⟩ := h.merged_bounds hc b
  have hAa := hA a
  have hAb := hA b
  simp only [splitFamily]
  by_cases hac : a = c
  · subst hac
    simp only [if_true, hab.symm, Finsupp.single_zero, add_zero, false_and, if_false,
      true_and]
    rw [add_sub_right_comm, if_pos hcS] at *
    obtain ⟨k1, k2⟩ := key δ hsd
    split_ifs at hAb ⊢ with hb
    · rw [k2 ⟨by simp; omega, by simp; omega, by simp; omega⟩]; ring
    · rw [k1 (by simp; omega)]; ring
  · by_cases hbc : b = c
    · subst hbc
      simp only [if_true, hac, Finsupp.single_zero, add_zero, false_and, if_false,
        true_and, sub_zero]
      rw [show h.1 a - (h.1 b + single (i, j + 1) (-δ)) =
        h.1 a - h.1 b + single (i, j + 1) (- -δ) by rw [neg_neg, Finsupp.single_neg]; abel]
      rw [if_pos hcS] at hAb
      obtain ⟨k1, k2⟩ := key (-δ) (by omega)
      split_ifs at hAa ⊢ with ha
      · rw [k2 ⟨by simp; omega, by simp; omega, by simp; omega⟩]; ring
      · rw [k1 (by simp; omega)]; ring
    · simp [hac, hbc]

/-- **The degree of a family before merging**: with the pigment `c` changing last, it is that of
the merged family less `δ` times the changing pigments above `c` less those below. -/
theorem familyDegree_mergeEquiv {i j δ : ℤ} {m : ℕ} (hc : CanMerge H i j δ m)
    (x : Σ h : HeightFamily (merged H i j) N, ↥(changing h.1 (i, j + 1) (i, j))) :
    familyDegree (mergeEquiv hc x).1 = familyDegree x.1.1 -
      δ * switchDegree (changing x.1.1 (i, j + 1) (i, j)) ∅ x.2.1 := by
  rw [sub_eq_add_neg, ← mul_neg, ← sum_pairs_single, familyDegree, familyDegree, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a < b
  · simp only [if_pos hab]
    exact turning_splitFamily hc x a b
  · simp [hab]

/-- **The degrees of a digon.**  The pigments that may change last give the degrees `m - 2 t`,
`t ≤ m`: a pigment gives those of the others above it less those below, times a sign. -/
theorem sum_digonDegree {M : Type*} [AddCommGroup M] (φ : ℤ → M) {S : Finset (Fin N)} {m : ℕ}
    (hS : S.card = m + 1) :
    ∑ c ∈ S, φ (switchDegree S ∅ c) = ∑ t ∈ Finset.range (m + 1), φ ((m : ℤ) - 2 * t) := by
  rw [sum_switchDegree φ (Finset.disjoint_empty_right S) (n := m + 1) (by simp [hS]),
    Finset.sum_empty, zero_add]
  refine Finset.sum_congr rfl fun t _ => congrArg φ ?_
  push_cast
  ring

open Classical in
/-- **The digon multiplies the evaluation**: by `T (δ (2 t - m))`, summed over `t ≤ m`. -/
theorem moyEvaluation_merged {i j δ : ℤ} {m : ℕ} (hc : CanMerge H i j δ m) :
    (web H).moyEvaluation N = (web (merged H i j)).moyEvaluation N *
      ∑ t ∈ Finset.range (m + 1), LaurentPolynomial.T (δ * (2 * (t : ℤ) - m)) := by
  rw [moyEvaluation_web, moyEvaluation_web, ← Fintype.sum_equiv (mergeEquiv hc) _ _ fun _ => rfl,
    Fintype.sum_sigma, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [familyDegree_mergeEquiv, sub_eq_add_neg (familyDegree h.1), LaurentPolynomial.T_add,
    ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_coe_sort (changing h.1 (i, j + 1) (i, j)) fun c => LaurentPolynomial.T
      (-(δ * switchDegree (changing h.1 (i, j + 1) (i, j)) ∅ c)),
    sum_digonDegree (fun z => LaurentPolynomial.T (-(δ * z))) (h.2.card_changing hc)]
  exact Finset.sum_congr rfl fun t _ => by congr 1; ring

open MvPolynomial in
/-- A vector on the pigments that may change last which all their powers up to `m` annihilate is
zero. -/
theorem eq_zero_of_digon_rows {ι k K : Type*} [DecidableEq ι] [CommRing k] [IsDomain k] [Field K]
    (f : MvPolynomial ι k →+* K) (hf : Function.Injective f) {S : Finset ι} {m : ℕ}
    (hS : S.card = m + 1) (U : S → K) (hU : ∀ c, U c ≠ 0) (w : S → K)
    (h : ∀ t : Fin (m + 1), ∑ c, U c * f (X c.1) ^ (t : ℕ) * w c = 0) : w = 0 :=
  eq_zero_of_switch_rows (Q := ∅) f hf (Finset.disjoint_empty_right S) (n := m + 1)
    (by simp [hS]) (fun q => absurd q.2 (Finset.notMem_empty _)) U
    (fun q => absurd q.2 (Finset.notMem_empty _)) hU (fun q => absurd q.2 (Finset.notMem_empty _))
    (fun q => absurd q.2 (Finset.notMem_empty _)) w
    (fun q => absurd q.2 (Finset.notMem_empty _)) h

end Brick

end GlFoam
