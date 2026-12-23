/-
Sliding a change of the height of a column along the column.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWebDegree
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Slides on brick webs

Three bricks lie above each other in a column, and the height changes between the lower two only.
Giving the middle brick the height of the lower one moves the change one brick up.  If, on each
side, the two neighbours of the middle brick are level, or lie on the same side of both heights and
change against the change of the column, this is a bijection of height families: the new height of
every pigment at the middle brick is its height at the lower brick.

## Main definitions

* `GlFoam.Brick.copyValue`: a height with the value at one brick copied to another.
* `GlFoam.Brick.CanSlide`: the hypotheses of a slide.
* `GlFoam.Brick.slideEquiv`: the bijection of families.

## Main results

* `GlFoam.Brick.familyDegree_slideEquiv`: a slide keeps the degree of every family.
* `GlFoam.Brick.moyEvaluation_slid`: a slide keeps the evaluation.
* `GlFoam.Brick.IsHeightFamily.add_single`: changing a family at one brick.
* `GlFoam.Brick.sign_rule_of_square`: the rule of signs across the diagonal of a square of jumps.
-/

namespace GlFoam

namespace Brick

open Finsupp (single)

variable {H : ℤ × ℤ →₀ ℤ} {N : ℕ}

/-- The six segments at a brick. -/
theorem segment_at_brick {p : ℤ × ℤ} {s : Segment} (h : leftBrick s = p ∨ rightBrick s = p) :
    s = (p, 0) ∨ s = (p, 1) ∨ s = (p, 2) ∨ s = ((p.1, p.2 + 1), 0) ∨
      s = ((p.1 + 1, p.2), 1) ∨ s = ((p.1 + 1, p.2 - 1), 2) := by
  obtain ⟨i, j⟩ := p
  obtain ⟨⟨i', j'⟩, k⟩ := s
  fin_cases k <;> simp [leftBrick, rightBrick, Prod.ext_iff] at h ⊢ <;> omega

/-- A change at one brick does not touch the segments away from it. -/
theorem jump_single_of_ne {p : ℤ × ℤ} {m : ℤ} {s : Segment} (hl : leftBrick s ≠ p)
    (hr : rightBrick s ≠ p) : jump (single p m) s = 0 := by
  simp [jump, Finsupp.single_eq_of_ne hl, Finsupp.single_eq_of_ne hr]

/-- A family changed at one brick is a family, if the rule of signs holds at that brick. -/
theorem IsHeightFamily.add_single {h : Fin N → ℤ × ℤ →₀ ℤ} (hh : IsHeightFamily H h) {p : ℤ × ℤ}
    {m : ℤ} {d : Fin N → ℤ} (hd : ∑ a, d a = m)
    (hs : ∀ a s, leftBrick s = p ∨ rightBrick s = p → jump (h a + single p (d a)) s = 0 ∨
      jump (h a + single p (d a)) s = (jump (H + single p m) s).sign) :
    IsHeightFamily (H + single p m) fun a => h a + single p (d a) := by
  refine ⟨by rw [Finset.sum_add_distrib, hh.1, ← Finsupp.single_finsetSum, hd], fun a s => ?_⟩
  by_cases hsp : leftBrick s = p ∨ rightBrick s = p
  · exact hs a s hsp
  · simp only [not_or] at hsp
    simp only [jump_add, jump_single_of_ne hsp.1 hsp.2, add_zero]
    exact hh.2 a s

/-- A pigment does not step down where the height does not. -/
theorem rule_bounds {u v U V : ℤ} (h : u - v = 0 ∨ u - v = (U - V).sign) (hUV : 0 ≤ U - V) :
    0 ≤ u - v ∧ u - v ≤ 1 := by
  rcases hUV.eq_or_lt with h' | h'
  · rw [← h', Int.sign_zero] at h
    omega
  · rw [Int.sign_eq_one_of_pos h'] at h
    omega

/-- The rule of signs read the other way. -/
theorem sign_rule_swap {u v U V : ℤ} (h : u - v = 0 ∨ u - v = (U - V).sign) :
    v - u = 0 ∨ v - u = (V - U).sign := by
  rw [show V - U = -(U - V) by ring, Int.sign_neg]
  omega

/-- The rule of signs across the diagonal of a square of four jumps. -/
theorem sign_rule_of_square {A B C D x y u w : ℤ} (hx : x = 0 ∨ x = A.sign)
    (hy : y = 0 ∨ y = B.sign) (hu : u = 0 ∨ u = C.sign) (hw : w = 0 ∨ w = D.sign)
    (hxy : x + y = u + w) (hAB : A + B = C + D)
    (hc : A = 0 ∨ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ A + B ∧ A * D ≤ 0) :
    x + y = 0 ∨ x + y = (A + B).sign := by
  rcases hc with rfl | ⟨hB, hC, hE, hAD⟩
  · simp only [Int.sign_zero, or_self] at hx
    subst hx
    simpa using hy
  have hy' : 0 ≤ y ∧ y ≤ B ∧ y ≤ 1 := by
    rcases hB.eq_or_lt with rfl | h
    · simp at hy; omega
    · rw [Int.sign_eq_one_of_pos h] at hy; omega
  have hu' : 0 ≤ u ∧ u ≤ C ∧ u ≤ 1 := by
    rcases hC.eq_or_lt with rfl | h
    · simp at hu; omega
    · rw [Int.sign_eq_one_of_pos h] at hu; omega
  rcases hE.eq_or_lt with hE0 | hE1
  · rcases lt_trichotomy A 0 with hA | hA | hA
    · rw [Int.sign_eq_neg_one_of_neg hA] at hx
      have hD : 0 ≤ D := by nlinarith
      rcases hD.eq_or_lt with rfl | hD'
      · simp at hw; omega
      · omega
    · subst hA
      simp at hx
      omega
    · omega
  · rw [Int.sign_eq_one_of_pos hE1]
    rcases lt_trichotomy A 0 with hA | hA | hA
    · rw [Int.sign_eq_neg_one_of_neg hA] at hx
      have hD : 0 ≤ D := by nlinarith
      rcases hD.eq_or_lt with rfl | hD'
      · simp at hw; omega
      · rw [Int.sign_eq_one_of_pos hD'] at hw; omega
    · subst hA
      simp at hx
      omega
    · rw [Int.sign_eq_one_of_pos hA] at hx
      have hD : D ≤ 0 := by nlinarith
      rcases hD.eq_or_lt with rfl | hD'
      · simp at hw; omega
      · rw [Int.sign_eq_neg_one_of_neg hD'] at hw; omega

/-- A height with the value at the brick `q` copied to the brick `p`. -/
noncomputable def copyValue (g : ℤ × ℤ →₀ ℤ) (p q : ℤ × ℤ) : ℤ × ℤ →₀ ℤ :=
  g + single p (g q - g p)

/-- The values of a height with a copied value. -/
theorem copyValue_apply (g : ℤ × ℤ →₀ ℤ) (p q r : ℤ × ℤ) :
    copyValue g p q r = if r = p then g q else g r := by
  by_cases h : r = p
  · subst h
    simp [copyValue]
  · simp [copyValue, Finsupp.single_eq_of_ne h, h]

/-- Copying another value to the same brick forgets the first copy. -/
theorem copyValue_copyValue (g : ℤ × ℤ →₀ ℤ) {p q r : ℤ × ℤ} (hr : r ≠ p) :
    copyValue (copyValue g p q) p r = copyValue g p r := by
  ext x
  simp only [copyValue_apply, if_neg hr]
  split_ifs <;> rfl

/-- Copying a value that is already there changes nothing. -/
theorem copyValue_eq_self {g : ℤ × ℤ →₀ ℤ} {p q : ℤ × ℤ} (h : g p = g q) :
    copyValue g p q = g := by
  simp [copyValue, h]

/-- The hypotheses of a slide at the brick `(i, j + 1)`: the brick above has the same height, and
on each side the two neighbours are level, or no jump to them is negative and they change against
the change of the column. -/
structure CanSlide (H : ℤ × ℤ →₀ ℤ) (i j : ℤ) : Prop where
  top : H (i, j + 2) = H (i, j + 1)
  left : H (i - 1, j + 2) = H (i - 1, j + 1) ∨
    ((0 ≤ H (i - 1, j + 1) - H (i, j) ∧ 0 ≤ H (i - 1, j + 2) - H (i, j)) ∧
      (0 ≤ H (i - 1, j + 1) - H (i, j + 1) ∧ 0 ≤ H (i - 1, j + 2) - H (i, j + 1))) ∧
      (H (i, j + 1) - H (i, j)) * (H (i - 1, j + 2) - H (i - 1, j + 1)) ≤ 0
  right : H (i + 1, j + 1) = H (i + 1, j) ∨
    ((0 ≤ H (i, j) - H (i + 1, j) ∧ 0 ≤ H (i, j) - H (i + 1, j + 1)) ∧
      (0 ≤ H (i, j + 1) - H (i + 1, j) ∧ 0 ≤ H (i, j + 1) - H (i + 1, j + 1))) ∧
      (H (i, j + 1) - H (i, j)) * (H (i + 1, j + 1) - H (i + 1, j)) ≤ 0

/-- The height after a slide: the middle brick has the value of the lower one. -/
noncomputable abbrev slid (H : ℤ × ℤ →₀ ℤ) (i j : ℤ) : ℤ × ℤ →₀ ℤ :=
  copyValue H (i, j + 1) (i, j)

/-- Where the height is level, so is every pigment. -/
theorem IsHeightFamily.jump_eq_zero {h : Fin N → ℤ × ℤ →₀ ℤ} (hh : IsHeightFamily H h) (a : Fin N)
    {s : Segment} (hs : jump H s = 0) : jump (h a) s = 0 := by
  simpa [hs] using hh.2 a s

/-- Copying commutes with the sum of a family. -/
theorem IsHeightFamily.sum_copy {h : Fin N → ℤ × ℤ →₀ ℤ} (hh : IsHeightFamily H h) (p q : ℤ × ℤ) :
    ∑ a, (h a q - h a p) = H q - H p := by
  simp [Finset.sum_sub_distrib, ← Finsupp.finsetSum_apply, hh.1]

/-- A slide takes families to families. -/
theorem IsHeightFamily.slide {h : Fin N → ℤ × ℤ →₀ ℤ} {i j : ℤ} (hc : CanSlide H i j)
    (hh : IsHeightFamily H h) :
    IsHeightFamily (slid H i j) fun a => slid (h a) i j := by
  refine hh.add_single (hh.sum_copy _ _) fun a s hs => ?_
  show jump (copyValue (h a) _ _) s = 0 ∨
    jump (copyValue (h a) _ _) s = (jump (copyValue H _ _) s).sign
  have h1 := hh.2 a ((i, j + 1), 0)
  have h2 := hh.2 a ((i, j + 1), 1)
  have h3 := hh.2 a ((i, j + 1), 2)
  have h4 := hh.jump_eq_zero a (s := ((i, j + 2), 0)) (by
    simp [jump, leftBrick, rightBrick, hc.top, show j + 2 - 1 = j + 1 by ring])
  have h5 := hh.2 a ((i, j), 2)
  have h6 := hh.2 a ((i + 1, j), 1)
  have h7 := hh.2 a ((i - 1, j + 2), 0)
  have h8 := hh.2 a ((i + 1, j + 1), 0)
  have h9 := hh.2 a ((i + 1, j + 1), 1)
  simp only [jump, leftBrick, rightBrick, show j + 1 - 1 = j by ring,
    show j + 1 + 1 = j + 2 by ring, show j + 2 - 1 = j + 1 by ring,
    add_sub_cancel_right] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  rcases segment_at_brick hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [jump, leftBrick, rightBrick, copyValue_apply, Prod.mk.injEq,
      show j + 1 - 1 = j by ring, show j + 1 + 1 = j + 2 by ring,
      show j + 2 - 1 = j + 1 by ring, add_sub_cancel_right, show i - 1 ≠ i by omega,
      show i + 1 ≠ i by omega, show j ≠ j + 1 by omega, show j + 2 ≠ j + 1 by omega, false_and,
      and_false, and_self, if_true, if_false, sub_self]
  · exact Or.inl trivial
  · exact h5
  · rw [show h a (i - 1, j + 2) - h a (i, j) = h a (i - 1, j + 2) - h a (i - 1, j + 1) +
        (h a (i - 1, j + 1) - h a (i, j)) by ring, show H (i - 1, j + 2) - H (i, j) =
        H (i - 1, j + 2) - H (i - 1, j + 1) + (H (i - 1, j + 1) - H (i, j)) by ring]
    refine sign_rule_of_square h7 h5 h3 h1 (by ring) (by ring) ?_
    rcases hc.left with h | ⟨⟨hL, hR⟩, hm⟩
    · exact Or.inl (sub_eq_zero.2 h)
    · exact Or.inr ⟨hL.1, hR.2, by linarith [hL.2], by rwa [mul_comm]⟩
  · rw [hc.top, show h a (i, j + 2) = h a (i, j + 1) by linarith]
    exact h1
  · have hneg : h a (i + 1, j) - h a (i + 1, j + 1) = 0 ∨ h a (i + 1, j) - h a (i + 1, j + 1) =
        (H (i + 1, j) - H (i + 1, j + 1)).sign := sign_rule_swap h8
    have hneg' : h a (i, j) - h a (i, j + 1) = 0 ∨ h a (i, j) - h a (i, j + 1) =
        (H (i, j) - H (i, j + 1)).sign := sign_rule_swap h1
    rw [show h a (i, j) - h a (i + 1, j + 1) = h a (i + 1, j) - h a (i + 1, j + 1) +
        (h a (i, j) - h a (i + 1, j)) by ring, show H (i, j) - H (i + 1, j + 1) =
        H (i + 1, j) - H (i + 1, j + 1) + (H (i, j) - H (i + 1, j)) by ring]
    refine sign_rule_of_square hneg h6 h9 hneg' (by ring) (by ring) ?_
    rcases hc.right with h | ⟨⟨hL, hR⟩, hm⟩
    · exact Or.inl (sub_eq_zero.2 h.symm)
    · exact Or.inr ⟨hL.1, hR.2, by linarith [hL.2], by linarith⟩
  · exact h6

/-- A slide back takes families to families. -/
theorem IsHeightFamily.slideBack {h : Fin N → ℤ × ℤ →₀ ℤ} {i j : ℤ} (hc : CanSlide H i j)
    (hh : IsHeightFamily (slid H i j) h) :
    IsHeightFamily H fun a => copyValue (h a) (i, j + 1) (i, j + 2) := by
  have hH : copyValue (slid H i j) (i, j + 1) (i, j + 2) = H := by
    rw [copyValue_copyValue _ (by simp)]
    exact copyValue_eq_self hc.top.symm
  have key := hh.add_single (p := (i, j + 1)) (hh.sum_copy (i, j + 1) (i, j + 2)) fun a s hs => ?_
  · rwa [show slid H i j + single (i, j + 1) (slid H i j (i, j + 2) - slid H i j (i, j + 1)) = H
      from hH] at key
  show jump (copyValue (h a) _ _) s = 0 ∨
    jump (copyValue (h a) _ _) s = (jump (copyValue (slid H i j) _ _) s).sign
  rw [hH]
  have h1 := hh.jump_eq_zero a (s := ((i, j + 1), 0)) (by
    simp [jump, leftBrick, rightBrick, copyValue_apply])
  have h2 := hh.2 a ((i, j + 1), 1)
  have h3 := hh.2 a ((i, j + 2), 0)
  have h4 := hh.2 a ((i, j + 2), 1)
  have h5 := hh.2 a ((i + 1, j + 1), 2)
  have h6 := hh.2 a ((i + 1, j), 2)
  have h7 := hh.2 a ((i - 1, j + 2), 0)
  have h8 := hh.2 a ((i + 1, j + 1), 0)
  simp only [jump, leftBrick, rightBrick, copyValue_apply, Prod.mk.injEq,
    show j + 1 - 1 = j by ring, show j + 1 + 1 = j + 2 by ring,
    show j + 2 - 1 = j + 1 by ring, add_sub_cancel_right, show i - 1 ≠ i by omega,
    show i + 1 ≠ i by omega, show j ≠ j + 1 by omega, show j + 2 ≠ j + 1 by omega, false_and,
    and_false, and_self, if_true, if_false] at h1 h2 h3 h4 h5 h6 h7 h8
  rcases segment_at_brick hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [jump, leftBrick, rightBrick, copyValue_apply, Prod.mk.injEq,
      show j + 1 - 1 = j by ring, show j + 1 + 1 = j + 2 by ring,
      show j + 2 - 1 = j + 1 by ring, add_sub_cancel_right, show i - 1 ≠ i by omega,
      show i + 1 ≠ i by omega, show j ≠ j + 1 by omega, show j + 2 ≠ j + 1 by omega, false_and,
      and_false, and_self, if_true, if_false, sub_self]
  · rw [hc.top] at h3
    rw [show h a (i, j) = h a (i, j + 1) by linarith]
    exact h3
  · have hneg : h a (i - 1, j + 1) - h a (i - 1, j + 2) = 0 ∨
        h a (i - 1, j + 1) - h a (i - 1, j + 2) =
          (H (i - 1, j + 1) - H (i - 1, j + 2)).sign := sign_rule_swap h7
    have hneg' : h a (i, j + 1) - h a (i, j + 2) = 0 ∨ h a (i, j + 1) - h a (i, j + 2) =
        (H (i, j) - H (i, j + 1)).sign := by
      rw [hc.top] at h3
      exact sign_rule_swap h3
    rw [hc.top] at h4
    convert sign_rule_of_square hneg h4 h2 hneg' (by ring) (by ring) ?_ using 1
    · ring_nf
    · ring_nf
    rcases hc.left with h | ⟨⟨hL, hR⟩, hm⟩
    · exact Or.inl (sub_eq_zero.2 h.symm)
    · exact Or.inr ⟨hR.2, hL.1, by linarith [hR.1], by linarith⟩
  · rw [hc.top] at h4
    exact h4
  · exact Or.inl trivial
  · rw [hc.top] at h5
    exact h5
  · rw [hc.top] at h3 h5
    convert sign_rule_of_square h8 h5 h6 h3 (by ring) (by ring) ?_ using 1
    · ring_nf
    · ring_nf
    rcases hc.right with h | ⟨⟨hL, hR⟩, hm⟩
    · exact Or.inl (sub_eq_zero.2 h)
    · exact Or.inr ⟨hR.2, hL.1, by linarith [hR.1], by rwa [mul_comm]⟩

/-- A slide is a bijection of height families. -/
noncomputable def slideEquiv {i j : ℤ} (hc : CanSlide H i j) :
    HeightFamily H N ≃ HeightFamily (slid H i j) N where
  toFun h := ⟨fun a => slid (h.1 a) i j, h.2.slide hc⟩
  invFun h := ⟨fun a => copyValue (h.1 a) (i, j + 1) (i, j + 2), h.2.slideBack hc⟩
  left_inv h := by
    refine Subtype.ext (funext fun a => ?_)
    show copyValue (slid (h.1 a) i j) (i, j + 1) (i, j + 2) = h.1 a
    rw [copyValue_copyValue _ (by simp)]
    have := h.2.jump_eq_zero a (s := ((i, j + 2), 0)) (by
      simp [jump, leftBrick, rightBrick, hc.top, show j + 2 - 1 = j + 1 by ring])
    simp only [jump, leftBrick, rightBrick, show j + 2 - 1 = j + 1 by ring] at this
    exact copyValue_eq_self (sub_eq_zero.1 this).symm
  right_inv h := by
    refine Subtype.ext (funext fun a => ?_)
    show slid (copyValue (h.1 a) (i, j + 1) (i, j + 2)) i j = h.1 a
    rw [slid, copyValue_copyValue _ (by simp)]
    have := h.2.jump_eq_zero a (s := ((i, j + 1), 0)) (by
      simp [jump, leftBrick, rightBrick, copyValue_apply])
    simp only [jump, leftBrick, rightBrick, show j + 1 - 1 = j by ring] at this
    exact copyValue_eq_self (sub_eq_zero.1 this)

/-- The family that corresponds to a family under a slide. -/
@[simp]
theorem slideEquiv_apply {i j : ℤ} (hc : CanSlide H i j) (h : HeightFamily H N) (a : Fin N) :
    (slideEquiv hc h).1 a = slid (h.1 a) i j := rfl

/-- A pigment moves at the middle brick by the change of the column at the slide, or not at all. -/
theorem slid_sub_self_mem (h : HeightFamily H N) (i j : ℤ) (a : Fin N) :
    h.1 a (i, j) - h.1 a (i, j + 1) = 0 ∨
      h.1 a (i, j) - h.1 a (i, j + 1) = (H (i, j) - H (i, j + 1)).sign := by
  have h1 := h.2.2 a ((i, j + 1), 0)
  simp only [jump, leftBrick, rightBrick, show j + 1 - 1 = j by ring] at h1
  exact sign_rule_swap h1

/-- The values of two pigments around a slide that keep their rotation number on one side: `l` and
`l'` are those of the neighbours, `x` and `y` those before and after the change of the column. -/
def SlideSide (x y l l' x' y' k k' : ℤ) : Prop :=
  l' - k' = l - k ∨
    ((0 ≤ l - x ∧ l - x ≤ 1) ∧ (0 ≤ l - y ∧ l - y ≤ 1) ∧ (0 ≤ l' - x ∧ l' - x ≤ 1) ∧
      (0 ≤ l' - y ∧ l' - y ≤ 1) ∧ (0 ≤ k - x' ∧ k - x' ≤ 1) ∧ (0 ≤ k - y' ∧ k - y' ≤ 1) ∧
      (0 ≤ k' - x' ∧ k' - x' ≤ 1) ∧ (0 ≤ k' - y' ∧ k' - y' ≤ 1)) ∧
    ((x ≤ y ∧ l' ≤ l) ∧ (x' ≤ y' ∧ k' ≤ k) ∨ (y ≤ x ∧ l ≤ l') ∧ (y' ≤ x' ∧ k ≤ k'))

/-- The two corners on the left of a slide count the same before and after it. -/
theorem slideLeft_eq {x y l l' x' y' k k' G : ℤ} (h : SlideSide x y l l' x' y' k k') :
    ((if x - x' < y - y' ∧ l - k < y - y' then 1 else 0) -
          if l - k < y - y' ∧ l - k < l' - k' then (1 : ℤ) else 0) +
        -(if l' - k' < y - y' ∧ l' - k' < G then 1 else 0) =
      -(if l - k < x - x' ∧ l - k < l' - k' then 1 else 0) +
        ((if x - x' < y - y' ∧ l' - k' < y - y' then 1 else 0) -
          if l' - k' < y - y' ∧ l' - k' < G then (1 : ℤ) else 0) := by
  rcases h with h | ⟨h1, h2⟩ <;> split_ifs <;> omega

/-- The two corners on the right of a slide count the same before and after it. -/
theorem slideRight_eq {x y r r' x' y' k k' G : ℤ}
    (h : SlideSide (-x) (-y) (-r) (-r') (-x') (-y') (-k) (-k')) :
    (if r - k < r' - k' ∧ y - y' < r' - k' then 1 else 0) +
        ((if G < r - k ∧ x - x' < r - k then 1 else 0) -
          if x - x' < r - k ∧ x - x' < y - y' then (1 : ℤ) else 0) =
      ((if r - k < r' - k' ∧ x - x' < r' - k' then 1 else 0) -
          if x - x' < r' - k' ∧ x - x' < y - y' then (1 : ℤ) else 0) +
        if G < r - k ∧ x - x' < r - k then 1 else 0 := by
  rcases h with h | ⟨h1, h2⟩ <;> split_ifs <;> omega

/-- Two sided steps of the height give sides of a slide. -/
theorem slideSide_of_signs {x y l l' x' y' k k' X Y L L' : ℤ}
    (hy : y - x = 0 ∨ y - x = (Y - X).sign) (hy' : y' - x' = 0 ∨ y' - x' = (Y - X).sign)
    (hl : l' - l = 0 ∨ l' - l = (L' - L).sign) (hk : k' - k = 0 ∨ k' - k = (L' - L).sign)
    (h1 : l - x = 0 ∨ l - x = (L - X).sign) (h1' : k - x' = 0 ∨ k - x' = (L - X).sign)
    (h2 : l - y = 0 ∨ l - y = (L - Y).sign) (h2' : k - y' = 0 ∨ k - y' = (L - Y).sign)
    (h3 : l' - x = 0 ∨ l' - x = (L' - X).sign) (h3' : k' - x' = 0 ∨ k' - x' = (L' - X).sign)
    (h4 : l' - y = 0 ∨ l' - y = (L' - Y).sign) (h4' : k' - y' = 0 ∨ k' - y' = (L' - Y).sign)
    (hc : L' = L ∨ ((0 ≤ L - X ∧ 0 ≤ L' - X) ∧ (0 ≤ L - Y ∧ 0 ≤ L' - Y)) ∧
      (Y - X) * (L' - L) ≤ 0) : SlideSide x y l l' x' y' k k' := by
  rcases eq_or_ne L' L with rfl | hne
  · rw [sub_self, Int.sign_zero, or_self] at hl hk
    exact Or.inl (by linarith)
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, hm⟩ := hc.resolve_left hne
  refine Or.inr ⟨⟨rule_bounds h1 a1, rule_bounds h2 a3, rule_bounds h3 a2, rule_bounds h4 a4,
    rule_bounds h1' a1, rule_bounds h2' a3, rule_bounds h3' a2, rule_bounds h4' a4⟩, ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · have hXY : 0 ≤ Y - X := by nlinarith
    rw [Int.sign_eq_neg_one_of_neg (by omega)] at hl hk
    have := rule_bounds hy hXY
    have := rule_bounds hy' hXY
    clear hy hy' h1 h1' h2 h2' h3 h3' h4 h4'
    omega
  · have hXY : 0 ≤ X - Y := by nlinarith
    rw [Int.sign_eq_one_of_pos (by omega)] at hl hk
    have := rule_bounds (sign_rule_swap hy) hXY
    have := rule_bounds (sign_rule_swap hy') hXY
    clear hy hy' h1 h1' h2 h2' h3 h3' h4 h4'
    omega

/-- The rule of signs for the negatives. -/
theorem sign_rule_neg {u v U V : ℤ} (h : u - v = 0 ∨ u - v = (U - V).sign) :
    -v - -u = 0 ∨ -v - -u = (-V - -U).sign := by
  rw [neg_sub_neg, neg_sub_neg]
  exact h

/-- Copying commutes with differences. -/
theorem copyValue_sub (g g' : ℤ × ℤ →₀ ℤ) (p q : ℤ × ℤ) :
    copyValue g p q - copyValue g' p q = copyValue (g - g') p q := by
  ext r
  simp only [copyValue_apply, Finsupp.sub_apply]
  split_ifs <;> rfl

/-- A change at one brick is counted at four bricks only. -/
theorem turning_sub_at_brick {g g' : ℤ × ℤ →₀ ℤ} {i j : ℤ}
    (h : ∀ r, r ≠ (i, j) → g r = g' r) :
    turning g - turning g' =
      (cornerTurn g (i, j) - cornerTurn g' (i, j)) +
        ((cornerTurn g (i, j + 1) - cornerTurn g' (i, j + 1)) +
          ((cornerTurn g (i + 1, j) - cornerTurn g' (i + 1, j)) +
            (cornerTurn g (i + 1, j - 1) - cornerTurn g' (i + 1, j - 1)))) := by
  rw [turning_sub_eq_sum (S := {(i, j), (i, j + 1), (i + 1, j), (i + 1, j - 1)})]
  · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp [Prod.ext_iff]),
      Finset.sum_pair (by simp; omega)]
  · rintro ⟨x, y⟩ hr
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and] at hr
    apply cornerTurn_congr <;> refine h _ ?_ <;> simp only [ne_eq, Prod.mk.injEq, not_and] <;>
      omega

/-- At a slide any two pigments stand as `SlideSide` asks, on the left and, negated, on the
right. -/
theorem HeightFamily.slideSides {i j : ℤ} (hc : CanSlide H i j) (h : HeightFamily H N)
    (a b : Fin N) :
    SlideSide (h.1 a (i, j)) (h.1 a (i, j + 1)) (h.1 a (i - 1, j + 1)) (h.1 a (i - 1, j + 2))
        (h.1 b (i, j)) (h.1 b (i, j + 1)) (h.1 b (i - 1, j + 1)) (h.1 b (i - 1, j + 2)) ∧
      SlideSide (-h.1 a (i, j)) (-h.1 a (i, j + 1)) (-h.1 a (i + 1, j)) (-h.1 a (i + 1, j + 1))
        (-h.1 b (i, j)) (-h.1 b (i, j + 1)) (-h.1 b (i + 1, j)) (-h.1 b (i + 1, j + 1)) := by
  have h' : IsHeightFamily (slid H i j) fun a => slid (h.1 a) i j := h.2.slide hc
  have facts : ∀ a, _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := fun a =>
    ⟨h.2.2 a ((i, j + 1), 0), h.2.2 a ((i - 1, j + 2), 0), h.2.2 a ((i, j), 2),
      h.2.2 a ((i, j + 1), 1), h'.2 a ((i, j + 1), 2), h.2.2 a ((i, j + 1), 2),
      h.2.2 a ((i + 1, j + 1), 0), h.2.2 a ((i + 1, j), 1), h.2.2 a ((i + 1, j), 2),
      h.2.2 a ((i + 1, j + 1), 1)⟩
  have hRA : ∀ a, _ := fun a => h'.2 a ((i + 1, j + 1), 1)
  simp only [jump, leftBrick, rightBrick, copyValue_apply, Prod.mk.injEq,
    show j + 1 - 1 = j by ring, show j + 1 + 1 = j + 2 by ring,
    show j + 2 - 1 = j + 1 by ring, add_sub_cancel_right, show i - 1 ≠ i by omega,
    show i + 1 ≠ i by omega, false_and, if_true, if_false] at facts hRA
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := facts a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := facts b
  have hl : SlideSide (h.1 a (i, j)) (h.1 a (i, j + 1)) (h.1 a (i - 1, j + 1))
      (h.1 a (i - 1, j + 2)) (h.1 b (i, j)) (h.1 b (i, j + 1)) (h.1 b (i - 1, j + 1))
      (h.1 b (i - 1, j + 2)) :=
    slideSide_of_signs a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 hc.left
  have hr : SlideSide (-h.1 a (i, j)) (-h.1 a (i, j + 1)) (-h.1 a (i + 1, j))
      (-h.1 a (i + 1, j + 1)) (-h.1 b (i, j)) (-h.1 b (i, j + 1)) (-h.1 b (i + 1, j))
      (-h.1 b (i + 1, j + 1)) := by
    refine slideSide_of_signs (X := -H (i, j)) (Y := -H (i, j + 1)) (L := -H (i + 1, j))
      (L' := -H (i + 1, j + 1)) (sign_rule_neg (sign_rule_swap a1))
      (sign_rule_neg (sign_rule_swap b1)) (sign_rule_neg (sign_rule_swap a7))
      (sign_rule_neg (sign_rule_swap b7)) (sign_rule_neg a8) (sign_rule_neg b8)
      (sign_rule_neg a9) (sign_rule_neg b9) (sign_rule_neg (hRA a)) (sign_rule_neg (hRA b))
      (sign_rule_neg a10) (sign_rule_neg b10) ?_
    rcases hc.right with e | ⟨⟨⟨c1, c2⟩, c3, c4⟩, hm⟩
    · exact Or.inl (by rw [e])
    · exact Or.inr ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith⟩
  exact ⟨hl, hr⟩

/-- A slide keeps the rotation number of any two pigments. -/
theorem HeightFamily.turning_slid {i j : ℤ} (hc : CanSlide H i j) (h : HeightFamily H N)
    (a b : Fin N) :
    turning (slid (h.1 a) i j - slid (h.1 b) i j) = turning (h.1 a - h.1 b) := by
  rw [slid, slid, copyValue_sub, ← sub_eq_zero,
    turning_sub_at_brick (i := i) (j := j + 1) fun r hr => by rw [copyValue_apply, if_neg hr]]
  have htop : ∀ a, h.1 a (i, j + 2) = h.1 a (i, j + 1) := fun a => by
    have := h.2.jump_eq_zero a (s := ((i, j + 2), 0)) (by
      simp [jump, leftBrick, rightBrick, hc.top, show j + 2 - 1 = j + 1 by ring])
    simp only [jump, leftBrick, rightBrick, show j + 2 - 1 = j + 1 by ring] at this
    linarith
  obtain ⟨hl, hr⟩ := h.slideSides hc a b
  have key₁ := slideLeft_eq (G := h.1 a (i - 1, j + 3) - h.1 b (i - 1, j + 3)) hl
  have key₂ := slideRight_eq (G := h.1 a (i + 1, j - 1) - h.1 b (i + 1, j - 1)) hr
  simp only [cornerTurn, Finsupp.sub_apply, copyValue_apply, Prod.mk.injEq,
    show j + 1 - 1 = j by ring, show j + 1 + 1 = j + 2 by ring,
    show j + 2 - 1 = j + 1 by ring, show j + 2 + 1 = j + 3 by ring,
    add_sub_cancel_right,
    show i - 1 ≠ i by omega, show i + 1 ≠ i by omega, show j ≠ j + 1 by omega,
    show j + 2 ≠ j + 1 by omega, false_and, and_false, and_self, if_true, if_false, htop,
    lt_self_iff_false] at key₁ key₂ ⊢
  linarith

/-- A slide keeps the degree of every family. -/
theorem familyDegree_slideEquiv {i j : ℤ} (hc : CanSlide H i j) (h : HeightFamily H N) :
    familyDegree (slideEquiv hc h).1 = familyDegree h.1 :=
  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    simp only [slideEquiv_apply, h.turning_slid hc]

open Classical in
/-- A slide keeps the evaluation. -/
theorem moyEvaluation_slid {i j : ℤ} (hc : CanSlide H i j) :
    (web (slid H i j)).moyEvaluation N = (web H).moyEvaluation N := by
  rw [moyEvaluation_web, moyEvaluation_web]
  refine (Fintype.sum_equiv (slideEquiv hc) _ _ fun h => ?_).symm
  rw [familyDegree_slideEquiv]

end Brick

end GlFoam
