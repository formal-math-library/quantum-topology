/-
Sign assignments that restrict along the insertion of a point, and the signs of the rectangles
through the point.
-/
import Canon.Lemmas.Grid.SignRestriction

/-!
# The signs of the rectangles through an inserted point

Let `T'` be the sign assignment of the grid of size `n + 1` given by the signs of
`Grid.exists_spinSign`, and `T` its restriction to the grid of size `n` along the insertion of a
point `(v, h)` (`Grid.exists_signAssignment_isSignRestriction`).  An empty rectangle `r` of the
small grid whose insertion contains the point is not a rectangle of the large grid that can be
counted, but it is the juxtaposition of three empty rectangles of the large grid: one that leaves
the point, one with the point inside a horizontal side, and one that returns to the point.
There are two such juxtapositions: the first rectangle has the point as its upper right corner
and the third as its upper left corner, or the first has it as its lower left corner and the
third as its lower right corner.  These are the two conditions
`Grid.IsSignRestrictionThrough` and `Grid.IsSignRestrictionThrough'` on the signs of the two
grids: the sign of `r` is minus the product of the three signs.  The restriction of the sign
assignment of `Grid.exists_spinSign` satisfies both
(`Grid.exists_signAssignment_isSignRestriction_three`).

This follows from the four rules of the signs for words of two transpositions
(`Grid.spinSign_three`, `Grid.spinSign_three'`).
-/

namespace Grid

variable {n : ℕ}

/-- The signs `S` of the empty rectangles of the grid of size `n` through the point `(v, h)`
inserted into the grid of size `n + 1` are given by the signs `S'` of the large grid: such a
rectangle has the opposite of the product of the signs of the three empty rectangles of the large
grid that start at the state with the point inserted, the first with the point as its upper right
corner, the second with the point inside its lower side and the third with the point as its upper
left corner. -/
def IsSignRestrictionThrough (v h : Fin (n + 1)) (S : EmptyRectB n → ℤˣ)
    (S' : EmptyRectB (n + 1) → ℤˣ) : Prop :=
  ∀ (r : EmptyRectB n) (r₁ r₂ r₃ : EmptyRectB (n + 1)),
    r₁.src = insertPoint v h r.src → r₂.src = r₁.tgt → r₃.src = r₂.tgt →
    r₁.rect.left = v.succAbove r.rect.left → r₁.rect.right = v →
    r₂.rect.left = v.succAbove r.rect.left → r₂.rect.right = v.succAbove r.rect.right →
    r₃.rect.left = v → r₃.rect.right = v.succAbove r.rect.right →
    S r = -(S' r₁ * S' r₂ * S' r₃)

/-- The same as `Grid.IsSignRestrictionThrough`, for the three empty rectangles of the large grid
of which the first has the point as its lower left corner, the second has the point inside its
upper side and the third has the point as its lower right corner. -/
def IsSignRestrictionThrough' (v h : Fin (n + 1)) (S : EmptyRectB n → ℤˣ)
    (S' : EmptyRectB (n + 1) → ℤˣ) : Prop :=
  ∀ (r : EmptyRectB n) (r₁ r₂ r₃ : EmptyRectB (n + 1)),
    r₁.src = insertPoint v h r.src → r₂.src = r₁.tgt → r₃.src = r₂.tgt →
    r₁.rect.left = v → r₁.rect.right = v.succAbove r.rect.right →
    r₂.rect.left = v.succAbove r.rect.left → r₂.rect.right = v.succAbove r.rect.right →
    r₃.rect.left = v.succAbove r.rect.left → r₃.rect.right = v →
    S r = -(S' r₁ * S' r₂ * S' r₃)

section ThreeSteps

variable (s : Equiv.Perm (Fin n) → Fin n → Fin n → ℤˣ)
  (h1 : ∀ (x : Equiv.Perm (Fin n)) (a b : Fin n), a ≠ b →
    s x a b * s (x * Equiv.swap a b) a b = -1)
  (h2 : ∀ (x : Equiv.Perm (Fin n)) (a b : Fin n), a ≠ b →
    s x a b * s (x * Equiv.swap a b) b a = 1)
  (h4 : ∀ (x : Equiv.Perm (Fin n)) (a b c d a' b' c' d' : Fin n), a ≠ b → c ≠ d → a' ≠ b' →
    c' ≠ d' → Equiv.swap a b * Equiv.swap c d = Equiv.swap a' b' * Equiv.swap c' d' →
    b = c ∨ a = d → a' = c' ∨ b' = d' →
    s x a b * s (x * Equiv.swap a b) c d = -(s x a' b' * s (x * Equiv.swap a' b') c' d'))

include h2 h4 in
/-- **The sign of a three-step word, first form.**  For signs obeying the rules of
`Grid.exists_spinSign` and three different columns `c`, `r`, `β`: the product of the signs along
the word `(c, β)`, `(c, r)`, `(β, r)` is minus the sign of `(c, r)`. -/
theorem spinSign_three (x : Equiv.Perm (Fin n)) {c r β : Fin n} (hcβ : c ≠ β) (hrβ : r ≠ β)
    (hcr : c ≠ r) :
    s x c β * s (x * Equiv.swap c β) c r * s (x * Equiv.swap c β * Equiv.swap c r) β r =
      -s x c r := by
  have hP : Equiv.swap c r * Equiv.swap r β = Equiv.swap c β * Equiv.swap c r := by
    rw [Equiv.mul_swap_eq_swap_mul, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hcβ) (Ne.symm hrβ)]
  have hA := h4 x c r r β c β c r hcr hrβ hcβ hcr hP (Or.inl rfl) (Or.inl rfl)
  have hB := h2 (x * Equiv.swap c r) r β hrβ
  have hx : x * Equiv.swap c β * Equiv.swap c r = x * Equiv.swap c r * Equiv.swap r β := by
    rw [mul_assoc, ← hP, ← mul_assoc]
  rw [hx, ← neg_eq_iff_eq_neg.2 hA, neg_mul, mul_assoc, hB, mul_one]

include h1 h4 in
/-- **The sign of a three-step word, second form.**  For signs obeying the rules of
`Grid.exists_spinSign` and three different columns `c`, `r`, `β`: the product of the signs along
the word `(β, c)`, `(r, c)`, `(r, β)` is minus the sign of `(r, c)`. -/
theorem spinSign_three' (x : Equiv.Perm (Fin n)) {c r β : Fin n} (hcβ : c ≠ β) (hrβ : r ≠ β)
    (hcr : c ≠ r) :
    s x β c * s (x * Equiv.swap β c) r c * s (x * Equiv.swap β c * Equiv.swap r c) r β =
      -s x r c := by
  have hP : Equiv.swap r β * Equiv.swap β c = Equiv.swap β c * Equiv.swap r c := by
    rw [Equiv.swap_mul_eq_mul_swap, Equiv.Perm.inv_def, Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne hrβ (Ne.symm hcr), Equiv.swap_apply_left]
  have hQ : Equiv.swap β c * Equiv.swap r β = Equiv.swap r β * Equiv.swap r c := by
    rw [Equiv.swap_mul_eq_mul_swap, Equiv.Perm.inv_def, Equiv.symm_swap,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hcr hcβ]
  have hA := h4 x r β β c β c r c hrβ (Ne.symm hcβ) (Ne.symm hcβ) (Ne.symm hcr) hP (Or.inl rfl)
    (Or.inr rfl)
  have hB := h4 (x * Equiv.swap r β) β c r β r β r c (Ne.symm hcβ) hrβ hrβ (Ne.symm hcr) hQ
    (Or.inr rfl) (Or.inl rfl)
  have hC := h1 x r β hrβ
  have hx : x * Equiv.swap β c * Equiv.swap r c = x * Equiv.swap r β * Equiv.swap β c := by
    rw [mul_assoc, ← hP, ← mul_assoc]
  have hy : x * Equiv.swap r β * Equiv.swap r β = x := by
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  rw [hy] at hB
  rw [hx, ← neg_eq_iff_eq_neg.2 hA, neg_mul, mul_assoc, hB, mul_neg, neg_neg, ← mul_assoc, hC,
    neg_one_mul]

end ThreeSteps

/-- **Sign assignments that restrict along the insertion of a point, with the rectangles through
the point.**  For every point `(v, h)` of the grid of size `n + 1` there are a sign assignment
`T` of the grid of size `n` and a sign assignment `T'` of the grid of size `n + 1` such that `T`
is the restriction of `T'` along the insertion of the point and, moreover, the sign of every
empty rectangle of the small grid is minus the product of the signs of three empty rectangles of
the large grid that follow each other from its initial state with the point inserted, for both
kinds of such triples (`Grid.IsSignRestrictionThrough`, `Grid.IsSignRestrictionThrough'`). -/
theorem exists_signAssignment_isSignRestriction_three (n : ℕ) (v h : Fin (n + 1)) :
    ∃ (T : SignAssignment n) (T' : SignAssignment (n + 1)),
      IsSignRestriction v h T.sign T'.sign ∧ IsSignRestrictionThrough v h T.sign T'.sign ∧
        IsSignRestrictionThrough' v h T.sign T'.sign := by
  obtain ⟨s', h1, h2, h3, h4⟩ := exists_spinSign (n + 1)
  obtain ⟨T', hT'⟩ := exists_signAssignment_of_spinSign s' h1 h2 h3 h4
  have hinj : ∀ {a b : Fin n}, a ≠ b → v.succAbove a ≠ v.succAbove b := fun hab =>
    Fin.succAbove_right_injective.ne hab
  obtain ⟨T, hT⟩ := exists_signAssignment_of_spinSign
    (fun x a b => s' (insertPoint v h x) (v.succAbove a) (v.succAbove b))
    (fun x a b hab => by
      rw [insertPoint_mul_swap]
      exact h1 _ _ _ (hinj hab))
    (fun x a b hab => by
      rw [insertPoint_mul_swap]
      exact h2 _ _ _ (hinj hab))
    (fun x a b c d hab hcd hac had hbc hbd => by
      rw [insertPoint_mul_swap, insertPoint_mul_swap]
      exact h3 _ _ _ _ _ (hinj hab) (hinj hcd) (hinj hac) (hinj had) (hinj hbc) (hinj hbd))
    (fun x a b c d a' b' c' d' hab hcd hab' hcd' hs hht hss => by
      rw [insertPoint_mul_swap, insertPoint_mul_swap]
      refine h4 _ _ _ _ _ _ _ _ _ (hinj hab) (hinj hcd) (hinj hab') (hinj hcd') ?_
        (hht.imp (congrArg _) (congrArg _)) (hss.imp (congrArg _) (congrArg _))
      rw [← insertPoint_swap_mul_swap, ← insertPoint_swap_mul_swap, hs])
  refine ⟨T, T', fun r r' hsrc hl hr => ?_, fun r r₁ r₂ r₃ e₁ e₂ e₃ l₁ k₁ l₂ k₂ l₃ k₃ => ?_,
    fun r r₁ r₂ r₃ e₁ e₂ e₃ l₁ k₁ l₂ k₂ l₃ k₃ => ?_⟩
  · rw [hT, hT', hsrc, hl, hr]
  · rw [hT, hT', hT', hT', e₃, r₂.tgt_eq, e₂, r₁.tgt_eq, e₁, l₁, k₁, l₂, k₂, l₃, k₃,
      spinSign_three s' h2 h4 _ (Fin.succAbove_ne v _) (Fin.succAbove_ne v _)
        (hinj r.rect.left_ne_right), neg_neg]
  · rw [hT, hT', hT', hT', e₃, r₂.tgt_eq, e₂, r₁.tgt_eq, e₁, l₁, k₁, l₂, k₂, l₃, k₃,
      spinSign_three' s' h1 h4 _ (Fin.succAbove_ne v _) (Fin.succAbove_ne v _)
        (hinj r.rect.left_ne_right).symm, neg_neg]

end Grid
