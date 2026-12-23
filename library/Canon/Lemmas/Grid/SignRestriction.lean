/-
Sign assignments on a grid and on the grid with one more circle of each kind that agree along the
insertion of a point.
-/
import Canon.Lemmas.Grid.SpinSign
import Canon.Lemmas.Grid.SignedStabilizationInsert

/-!
# Sign assignments that restrict along the insertion of a point

The signs of `Grid.exists_spinSign` are defined for every grid state and every ordered pair of
vertical circles, and their rules only involve two-step words of transpositions.  Inserting a
point into the grid states turns a transposition of two vertical circles into the transposition
of the corresponding circles (`Grid.insertPoint_mul_swap`), so the signs of the grid of size
`n + 1`, evaluated on the states with an inserted point and on the old circles, obey the same
rules on the grid of size `n`.  Hence there are sign assignments `T` of the small grid and `T'`
of the large one such that `T` is the restriction of `T'`
(`Grid.exists_signAssignment_isSignRestriction`).  This is how the grid complex with integer
coefficients of a diagram is compared with that of a stabilization of the diagram.
-/

namespace Grid

variable {n : ℕ}

/-- Inserting the point `(v, v)` into the identity gives the identity. -/
theorem insertPoint_one (v : Fin (n + 1)) : insertPoint v v (1 : Equiv.Perm (Fin n)) = 1 := by
  ext1 i
  induction i using Fin.succAboveCases v with
  | x => rw [insertPoint_apply_self, Equiv.Perm.one_apply]
  | p i => rw [insertPoint_apply_succAbove, Equiv.Perm.one_apply, Equiv.Perm.one_apply]

/-- Inserting a circle turns a product of two transpositions of circles into the product of the
transpositions of the corresponding circles. -/
theorem insertPoint_swap_mul_swap (v : Fin (n + 1)) (a b c d : Fin n) :
    insertPoint v v (Equiv.swap a b * Equiv.swap c d) =
      Equiv.swap (v.succAbove a) (v.succAbove b) * Equiv.swap (v.succAbove c) (v.succAbove d) := by
  rw [insertPoint_mul_swap, ← one_mul (Equiv.swap a b), insertPoint_mul_swap, insertPoint_one,
    one_mul]

/-- **Sign assignments that restrict along the insertion of a point.**  For every point
`(v, h)` of the grid of size `n + 1` there are a sign assignment of the grid of size `n` and a
sign assignment of the grid of size `n + 1` such that the first is the restriction of the second
along the insertion of that point. -/
theorem exists_signAssignment_isSignRestriction (n : ℕ) (v h : Fin (n + 1)) :
    ∃ (T : SignAssignment n) (T' : SignAssignment (n + 1)),
      IsSignRestriction v h T.sign T'.sign := by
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
  refine ⟨T, T', fun r r' hsrc hl hr => ?_⟩
  rw [hT, hT', hsrc, hl, hr]

end Grid
