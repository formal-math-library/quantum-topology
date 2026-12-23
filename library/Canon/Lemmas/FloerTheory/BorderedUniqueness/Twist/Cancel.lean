/-
Cancelling a pair of copies joined by the identity.
-/
import Canon.Lemmas.BorderedFloer.CurveTwist.Cancel

/-!
# Cancelling joined copies

If a type D structure has two copies of a set of generators with the identity from the first to
the second, it is homotopy equivalent to the structure on the other generators with the detours
through the copies added.

## Main results

* `FloerTheory.BorderedUniqueness.isHomotopyEquivalent_of_cancel`
-/

open BorderedFloer BorderedFloer.CurveTwist BorderedFloer.CurveClassification TorusAlgebra

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {V Y : Type*} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y]

/-- **Cancelling the arrows between two copies.** -/
theorem isHomotopyEquivalent_of_cancel {N : TypeD (V ⊕ (Y ⊕ Y))} {N₀ : TypeD V}
    (hidem : ∀ v, N.idem (.inl v) = N₀.idem v)
    (hcopy : ∀ y, N.idem (.inr (.inl y)) = N.idem (.inr (.inr y)))
    (hone : ∀ y y', N.δ (.inr (.inl y)) (.inr (.inr y')) =
      if y = y' then ι (N.idem (.inr (.inr y))) else 0)
    (hδ : ∀ u v, N₀.δ u v = N.δ (.inl u) (.inl v) +
      ∑ y, N.δ (.inl u) (.inr (.inr y)) * N.δ (.inr (.inl y)) (.inl v)) :
    N.IsHomotopyEquivalent N₀ := by
  have hl : ∀ u v, ι (N.idem u) * N.δ u v = N.δ u v := fun u v => by
    rw [← N.idem_mul_δ_mul_idem u v, ← mul_assoc, ← mul_assoc, CurveExistence.ι_mul_self]
  have hr : ∀ u v, N.δ u v * ι (N.idem v) = N.δ u v := fun u v => by
    rw [← N.idem_mul_δ_mul_idem u v, mul_assoc, CurveExistence.ι_mul_self]
  have hsq : ∀ u v, ∑ w, N.δ u w * N.δ w v = 0 := fun u v => by
    rw [← Matrix.mul_apply, N.δ_mul_δ, Matrix.zero_apply]
  have hadd : ∀ a : TorusAlgebra, a + a = 0 := fun a =>
    congrFun (congrFun (CurveExistence.add_self (Matrix.of fun (_ : Unit) (_ : Unit) => a)) ()) ()
  have htwo : (2 : TorusAlgebra) = 0 := (one_add_one_eq_two).symm.trans (hadd 1)
  -- the squares of the structure matrix through the copies
  have hXV : ∀ y v, N.δ (.inr (.inr y)) (.inl v) = ∑ u, N.δ (.inr (.inl y)) (.inl u) *
      N.δ (.inl u) (.inl v) + ∑ y', N.δ (.inr (.inl y)) (.inr (.inl y')) *
        N.δ (.inr (.inl y')) (.inl v) := fun y v => by
    have := hsq (.inr (.inl y)) (.inl v)
    simp only [Fintype.sum_sum_type, hone, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, hl] at this
    rw [← add_assoc] at this
    exact (eq_neg_of_add_eq_zero_right this).trans (neg_eq_of_add_eq_zero_right (hadd _))
  have hXX : ∀ y y', N.δ (.inr (.inr y)) (.inr (.inr y')) = ∑ u, N.δ (.inr (.inl y)) (.inl u) *
      N.δ (.inl u) (.inr (.inr y')) + N.δ (.inr (.inl y)) (.inr (.inl y')) := fun y y' => by
    have := hsq (.inr (.inl y)) (.inr (.inr y'))
    simp only [Fintype.sum_sum_type, hone, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hl] at this
    rw [← hcopy, hr, ← add_assoc] at this
    exact (eq_neg_of_add_eq_zero_right this).trans (neg_eq_of_add_eq_zero_right (hadd _))
  let f : Matrix (V ⊕ (Y ⊕ Y)) V TorusAlgebra := Matrix.of fun u v => Sum.elim
    (fun u => if u = v then ι (N₀.idem u) else 0)
    (Sum.elim (fun _ => 0) fun y => N.δ (.inr (.inl y)) (.inl v)) u
  let g : Matrix V (V ⊕ (Y ⊕ Y)) TorusAlgebra := Matrix.of fun u => Sum.elim
    (fun v => if u = v then ι (N₀.idem u) else 0)
    (Sum.elim (fun y => N.δ (.inl u) (.inr (.inr y))) fun _ => 0)
  let h : Matrix (V ⊕ (Y ⊕ Y)) (V ⊕ (Y ⊕ Y)) TorusAlgebra := Matrix.of fun u v => Sum.elim (fun _ => 0)
    (Sum.elim (fun _ => 0) fun y => Sum.elim (fun _ => 0)
      (Sum.elim (fun y' => if y = y' then ι (N.idem (.inr (.inr y))) else 0) fun _ => 0) v) u
  refine isHomotopyEquivalent_of_contraction (f := f) (g := g) (h := h) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (u | y | y) v <;> simp only [f, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · split_ifs with e
      · subst e
        rw [hidem, CurveExistence.ι_mul_self, CurveExistence.ι_mul_self]
      · simp
    · simp
    · rw [← hcopy, ← hidem, N.idem_mul_δ_mul_idem]
  · rintro u (v | y | y) <;> simp only [g, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · split_ifs with e
      · subst e
        rw [hidem, CurveExistence.ι_mul_self, CurveExistence.ι_mul_self]
      · simp
    · rw [hcopy, ← hidem, N.idem_mul_δ_mul_idem]
    · simp
  · rintro (u | y | y) (v | y' | y') <;> simp only [h, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, mul_zero, zero_mul]
    split_ifs with e
    · subst e
      rw [hcopy, CurveExistence.ι_mul_self, CurveExistence.ι_mul_self]
    · simp
  · refine Matrix.ext fun u v => ?_
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, f, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, zero_add,
      ← hidem, hr]
    rcases u with u | y | y <;> simp only [Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const_zero]
    · rw [hδ, mul_add, hl, Finset.mul_sum]
      simp only [← mul_assoc, hl]
    · simp only [hone, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [← hcopy, hl, hadd]
    · simp only [hXV, hXX, hδ, add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum,
        Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm (s := (Finset.univ : Finset V))]
      abel_nf
      simp [htwo]
  · refine Matrix.ext fun u v => ?_
    rcases u with u | y | y <;> rcases v with v | y' | y' <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, TypeD.idMatrix,
        Matrix.diagonal_apply, f, g, h, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, ite_mul, mul_ite, zero_mul,
        mul_zero, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, add_zero, zero_add, hone, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false]
    all_goals (try simp only [← hidem, hl, hr, hcopy])
    all_goals (try rw [← hcopy, hl])
    all_goals (try simp only [hXX])
    all_goals (try abel_nf)
    all_goals (try simp [htwo])
    all_goals (split_ifs with e <;> simp [e, hadd, CurveExistence.ι_mul_self])
  · refine Matrix.ext fun u v => ?_
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, TypeD.idMatrix, Matrix.diagonal_apply, f, g,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, add_zero]
    split_ifs with e <;> simp [e, CurveExistence.ι_mul_self]

end FloerTheory.BorderedUniqueness
