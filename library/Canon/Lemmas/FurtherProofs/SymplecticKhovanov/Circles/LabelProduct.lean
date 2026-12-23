/-
Products of commuting operators with labels.
-/
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Products of operators with labels

A choice of some of `n` operators is a labelling of `Fin n`.  If the operators commute, and at a
vector their squares vanish and the product of all does not, then the products of the choices are
linearly independent at the vector.

## Main results

* `SeidelSmith.labelProduct`: the product of the chosen operators.
* `SeidelSmith.apply_labelProduct`: one more factor changes its label.
* `SeidelSmith.linearIndependent_labelProduct`
-/

namespace SeidelSmith

open Function

variable {F M N : Type*} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]

/-- The product of the operators whose labels are `true`. -/
def labelProduct (x : ℕ → Module.End F M) : (n : ℕ) → (Fin n → Bool) → Module.End F M
  | 0, _ => 1
  | n + 1, l => (if l 0 then x 0 else 1) * labelProduct (fun i => x (i + 1)) n fun i => l i.succ

variable {x : ℕ → Module.End F M} {n : ℕ} {l : Fin n → Bool} {v : M}

/-- An operator that commutes with the factors commutes with the product. -/
theorem commute_labelProduct {a : Module.End F M} (h : ∀ i < n, Commute a (x i)) :
    Commute a (labelProduct x n l) := by
  induction n generalizing x with
  | zero => exact Commute.one_right a
  | succ n ih =>
    refine Commute.mul_right ?_ (ih fun i hi => h (i + 1) (by omega))
    split_ifs
    · exact h 0 (by omega)
    · exact Commute.one_right a

/-- One more factor changes its label, or gives zero. -/
theorem apply_labelProduct (hc : ∀ i < n, ∀ j < n, Commute (x i) (x j))
    (hs : ∀ i < n, x i (x i v) = 0) (j : Fin n) :
    x j (labelProduct x n l v) = if l j then 0 else labelProduct x n (update l j true) v := by
  induction n generalizing x with
  | zero => exact j.elim0
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      by_cases h : l 0
      · have h1 : Commute (x 0) (labelProduct (fun i => x (i + 1)) n fun i => l i.succ) :=
          commute_labelProduct fun i hi => hc 0 (by omega) _ (by omega)
        have h2 := congr($((h1.mul_left h1).eq) v)
        simp only [Module.End.mul_apply, hs 0 n.succ_pos, map_zero] at h2
        simpa [labelProduct, h] using h2
      · simp [labelProduct, h]
    | succ i =>
      have h1 : Commute (x (i + 1)) (if l 0 then x 0 else 1) := by
        split_ifs
        · exact hc _ (by omega) 0 (by omega)
        · exact Commute.one_right _
      have h2 := ih (x := fun i => x (i + 1)) (l := fun i => l i.succ)
        (fun i hi j hj => hc _ (by omega) _ (by omega)) (fun i hi => hs _ (by omega)) i
      have h3 : (fun k => update l i.succ true k.succ) = update (fun k => l k.succ) i true :=
        update_comp_eq_of_injective l (Fin.succ_injective n) i true
      simp only [labelProduct, Fin.val_succ]
      rw [← Module.End.mul_apply, ← mul_assoc, h1.eq, mul_assoc, Module.End.mul_apply,
        Module.End.mul_apply, h2, h3, update_of_ne (Fin.succ_ne_zero i).symm]
      split_ifs <;> simp

/-- A linear map that intertwines the factors intertwines the products. -/
theorem map_labelProduct {f : M →ₗ[F] N} {y : ℕ → Module.End F N}
    (h : ∀ i < n, ∀ w, f (x i w) = y i (f w)) (v : M) :
    f (labelProduct x n l v) = labelProduct y n l (f v) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (x := fun i => x (i + 1)) (y := fun i => y (i + 1)) (l := fun i => l i.succ)
      fun i hi => h _ (by omega)
    simp only [labelProduct, Module.End.mul_apply]
    split_ifs
    · rw [h 0 (by omega), h1]
    · simpa using h1

/-- If the product of all is not zero at a vector, the products are linearly independent there. -/
theorem linearIndependent_labelProduct (hc : ∀ i < n, ∀ j < n, Commute (x i) (x j))
    (hs : ∀ i < n, x i (x i v) = 0) (h : labelProduct x n (fun _ => true) v ≠ 0) :
    LinearIndependent F fun l => labelProduct x n l v := by
  induction n generalizing x v with
  | zero => exact linearIndependent_unique_iff.2 h
  | succ n ih =>
    have h1 : ∀ l w, x 0 (labelProduct (fun i => x (i + 1)) n l w) =
        labelProduct (fun i => x (i + 1)) n l (x 0 w) := fun l w =>
      congr($(commute_labelProduct fun i hi => hc 0 (by omega) _ (by omega)) w)
    have h2 := ih (x := fun i => x (i + 1)) (v := x 0 v)
      (fun i hi j hj => hc _ (by omega) _ (by omega))
      (fun i hi => by
        have h3 := hc 0 (by omega) (i + 1) (by omega)
        have h4 := congr($((h3.mul_right h3).eq) v)
        simp only [Module.End.mul_apply, hs (i + 1) (by omega), map_zero] at h4
        exact h4.symm) (by simpa [labelProduct, h1] using h)
    rw [Fintype.linearIndependent_iff] at h2 ⊢
    intro g hg
    have h3 : ∑ l, g (Fin.cons true l) • labelProduct (fun i => x (i + 1)) n l (x 0 v) +
        ∑ l, g (Fin.cons false l) • labelProduct (fun i => x (i + 1)) n l v = 0 := by
      rw [← hg, ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
      simp [labelProduct, h1, Fin.consEquiv]
    have h4 : ∀ l, g (Fin.cons false l) = 0 := h2 _ (by
      simpa [h1, hs 0 n.succ_pos] using congrArg (x 0) h3)
    have h5 := h2 _ (by simpa [h4] using h3)
    intro l
    rw [← Fin.cons_self_tail l]
    cases l 0
    · exact h4 _
    · exact h5 _

end SeidelSmith
