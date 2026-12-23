/-
Sums of a cocycle over glued tetrahedra do not depend on the vertices.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Change of the vertices of glued tetrahedra

Let the triangles of finitely many tetrahedra be glued in pairs, and let `V` be a function of
quadruples whose alternating sum over quintuples vanishes. The signed sum of `V` over the tetrahedra
is the same for any two choices of their vertices, if `V` does not distinguish glued triangles
jointly for both choices.

## Main results

* `FurtherNotions.IdealDegree.sum_eq_sum_of_pairing`
-/

open Finset

namespace FurtherNotions.IdealDegree

variable {α A : Type*} [AddCommGroup A]

/-- The values of a function of quadruples on the prism between two triangles. -/
def prismValue (V : (Fin 4 → α) → A) (a b : Fin 3 → α) : A :=
  V ![a 0, b 0, b 1, b 2] - V ![a 0, a 1, b 1, b 2] + V ![a 0, a 1, a 2, b 2]

/-- The difference of a cocycle at two tetrahedra is the signed sum over the prisms between their
triangles. -/
theorem sub_eq_sum_prismValue {V : (Fin 4 → α) → A}
    (hV : ∀ u : Fin 5 → α, ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • V (u ∘ i.succAbove) = 0)
    (a b : Fin 4 → α) :
    V b - V a = ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) •
      prismValue V (a ∘ i.succAbove) (b ∘ i.succAbove) := by
  have hsub : ∀ x₀ x₁ x₂ x₃ x₄ : α, V ![x₁, x₂, x₃, x₄] - V ![x₀, x₂, x₃, x₄] +
      V ![x₀, x₁, x₃, x₄] - V ![x₀, x₁, x₂, x₄] + V ![x₀, x₁, x₂, x₃] = 0 := by
    intro x₀ x₁ x₂ x₃ x₄
    have h := hV ![x₀, x₁, x₂, x₃, x₄]
    have e : ∀ i : Fin 5, ![x₀, x₁, x₂, x₃, x₄] ∘ i.succAbove =
        ![![x₁, x₂, x₃, x₄], ![x₀, x₂, x₃, x₄], ![x₀, x₁, x₃, x₄], ![x₀, x₁, x₂, x₄],
          ![x₀, x₁, x₂, x₃]] i := fun i => by
      funext j
      fin_cases i <;> fin_cases j <;> rfl
    simp only [e, Fin.sum_univ_five, Matrix.cons_val] at h
    norm_num [pow_succ] at h
    linear_combination (norm := abel) h
  have e₀ : ∀ j : Fin 3, (0 : Fin 4).succAbove j = ![1, 2, 3] j := by decide
  have e₁ : ∀ j : Fin 3, (1 : Fin 4).succAbove j = ![0, 2, 3] j := by decide
  have e₂ : ∀ j : Fin 3, (2 : Fin 4).succAbove j = ![0, 1, 3] j := by decide
  have e₃ : ∀ j : Fin 3, (3 : Fin 4).succAbove j = ![0, 1, 2] j := by decide
  have e : ∀ c : Fin 4 → α, c = ![c 0, c 1, c 2, c 3] := fun c =>
    funext fun i => by fin_cases i <;> rfl
  rw [e a, e b]
  simp only [Fin.sum_univ_four, prismValue, Function.comp_apply, e₀, e₁, e₂, e₃, Matrix.cons_val]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul,
    neg_one_sq, show ((3 : Fin 4) : ℕ) = 3 from rfl, show (-1 : ℤ) ^ 3 = -1 by norm_num]
  linear_combination (norm := abel) hsub (a 0) (b 0) (b 1) (b 2) (b 3) -
    hsub (a 0) (a 1) (b 1) (b 2) (b 3) + hsub (a 0) (a 1) (a 2) (b 2) (b 3) -
      hsub (a 0) (a 1) (a 2) (a 3) (b 3)

/-- **The sum of a cocycle over glued tetrahedra does not depend on the vertices.** -/
theorem sum_eq_sum_of_pairing {V : (Fin 4 → α) → A}
    (hV : ∀ u : Fin 5 → α, ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • V (u ∘ i.succAbove) = 0)
    {ι : Type*} [Fintype ι] {ε : ι → ℤ} {pair : ι × Fin 4 → ι × Fin 4}
    (hpair : Function.Involutive pair)
    (hsign : ∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    {a b : ι → Fin 4 → α}
    (hglue : ∀ f, ∃ r : α → α → Prop,
      (∀ u v : Fin 4 → α, (∀ i, r (u i) (v i)) → V u = V v) ∧
      (∀ j, r (a f.1 (f.2.succAbove j)) (a (pair f).1 ((pair f).2.succAbove j))) ∧
      ∀ j, r (b f.1 (f.2.succAbove j)) (b (pair f).1 ((pair f).2.succAbove j))) :
    ∑ t, ε t • V (b t) = ∑ t, ε t • V (a t) := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  simp only [← smul_sub, sub_eq_sum_prismValue hV, smul_sum, smul_smul]
  rw [← Fintype.sum_prod_type' (f := fun t (i : Fin 4) => (ε t * (-1) ^ (i : ℕ)) •
    prismValue V (a t ∘ i.succAbove) (b t ∘ i.succAbove))]
  refine sum_involution (fun f _ => pair f) (fun f _ => ?_) (fun f _ hne he => hne ?_)
    (fun _ _ => mem_univ _) fun f _ => hpair f
  · obtain ⟨r, hr, ha, hb⟩ := hglue f
    have e : prismValue V (a f.1 ∘ f.2.succAbove) (b f.1 ∘ f.2.succAbove) =
        prismValue V (a (pair f).1 ∘ (pair f).2.succAbove)
          (b (pair f).1 ∘ (pair f).2.succAbove) := by
      refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_ <;> refine hr _ _ fun i => ?_ <;>
        fin_cases i
      exacts [ha 0, hb 0, hb 1, hb 2, ha 0, ha 1, hb 1, hb 2, ha 0, ha 1, ha 2, hb 2]
    rw [hsign f, e, neg_smul, add_neg_cancel]
  · have := hsign f
    rw [he] at this
    rw [show ε f.1 * (-1) ^ (f.2 : ℕ) = 0 by omega, zero_smul]

end FurtherNotions.IdealDegree
