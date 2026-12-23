/-
Vertex models in which a crossing is resolved as in the Kauffman bracket are regular.
-/
import Canon.Lemmas.Links2.VertexModel.Moves
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Vertex models of the Kauffman bracket

Let the matrices of the weights of minima and maxima be inverse to each other, let a crossing be
`A` times two vertical strands plus `A⁻¹` times a maximum below a minimum, the other crossing the
same with `A` and `A⁻¹` exchanged, and let a circle have the value `-A² - A⁻²`.  Then the vertex
model is regular: `Published2.VertexModel.isRegular_of_bracket`.
-/

namespace Published2.VertexModel

universe u v

open Diagram Matrix

variable {S : Type u} {k : Type v} [DecidableEq S]

section Semiring

variable [CommSemiring k] [Fintype S] (M : VertexModel S k)

/-- The state sum of a single row. -/
theorem stateSum_singleton (s : List Elementary) (x y : List S) :
    M.stateSum [s] x y = M.rowWeight s x y := by
  by_cases h : y.length = simpleEnds s false
  · rw [stateSum, sum_ofFn_eq_single h fun z => M.rowWeight s x z * M.stateSum [] z y]
    · rw [stateSum, if_pos rfl, mul_one]
    · intro z hz
      rw [stateSum, if_neg hz, mul_zero]
  · rw [M.stateSum_eq_zero fun h' : IsSliced [s] y.length x.length => h h'.2,
      M.rowWeight_eq_zero fun h' => h h'.2]

/-- The operator of a diagram with two rows. -/
theorem operator_two {s s' : List Elementary} {b n t : ℕ} (h : IsSliced [s] n t)
    (h' : IsSliced [s'] b n) :
    M.operator [s, s'] b t (isSliced_append h h') = M.operator [s] n t h * M.operator [s'] b n h' :=
  M.operator_append h h'

/-- The operator of a diagram with three rows. -/
theorem operator_three {s s' s'' : List Elementary} {b m n t : ℕ} (h : IsSliced [s] n t)
    (h' : IsSliced [s'] m n) (h'' : IsSliced [s''] b m) :
    M.operator [s, s', s''] b t (isSliced_append h (isSliced_append h' h'')) =
      M.operator [s] n t h * (M.operator [s'] m n h' * M.operator [s''] b m h'') :=
  (M.operator_append h (isSliced_append h' h'')).trans (congrArg _ (M.operator_two h' h''))

omit [DecidableEq S] in
/-- A sum over the words with one letter. -/
theorem sum_fin_one (f : (Fin 1 → S) → k) : ∑ z, f z = ∑ a, f ![a] :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) S) _ _ fun _ => congrArg f (List.ofFn_injective rfl)

omit [DecidableEq S] in
/-- A sum over the words with two letters. -/
theorem sum_fin_two (f : (Fin 2 → S) → k) : ∑ z, f z = ∑ a, ∑ b, f ![a, b] := by
  rw [← Fintype.sum_prod_type' fun a b => f ![a, b]]
  exact Fintype.sum_equiv (finTwoArrowEquiv S) _ _ fun z => congrArg f (List.ofFn_injective rfl)

omit [DecidableEq S] in
/-- A sum over the words with three letters. -/
theorem sum_fin_three (f : (Fin 3 → S) → k) : ∑ z, f z = ∑ a, ∑ b, ∑ c, f ![a, b, c] := by
  rw [← Fintype.sum_prod_type' fun a b => ∑ c, f ![a, b, c],
    ← Fintype.sum_prod_type' fun (p : S × S) c => f ![p.1, p.2, c]]
  exact Fintype.sum_equiv
    ⟨fun z => ((z 0, z 1), z 2), fun p => ![p.1.1, p.1.2, p.2],
      fun z => List.ofFn_injective rfl, fun _ => rfl⟩ _ _
    fun z => congrArg f (List.ofFn_injective rfl)

end Semiring

variable [CommRing k] [Fintype S] {M : VertexModel S k} {A : kˣ}

/-- **Vertex models of the Kauffman bracket are regular.**  The weights of the maxima and minima are
two matrices inverse to each other, the crossings are the combinations of the two smoothings with
the coefficients `A` and `A⁻¹`, and a circle has the value `-A² - A⁻²`. -/
theorem isRegular_of_bracket
    (pos : ∀ a b c d, M.weight .crossPos ![a, b] ![c, d] = A * (if a = c ∧ b = d then 1 else 0) +
      ↑A⁻¹ * (M.weight .min ![a, b] ![] * M.weight .max ![] ![c, d]))
    (neg : ∀ a b c d, M.weight .crossNeg ![a, b] ![c, d] =
      ↑A⁻¹ * (if a = c ∧ b = d then 1 else 0) +
        A * (M.weight .min ![a, b] ![] * M.weight .max ![] ![c, d]))
    (inv : (of fun a b => M.weight .min ![a, b] ![]) *
      (of fun a b => M.weight .max ![] ![a, b]) = 1)
    (loop : ∑ a, ∑ b, M.weight .max ![] ![a, b] * M.weight .min ![a, b] ![] =
      -(A : k) ^ 2 - (↑A⁻¹ : k) ^ 2) : M.IsRegular := by
  have hAA : (A : k) * ↑A⁻¹ = 1 := A.mul_inv
  have h : ∀ a c, ∑ b, M.weight .max ![] ![b, c] * M.weight .min ![a, b] ![] =
      if a = c then 1 else 0 := fun a c => by
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using congrFun (congrFun inv a) c
  have inv' : (of fun a b => M.weight .max ![] ![a, b]) *
      (of fun a b => M.weight .min ![a, b] ![]) = 1 := mul_eq_one_comm.mp inv
  have h' : ∀ a c, ∑ b, M.weight .max ![] ![a, b] * M.weight .min ![b, c] ![] =
      if a = c then 1 else 0 := fun a c => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun inv' a) c
  -- the maxima and minima beside a strand
  set m₁ := M.operator [[.max, .id]] 3 1 (by decide) with hm₁
  set m₂ := M.operator [[.id, .max]] 3 1 (by decide) with hm₂
  set c₁ := M.operator [[.min, .id]] 1 3 (by decide) with hc₁
  set c₂ := M.operator [[.id, .min]] 1 3 (by decide) with hc₂
  have e12 : m₁ * c₂ = 1 := by
    ext x y
    simp [operator_apply, stateSum_singleton, hm₁, hc₂, Matrix.mul_apply, rowWeight,
      pieceWeight_id, pieceWeight_max, pieceWeight_min, Elementary.ends, sum_fin_three,
      Matrix.one_apply, funext_iff, eq_comm, h']
  have e21 : m₂ * c₁ = 1 := by
    ext x y
    simp [operator_apply, stateSum_singleton, hm₂, hc₁, Matrix.mul_apply, rowWeight,
      pieceWeight_id, pieceWeight_max, pieceWeight_min, Elementary.ends, sum_fin_three,
      Matrix.one_apply, funext_iff, eq_comm, h]
  have e11 : m₁ * c₁ = (-(A : k) ^ 2 - (↑A⁻¹ : k) ^ 2) • 1 := by
    ext x y
    simp [operator_apply, stateSum_singleton, hm₁, hc₁, Matrix.mul_apply, rowWeight,
      pieceWeight_id, pieceWeight_max, pieceWeight_min, Elementary.ends, sum_fin_three,
      Matrix.one_apply, funext_iff, eq_comm, loop]
  have e22 : m₂ * c₂ = (-(A : k) ^ 2 - (↑A⁻¹ : k) ^ 2) • 1 := by
    ext x y
    simp [operator_apply, stateSum_singleton, hm₂, hc₂, Matrix.mul_apply, rowWeight,
      pieceWeight_id, pieceWeight_max, pieceWeight_min, Elementary.ends, sum_fin_three,
      Matrix.one_apply, funext_iff, eq_comm, loop]
  -- the crossings beside a strand
  have p₁ : M.operator [[.crossPos, .id]] 3 3 (by decide) =
      (A : k) • 1 + (↑A⁻¹ : k) • (c₁ * m₁) := by
    ext x y
    simp [operator_apply, stateSum_singleton, hm₁, hc₁, Matrix.mul_apply, rowWeight,
      pieceWeight_id, pieceWeight_max, pieceWeight_min, pieceWeight_crossPos, Elementary.ends,
      sum_fin_one, pos, Matrix.one_apply, funext_iff, Fin.forall_fin_succ]
    split_ifs <;> simp_all
  have n₁ : M.operator [[.crossNeg, .id]] 3 3 (by decide) =
      (↑A⁻¹ : k) • 1 + (A : k) • (c₁ * m₁) := by
    ext x y
    simp [operator_apply, stateSum_singleton, hm₁, hc₁, Matrix.mul_apply, rowWeight,
      pieceWeight_id, pieceWeight_max, pieceWeight_min, pieceWeight_crossNeg, Elementary.ends,
      sum_fin_one, neg, Matrix.one_apply, funext_iff, Fin.forall_fin_succ]
    split_ifs <;> simp_all
  have p₂ : M.operator [[.id, .crossPos]] 3 3 (by decide) =
      (A : k) • 1 + (↑A⁻¹ : k) • (c₂ * m₂) := by
    ext x y
    simp [operator_apply, stateSum_singleton, hm₂, hc₂, Matrix.mul_apply, rowWeight,
      pieceWeight_id, pieceWeight_max, pieceWeight_min, pieceWeight_crossPos, Elementary.ends,
      sum_fin_one, pos, Matrix.one_apply, funext_iff, Fin.forall_fin_succ]
    split_ifs <;> simp_all
  have n₂ : M.operator [[.id, .crossNeg]] 3 3 (by decide) =
      (↑A⁻¹ : k) • 1 + (A : k) • (c₂ * m₂) := by
    ext x y
    simp [operator_apply, stateSum_singleton, hm₂, hc₂, Matrix.mul_apply, rowWeight,
      pieceWeight_id, pieceWeight_max, pieceWeight_min, pieceWeight_crossNeg, Elementary.ends,
      sum_fin_one, neg, Matrix.one_apply, funext_iff, Fin.forall_fin_succ]
    split_ifs <;> simp_all
  have e12' {n : Type u} (X : Matrix (Fin 1 → S) n k) : m₁ * (c₂ * X) = X := by
    rw [← Matrix.mul_assoc, e12, Matrix.one_mul]
  have e21' {n : Type u} (X : Matrix (Fin 1 → S) n k) : m₂ * (c₁ * X) = X := by
    rw [← Matrix.mul_assoc, e21, Matrix.one_mul]
  have e11' {n : Type u} (X : Matrix (Fin 1 → S) n k) :
      m₁ * (c₁ * X) = (-(A : k) ^ 2 - (↑A⁻¹ : k) ^ 2) • X := by
    rw [← Matrix.mul_assoc, e11, Matrix.smul_mul, Matrix.one_mul]
  have e22' {n : Type u} (X : Matrix (Fin 1 → S) n k) :
      m₂ * (c₂ * X) = (-(A : k) ^ 2 - (↑A⁻¹ : k) ^ 2) • X := by
    rw [← Matrix.mul_assoc, e22, Matrix.smul_mul, Matrix.one_mul]
  -- the two smoothings of a crossing without further strands
  set m₀ := M.operator [[.max]] 2 0 (by decide) with hm₀
  set c₀ := M.operator [[.min]] 0 2 (by decide) with hc₀
  have e00 : m₀ * c₀ = (-(A : k) ^ 2 - (↑A⁻¹ : k) ^ 2) • 1 := by
    ext x y
    simp [operator_apply, stateSum_singleton, hm₀, hc₀, Matrix.mul_apply, rowWeight,
      pieceWeight_max, pieceWeight_min, Elementary.ends, sum_fin_two, Matrix.one_apply, funext_iff,
      loop]
  have e00' {n : Type u} (X : Matrix (Fin 0 → S) n k) :
      m₀ * (c₀ * X) = (-(A : k) ^ 2 - (↑A⁻¹ : k) ^ 2) • X := by
    rw [← Matrix.mul_assoc, e00, Matrix.smul_mul, Matrix.one_mul]
  have p₀ : M.operator [[.crossPos]] 2 2 (by decide) = (A : k) • 1 + (↑A⁻¹ : k) • (c₀ * m₀) := by
    ext x y
    simp [operator_apply, stateSum_singleton, hm₀, hc₀, Matrix.mul_apply, rowWeight,
      pieceWeight_max, pieceWeight_min, pieceWeight_crossPos, Elementary.ends, pos,
      Matrix.one_apply, funext_iff, Fin.forall_fin_succ]
  have n₀ : M.operator [[.crossNeg]] 2 2 (by decide) = (↑A⁻¹ : k) • 1 + (A : k) • (c₀ * m₀) := by
    ext x y
    simp [operator_apply, stateSum_singleton, hm₀, hc₀, Matrix.mul_apply, rowWeight,
      pieceWeight_max, pieceWeight_min, pieceWeight_crossNeg, Elementary.ends, neg,
      Matrix.one_apply, funext_iff, Fin.forall_fin_succ]
  constructor
  · constructor
    · refine (M.operator_three (n := 3) (m := 3) (by decide) (by decide) (by decide)).trans
        (Eq.trans ?_
          (M.operator_three (n := 3) (m := 3) (by decide) (by decide) (by decide)).symm)
      simp [p₁, p₂, ← hm₁, ← hm₂, ← hc₁, ← hc₂, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
        e11, e12, e21, e22]
    · refine (M.operator_three (n := 3) (m := 3) (by decide) (by decide) (by decide)).trans
        (Eq.trans ?_
          (M.operator_three (n := 3) (m := 3) (by decide) (by decide) (by decide)).symm)
      simp [n₁, n₂, ← hm₁, ← hm₂, ← hc₁, ← hc₂, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
        e11, e12, e21, e22]
  · constructor
    · refine (M.operator_two (n := 2) (by decide) (by decide)).trans ?_
      simp only [p₀, n₀, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, e00']
      linear_combination (norm := module) hAA • (1 : Matrix (Fin 2 → S) (Fin 2 → S) k) -
        (((A : k) ^ 2 + (↑A⁻¹ : k) ^ 2) * hAA) • (c₀ * m₀)
    · refine (M.operator_two (n := 2) (by decide) (by decide)).trans ?_
      simp only [p₀, n₀, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, e00']
      linear_combination (norm := module) hAA • (1 : Matrix (Fin 2 → S) (Fin 2 → S) k) -
        (((A : k) ^ 2 + (↑A⁻¹ : k) ^ 2) * hAA) • (c₀ * m₀)
  · refine (M.operator_three (n := 3) (m := 3) (by decide) (by decide) (by decide)).trans
      (Eq.trans ?_ (M.operator_three (n := 3) (m := 3) (by decide) (by decide) (by decide)).symm)
    simp only [p₁, p₂, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, e12', e21', e11', e22']
    linear_combination (norm := module)
      (((A : k) ^ 2 * ↑A⁻¹ + (↑A⁻¹ : k) ^ 3) * hAA) • (c₂ * m₂) -
        (((A : k) ^ 2 * ↑A⁻¹ + (↑A⁻¹ : k) ^ 3) * hAA) • (c₁ * m₁)
  · exact ⟨(M.operator_two (n := 3) (by decide) (by decide)).trans e12,
      (M.operator_two (n := 3) (by decide) (by decide)).trans e21⟩
  · refine (M.operator_two (n := 3) (by decide) (by decide)).trans
      (Eq.trans ?_ (M.operator_two (n := 3) (by decide) (by decide)).symm)
    simp [p₁, n₂, ← hm₁, ← hm₂, Matrix.mul_add, e12', e21', add_comm]
  · refine (M.operator_two (n := 3) (by decide) (by decide)).trans
      (Eq.trans ?_ (M.operator_two (n := 3) (by decide) (by decide)).symm)
    simp [n₁, p₂, ← hm₁, ← hm₂, Matrix.mul_add, e12', e21', add_comm]

end Published2.VertexModel
