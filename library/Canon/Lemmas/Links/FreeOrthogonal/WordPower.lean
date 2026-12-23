/-
The tensor powers of a square matrix over an algebra, in the bases of words.
-/
import Mathlib.Algebra.Star.Unitary
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Tensor powers of a matrix

The `k`-th tensor power of a free module with basis `e₁, …, eₙ` has the basis of the tensors `e_w`,
for the words `w` of length `k`. For a square matrix `u` over an algebra that need not be
commutative, `wordPower u k` is its `k`-th tensor power in this basis. It is unitary if `u` is.
-/

open Matrix

namespace Published.FreeOrthogonal

variable {n k l : ℕ} {B : Type*}

/-! ### Sums over words -/

theorem sum_one [AddCommMonoid B] (f : (Fin 1 → Fin n) → B) : ∑ w, f w = ∑ a, f ![a] := by
  rw [← (Equiv.funUnique (Fin 1) (Fin n)).symm.sum_comp]
  refine Finset.sum_congr rfl fun a _ => congrArg f (funext fun i => ?_)
  rw [Subsingleton.elim i 0]
  rfl

theorem sum_append [AddCommMonoid B] (f : (Fin (k + l) → Fin n) → B) :
    ∑ w, f w = ∑ p, ∑ q, f (Fin.append p q) := by
  rw [← (Fin.appendEquiv k l).sum_comp, Fintype.sum_prod_type]
  rfl

theorem sum_two [AddCommMonoid B] (f : (Fin 2 → Fin n) → B) :
    ∑ w, f w = ∑ a, ∑ b, f ![a, b] := by
  rw [← (finTwoArrowEquiv _).symm.sum_comp, Fintype.sum_prod_type]
  rfl

theorem sum_cons [AddCommMonoid B] (f : (Fin (k + 1) → Fin n) → B) :
    ∑ w, f w = ∑ a, ∑ w, f (Fin.cons a w) := by
  rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type]
  rfl

/-! ### Tensor powers -/

/-- The `k`-th tensor power of a square matrix, in the bases of words: the entry at two words is the
product of the entries of the matrix at their letters, in the order of the word. -/
def wordPower [Monoid B] (u : Matrix (Fin n) (Fin n) B) (k : ℕ) :
    Matrix (Fin k → Fin n) (Fin k → Fin n) B :=
  .of fun w z => (List.ofFn fun i => u (w i) (z i)).prod

theorem wordPower_append [Monoid B] (u : Matrix (Fin n) (Fin n) B) (w z : Fin k → Fin n)
    (w' z' : Fin l → Fin n) :
    wordPower u (k + l) (Fin.append w w') (Fin.append z z') =
      wordPower u k w z * wordPower u l w' z' := by
  rw [wordPower, wordPower, wordPower, of_apply, of_apply, of_apply, ← List.prod_append,
    ← List.ofFn_fin_append]
  congr 2
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem wordPower_two [Monoid B] (u : Matrix (Fin n) (Fin n) B) (w z : Fin 2 → Fin n) :
    wordPower u 2 w z = u (w 0) (z 0) * u (w 1) (z 1) := by
  simp [wordPower]

theorem wordPower_cons [Monoid B] (u : Matrix (Fin n) (Fin n) B) (a b : Fin n)
    (w z : Fin k → Fin n) :
    wordPower u (k + 1) (Fin.cons a w) (Fin.cons b z) = u a b * wordPower u k w z := by
  simp [wordPower]

theorem wordPower_mem_unitary [Semiring B] [StarRing B] {u : Matrix (Fin n) (Fin n) B}
    (hu : u ∈ unitary (Matrix (Fin n) (Fin n) B)) (k : ℕ) :
    wordPower u k ∈ unitary (Matrix (Fin k → Fin n) (Fin k → Fin n) B) := by
  have h1 : ∀ a b, ∑ c, star (u c a) * u c b = if a = b then 1 else 0 := fun a b =>
    congrFun (congrFun (Unitary.mem_iff.1 hu).1 a) b
  have h2 : ∀ a b, ∑ c, u a c * star (u b c) = if a = b then 1 else 0 := fun a b =>
    congrFun (congrFun (Unitary.mem_iff.1 hu).2 a) b
  suffices h : (∀ w z : Fin k → Fin n, ∑ x, star (wordPower u k x w) * wordPower u k x z =
      if w = z then 1 else 0) ∧
      ∀ w z : Fin k → Fin n, ∑ x, wordPower u k w x * star (wordPower u k z x) =
        if w = z then 1 else 0 from
    Unitary.mem_iff.2 ⟨Matrix.ext fun w z => h.1 w z, Matrix.ext fun w z => h.2 w z⟩
  induction k with
  | zero => simp [wordPower, Subsingleton.elim _ (default : Fin 0 → Fin n)]
  | succ k ih =>
    constructor <;> intro w z <;> rw [sum_cons] <;>
      induction w using Fin.consCases with | cons a w => ?_ <;>
      induction z using Fin.consCases with | cons b z => ?_ <;>
      simp only [wordPower_cons, Fin.cons_inj, ite_and, star_mul]
    · rw [Finset.sum_comm]
      calc ∑ x, ∑ c, star (wordPower u k x w) * star (u c a) * (u c b * wordPower u k x z)
          = ∑ x, star (wordPower u k x w) * (∑ c, star (u c a) * u c b) * wordPower u k x z := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        _ = _ := by
            rw [h1]
            split_ifs <;> simp [ih.1, *]
    · calc ∑ c, ∑ x, u a c * wordPower u k w x * (star (wordPower u k z x) * star (u b c))
          = ∑ c, u a c * (∑ x, wordPower u k w x * star (wordPower u k z x)) * star (u b c) := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        _ = _ := by
            rw [ih.2]
            split_ifs <;> simp [*]

end Published.FreeOrthogonal
