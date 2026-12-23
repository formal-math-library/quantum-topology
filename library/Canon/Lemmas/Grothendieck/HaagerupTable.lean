/-
The fusion rules of the Haagerup category from a multiplication table (ring-theoretic core).
-/
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The Haagerup fusion rules from a multiplication table

Ring-theoretic core of the determination of the fusion rules of the even part of a Haagerup
subfactor from its principal graphs. The six even vertices `0, 2, 4, 6, 7, 9` of the first graph
of the Haagerup pair label six elements `t 0 = 1, …, t 5` of a ring `K` (in the application, the
classes of the simple objects in the Grothendieck ring), and the graph gives the matrix of right
multiplication by the class `g = 1 + t 1` of the generator.

* `TensorCat.HaagerupTable.gram`: the matrix of the numbers of common odd neighbours.
* `TensorCat.HaagerupTable.table_of_gram`: the table of right multiplication by `t 1`.
* `TensorCat.HaagerupTable.dim_eq_one`: a positive character takes the value `1` on `t 3`, `t 5`.
* `TensorCat.HaagerupTable.units_rules`: `t 3 * t 3 = t 5` and `t 3 * t 5 = 1`.
* `TensorCat.HaagerupTable.mul_three_mem`: `t 1 * t 3` is one of `t 1`, `t 2`, `t 4`.
* `TensorCat.HaagerupTable.rules`, `TensorCat.HaagerupTable.rules_of_gram`: the fusion rules
  `a ^ 3 = 1`, `r * a = a ^ 2 * r`, `r ^ 2 = 1 + (1 + a + a ^ 2) * r` for `a = t 3`, `r = t 1`,
  once `t 3 * g = g * t 3` implies `g * t 3 = g` (the information of the second graph).
-/

namespace TensorCat

namespace HaagerupTable

variable {K : Type*} [Ring K]

/-- The dimensions: from the multiplication table of right multiplication by `t 1`, a ring
homomorphism to the reals that is at least `1` on the six elements takes the value `1` on
`t 3` and `t 5`. -/
theorem dim_eq_one (t : Fin 6 → K) (χ : K →+* ℝ) (h0 : t 0 = 1)
    (hpos : ∀ i, 1 ≤ χ (t i))
    (h1 : t 1 * t 1 = t 0 + t 1 + t 2 + t 4)
    (h2 : t 2 * t 1 = t 1 + t 2 + t 3 + t 4)
    (h3 : t 3 * t 1 = t 2)
    (h4 : t 4 * t 1 = t 1 + t 2 + t 4 + t 5)
    (h5 : t 5 * t 1 = t 4) :
    χ (t 3) = 1 ∧ χ (t 5) = 1 ∧ χ (t 1) ≠ 1 ∧ χ (t 2) = χ (t 1) ∧ χ (t 4) = χ (t 1) := by
  have e1 := congrArg χ h1
  have e2 := congrArg χ h2
  have e3 := congrArg χ h3
  have e4 := congrArg χ h4
  have e5 := congrArg χ h5
  simp only [map_mul, map_add, h0, map_one] at e1 e2 e3 e4 e5
  have p1 := hpos 1
  have p2 := hpos 2
  have p3 := hpos 3
  have p4 := hpos 4
  have p5 := hpos 5
  have hd : 0 < χ (t 1) * χ (t 1) - 1 := by linarith
  have h35 : χ (t 3) = χ (t 5) := by
    have : (χ (t 1) * χ (t 1) - 1) * (χ (t 3) - χ (t 5)) = 0 := by
      linear_combination χ (t 1) * (e3 - e5) + (e2 - e4)
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hd.ne'
    · linarith
  have h3' : χ (t 3) = 1 := by
    have hx2 : χ (t 2) = χ (t 3) * χ (t 1) := e3.symm
    have hx4 : χ (t 4) = χ (t 3) * χ (t 1) := by rw [h35]; exact e5.symm
    rw [hx2, hx4] at e1 e2
    have : (χ (t 1) * χ (t 1) - 1) * (χ (t 3) - 1) = 0 := by
      linear_combination e2 - e1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hd.ne'
    · linarith
  refine ⟨h3', h35 ▸ h3', ?_, ?_, ?_⟩
  · intro h
    rw [h] at hd
    linarith
  · rw [← e3, h3', one_mul]
  · rw [← e5, ← h35, h3', one_mul]


/-- The elements of dimension one form a cyclic group of order three: `t 3 * t 3 = t 5` and
`t 3 * t 5 = 1`. -/
theorem units_rules (t : Fin 6 → K) (χ : K →+* ℝ) (hinj : Function.Injective t) (h0 : t 0 = 1)
    (hχ : χ (t 3) = 1 ∧ χ (t 5) = 1 ∧ χ (t 1) ≠ 1 ∧ χ (t 2) = χ (t 1) ∧ χ (t 4) = χ (t 1))
    (hunit : ∀ i, χ (t i) = 1 → IsUnit (t i))
    (hsimple : ∀ i j, χ (t j) = 1 → ∃ l, t i * t j = t l) :
    t 3 * t 3 = t 5 ∧ t 3 * t 5 = 1 := by
  obtain ⟨h3, h5, h1ne, h2e, h4e⟩ := hχ
  have hcl : ∀ i j, χ (t i) = 1 → χ (t j) = 1 →
      t i * t j = 1 ∨ t i * t j = t 3 ∨ t i * t j = t 5 := by
    intro i j hi hj
    obtain ⟨l, hl⟩ := hsimple i j hj
    have hχl : χ (t l) = 1 := by rw [← hl, map_mul, hi, hj, mul_one]
    fin_cases l
    · exact Or.inl (hl.trans h0)
    · exact absurd hχl h1ne
    · exact absurd (h2e ▸ hχl) h1ne
    · exact Or.inr (Or.inl hl)
    · exact absurd (h4e ▸ hχl) h1ne
    · exact Or.inr (Or.inr hl)
  have u3 := hunit 3 h3
  have u5 := hunit 5 h5
  have n30 : t 3 ≠ 1 := fun h => absurd (hinj (h.trans h0.symm)) (by decide)
  have n50 : t 5 ≠ 1 := fun h => absurd (hinj (h.trans h0.symm)) (by decide)
  have n35 : t 3 ≠ t 5 := fun h => absurd (hinj h) (by decide)
  have hac : t 3 * t 5 = 1 ∨ t 3 * t 3 ≠ t 5 := by
    rcases hcl 3 5 h3 h5 with hac | hac | hac
    · exact Or.inl hac
    · exact absurd (u3.mul_left_cancel (hac.trans (mul_one _).symm)) n50
    · exact absurd (u5.mul_right_cancel (hac.trans (one_mul _).symm)) n30
  rcases hcl 3 3 h3 h3 with haa | haa | haa
  · rcases hcl 3 5 h3 h5 with hac | hac | hac
    · exact absurd (u3.mul_left_cancel (hac.trans haa.symm)).symm n35
    · exact absurd (u3.mul_left_cancel (hac.trans (mul_one _).symm)) n50
    · exact absurd (u5.mul_right_cancel (hac.trans (one_mul _).symm)) n30
  · exact absurd (u3.mul_left_cancel (haa.trans (mul_one _).symm)) n30
  · exact ⟨haa, hac.resolve_right fun h => h haa⟩


/-- The product `t 1 * t 3` is one of `t 1`, `t 2`, `t 4`. -/
theorem mul_three_mem (t : Fin 6 → K) (χ : K →+* ℝ) (h0 : t 0 = 1)
    (hχ : χ (t 3) = 1 ∧ χ (t 5) = 1 ∧ χ (t 1) ≠ 1 ∧ χ (t 2) = χ (t 1) ∧ χ (t 4) = χ (t 1))
    (hsimple : ∀ i j, χ (t j) = 1 → ∃ l, t i * t j = t l) :
    t 1 * t 3 = t 1 ∨ t 1 * t 3 = t 2 ∨ t 1 * t 3 = t 4 := by
  obtain ⟨hx3, hx5, h1ne, -, -⟩ := hχ
  obtain ⟨l, hl⟩ := hsimple 1 3 hx3
  have hχl : χ (t l) = χ (t 1) := by rw [← hl, map_mul, hx3, mul_one]
  fin_cases l
  · exact absurd (by rw [← hχl]; exact (congrArg χ h0).trans (map_one χ)) h1ne
  · exact Or.inl hl
  · exact Or.inr (Or.inl hl)
  · exact absurd (hχl.symm.trans hx3) h1ne
  · exact Or.inr (Or.inr hl)
  · exact absurd (hχl.symm.trans hx5) h1ne

/-- **The Haagerup fusion rules from the multiplication table.** Let `t 0 = 1, …, t 5` be
linearly independent elements of a ring with a homomorphism `χ` to the reals that is at least
`1` on them. Suppose that right multiplication by `t 1` is given by the table
`t 1 * t 1 = t 0 + t 1 + t 2 + t 4`, `t 2 * t 1 = t 1 + t 2 + t 3 + t 4`, `t 3 * t 1 = t 2`,
`t 4 * t 1 = t 1 + t 2 + t 4 + t 5`, `t 5 * t 1 = t 4`, that the `t i` with `χ (t i) = 1` are
units whose products with the `t j` are again among the `t l`, and that `g * t 3 = g` for
`g = 1 + t 1` as soon as `t 3` commutes with `g`. Then, with `a = t 3` and `r = t 1`:
`a ^ 3 = 1`, `r * a = a ^ 2 * r`, `r ^ 2 = 1 + (1 + a + a ^ 2) * r`, and the six elements are
`1, r, a * r, a, a ^ 2 * r, a ^ 2`. -/
theorem rules (t : Fin 6 → K) (χ : K →+* ℝ) (hli : LinearIndependent ℤ t) (h0 : t 0 = 1)
    (hpos : ∀ i, 1 ≤ χ (t i))
    (h1 : t 1 * t 1 = t 0 + t 1 + t 2 + t 4)
    (h2 : t 2 * t 1 = t 1 + t 2 + t 3 + t 4)
    (h3 : t 3 * t 1 = t 2)
    (h4 : t 4 * t 1 = t 1 + t 2 + t 4 + t 5)
    (h5 : t 5 * t 1 = t 4)
    (hunit : ∀ i, χ (t i) = 1 → IsUnit (t i))
    (hsimple : ∀ i j, χ (t j) = 1 → ∃ l, t i * t j = t l)
    (hcomm : χ (t 3) = 1 → t 3 * (1 + t 1) = (1 + t 1) * t 3 → (1 + t 1) * t 3 = 1 + t 1) :
    t 3 ^ 3 = 1 ∧ t 3 ≠ 1 ∧ t 1 * t 3 = t 3 ^ 2 * t 1 ∧
      t 1 ^ 2 = 1 + (1 + t 3 + t 3 ^ 2) * t 1 ∧ t 3 * t 1 ≠ t 1 ∧
      t 2 = t 3 * t 1 ∧ t 4 = t 3 ^ 2 * t 1 ∧ t 5 = t 3 ^ 2 := by
  have hinj := hli.injective
  have hχ := dim_eq_one t χ h0 hpos h1 h2 h3 h4 h5
  obtain ⟨haa, hac⟩ := units_rules t χ hinj h0 hχ hunit hsimple
  have hra : t 1 * t 3 = t 4 := by
    rcases mul_three_mem t χ h0 hχ hsimple with hl | hl | hl
    · exfalso
      have t2a : t 2 * t 3 = t 2 := by rw [← h3, mul_assoc, hl]
      have t4a : t 4 * t 3 = t 4 := by rw [← h5, mul_assoc, hl]
      have key : t 1 * t 1 * t 3 = t 1 * t 1 := by rw [mul_assoc, hl]
      rw [h1, h0, add_mul, add_mul, add_mul, one_mul, hl, t2a, t4a] at key
      have h31 : t 3 = 1 := add_right_cancel (add_right_cancel (add_right_cancel key))
      exact absurd (hinj (h31.trans h0.symm)) (by decide)
    · exfalso
      have hc : t 3 * (1 + t 1) = (1 + t 1) * t 3 := by
        rw [mul_add, mul_one, add_mul, one_mul, h3, hl]
      have h := hcomm hχ.1 hc
      rw [add_mul, one_mul, hl, ← h0] at h
      have hz : ∑ l, (![-1, -1, 1, 1, 0, 0] : Fin 6 → ℤ) l • t l = 0 := by
        rw [Fin.sum_univ_six]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_smul, one_smul,
          zero_smul, add_zero]
        calc -t 0 + -t 1 + t 2 + t 3 = t 3 + t 2 - (t 0 + t 1) := by abel
          _ = 0 := by rw [h, sub_self]
      have := Fintype.linearIndependent_iff.mp hli _ hz 3
      simp at this
    · exact hl
  have hca : t 5 * t 3 = 1 := by rw [← haa, mul_assoc, haa, hac]
  have hsq : t 3 ^ 2 = t 5 := by rw [pow_two, haa]
  refine ⟨?_, fun h => absurd (hinj (h.trans h0.symm)) (by decide), ?_, ?_, ?_, h3.symm, ?_,
    hsq.symm⟩
  · rw [pow_succ, hsq, hca]
  · rw [hra, hsq, h5]
  · rw [pow_two, h1, h0, hsq, add_mul, add_mul, one_mul, h3, h5]
    abel
  · rw [h3]
    exact fun h => absurd (hinj h) (by decide)
  · rw [hsq, h5]


/-- The numbers of common odd neighbours of the even vertices `0, 2, 4, 6, 7, 9` of the first
graph of the Haagerup pair, the tree with the three arms `3 - 2 - 1 - 0`, `3 - 4 - 5 - 6` and
`3 - 7 - 8 - 9`. -/
def gram : Matrix (Fin 6) (Fin 6) ℕ :=
  !![1, 1, 0, 0, 0, 0;
     1, 2, 1, 0, 1, 0;
     0, 1, 2, 1, 1, 0;
     0, 0, 1, 1, 0, 0;
     0, 1, 1, 0, 2, 1;
     0, 0, 0, 0, 1, 1]

/-- If right multiplication by `g` on `t 0 = 1, …, t 5` has the matrix `gram`, then
`g = 1 + t 1` and right multiplication by `t 1` is given by the table of
`HaagerupTable.rules`. -/
theorem table_of_gram (t : Fin 6 → K) (g : K) (h0 : t 0 = 1)
    (hg : ∀ i, t i * g = ∑ j, gram i j • t j) :
    g = 1 + t 1 ∧ t 1 * t 1 = t 0 + t 1 + t 2 + t 4 ∧ t 2 * t 1 = t 1 + t 2 + t 3 + t 4 ∧
      t 3 * t 1 = t 2 ∧ t 4 * t 1 = t 1 + t 2 + t 4 + t 5 ∧ t 5 * t 1 = t 4 := by
  have hg1 : g = 1 + t 1 := by
    have h := hg 0
    rw [h0, one_mul, Fin.sum_univ_six] at h
    simpa [gram, h0] using h
  have key : ∀ i, t i * t 1 = ∑ j, gram i j • t j - t i := fun i => by
    rw [← hg i, hg1, mul_add, mul_one, add_sub_cancel_left]
  refine ⟨hg1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [key 1, Fin.sum_univ_six]
    simp [gram, two_mul]
    abel
  · rw [key 2, Fin.sum_univ_six]
    simp [gram, two_mul]
    abel
  · rw [key 3, Fin.sum_univ_six]
    simp [gram]
  · rw [key 4, Fin.sum_univ_six]
    simp [gram, two_mul]
    abel
  · rw [key 5, Fin.sum_univ_six]
    simp [gram]


/-- **The Haagerup fusion rules from the graph.** Let `t 0 = 1, …, t 5` be linearly independent
elements of a ring with a homomorphism `χ` to the reals that is at least `1` on them, and let
`g` be an element such that right multiplication by `g` has the matrix `gram` on the `t i`.
Suppose that the `t i` with `χ (t i) = 1` are units whose products with the `t j` are again
among the `t l`, and that `g * t 3 = g` as soon as `t 3` commutes with `g`. Then, with
`a = t 3` and `r = t 1`: `a ^ 3 = 1`, `r * a = a ^ 2 * r`, `r ^ 2 = 1 + (1 + a + a ^ 2) * r`, and
the six elements are `1, r, a * r, a, a ^ 2 * r, a ^ 2`. -/
theorem rules_of_gram (t : Fin 6 → K) (g : K) (χ : K →+* ℝ) (hli : LinearIndependent ℤ t)
    (h0 : t 0 = 1) (hpos : ∀ i, 1 ≤ χ (t i)) (hg : ∀ i, t i * g = ∑ j, gram i j • t j)
    (hunit : ∀ i, χ (t i) = 1 → IsUnit (t i))
    (hsimple : ∀ i j, χ (t j) = 1 → ∃ l, t i * t j = t l)
    (hcomm : χ (t 3) = 1 → t 3 * g = g * t 3 → g * t 3 = g) :
    t 3 ^ 3 = 1 ∧ t 3 ≠ 1 ∧ t 1 * t 3 = t 3 ^ 2 * t 1 ∧
      t 1 ^ 2 = 1 + (1 + t 3 + t 3 ^ 2) * t 1 ∧ t 3 * t 1 ≠ t 1 ∧
      t 2 = t 3 * t 1 ∧ t 4 = t 3 ^ 2 * t 1 ∧ t 5 = t 3 ^ 2 := by
  obtain ⟨hg1, h1, h2, h3, h4, h5⟩ := table_of_gram t g h0 hg
  exact rules t χ hli h0 hpos h1 h2 h3 h4 h5 hunit hsimple (hg1 ▸ hcomm)

end HaagerupTable

end TensorCat
