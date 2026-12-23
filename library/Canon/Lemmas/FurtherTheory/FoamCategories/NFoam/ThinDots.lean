/-
Dots beside a thick edge.
-/
import Canon.Lemmas.FurtherTheory.Foam.SymmetricDecorations
import Canon.Lemmas.FoamCategories.PresentedCoarser

/-!
# Dots on a thin edge beside a thick one

* `FurtherTheory.foamEq_dot_migration`: dot migration of any symmetric function in `nFoam`.
* `FurtherTheory.sum_dots_split`: where an edge `a + 1` splits into `a` and `1`, the dot of the thin
  edge is a root of the polynomial with the elementary symmetric functions of the thick edge as
  coefficients.
-/

universe u

open PresentedBicategory MvPolynomial TensorProduct

namespace FurtherTheory

open FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} (a : ℕ)

/-- The elementary symmetric functions vanish outside `0, …, a`. -/
theorem elemSymm_eq_zero {z : ℤ} (h : z < 0 ∨ a < z) : elemSymm k a z = 0 := by
  rw [elemSymm, if_neg (by omega), dif_neg (by omega)]

/-- An elementary symmetric function of `a + 1` variables, the last one split off. -/
theorem splitSymmetric_elemSymm (z : ℤ) :
    splitSymmetric k a 1 (elemSymm k (a + 1) z) =
      elemSymm k a z ⊗ₜ 1 + elemSymm k a (z - 1) ⊗ₜ X 0 := by
  have h₀ : elemSymm k 1 0 = 1 := if_pos rfl
  have h₁ : elemSymm k 1 1 = X 0 := rfl
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · simp [elemSymm_eq_zero, hz, show z - 1 < 0 by omega]
  · simp [elemSymm, Algebra.TensorProduct.one_def]
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, z = j + 1 := ⟨(z - 1).toNat, by omega⟩
  rcases lt_or_ge a j with hj | hj
  · rw [elemSymm_eq_zero (a + 1) (.inr (by push_cast; omega)), elemSymm_eq_zero a (.inr (by omega)),
      elemSymm_eq_zero a (.inr (by omega))]
    simp
  · have e : elemSymm k (a + 1) ((j : ℤ) + 1) = X ⟨j, by omega⟩ := by
      rw [elemSymm, if_neg (by omega), dif_pos ⟨by omega, by push_cast; omega⟩]
      congr 1
    rw [e, splitSymmetric, aeval_X, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_eq_zero fun i hi => ?_, zero_add]
    · simp only [Nat.cast_add, Nat.cast_one, sub_self, add_sub_cancel_left, h₀, h₁]
      rw [add_sub_cancel_right, add_comm]
    · have : i < j := Finset.mem_range.1 hi
      rw [elemSymm_eq_zero 1 (.inr (show ((1 : ℕ) : ℤ) < (j : ℤ) + 1 - i by omega)), tmul_zero]

variable (L R : List ℕ)

/-- Dot migration in `nFoam`. -/
theorem foamEq_dot_migration (b : ℕ) (P : MvPolynomial (Fin (a + b)) k) :
    FoamEq k n (some (eraseZeros (L ++ [a + b] ++ R))) (splitWord L a b) (splitWord L a b)
      (whisk k (splitWord L a b) [] (facetDecor k L (a + b) R P))
      (whisk k [] (splitWord L a b) (pairDecor L R a b (splitSymmetric k a b P))) :=
  ideal_le_of_rel_subset (fun _ _ _ _ h => .inl (.inl (.inr (.inl (.inl h))))) _ _ _
    (SModEq.sub_mem.1 (dot_migration_split (k := k) (n := n) L R a b P))

/-- **The dot of a thin edge satisfies the polynomial of the thick edge it splits off from.** -/
theorem sum_dots_split :
    FoamEq k n (some (eraseZeros (L ++ [a + 1] ++ R))) (splitWord L a 1) (splitWord L a 1)
      (∑ d ∈ Finset.range (a + 2), (-1 : k) ^ d •
        (whisk k (splitWord L a 1) [] (facetDecor k L (a + 1) R (elemSymm k (a + 1) (a + 1 - d))) *
          whisk k [] (splitWord L a 1) (pieceCell k (L ++ [a]) (.dot 1 0) R ^ d))) 0 := by
  let x : FoamCell k := pieceCell k (L ++ [a]) (.dot 1 0) R
  let F (d : ℕ) : FoamCell k := facetDecor k L a (1 :: R) (elemSymm k a (a + 1 - d)) * x ^ d
  have hx (d : ℕ) : whisk k [] (splitWord L a 1) (x ^ d) ∈
      foamCells k n (some (eraseZeros (L ++ [a + 1] ++ R))) (splitWord L a 1) (splitWord L a 1) :=
    whisk_mem _ _ (pow_mem_cells (by
      simpa [x] using pieceCell_dot_mem (k := k) (n := n) (L ++ [a]) 1 0 R) d)
      (wordAct_splitWord L a 1 R) (by simp) (by simp)
  have e (d : ℕ) : FoamEq k n (some (eraseZeros (L ++ [a + 1] ++ R))) (splitWord L a 1)
      (splitWord L a 1)
      (whisk k (splitWord L a 1) [] (facetDecor k L (a + 1) R (elemSymm k (a + 1) (a + 1 - d))) *
          whisk k [] (splitWord L a 1) (x ^ d))
      (whisk k [] (splitWord L a 1) (F d + F (d + 1))) := by
    refine ((foamEq_dot_migration a L R 1 _).mul_right (hx d)).trans (.of_eq ?_)
    rw [← map_mul, splitSymmetric_elemSymm]
    have h1 : facetDecor k (L ++ [a]) 1 R (X 0) = x := by simp [x, facetDecor_X]
    simp [pairDecor, F, add_mul, facetDecor_one, h1, mul_assoc, pow_succ', sub_add_eq_sub_sub]
  refine (FoamEq.sum _ fun d _ => (e d).smul _).trans (.of_eq ?_)
  simp only [← map_smul, ← map_sum]
  have h : ∑ d ∈ Finset.range (a + 2), (-1 : k) ^ d • (F d + F (d + 1)) = 0 := by
    have t (N : ℕ) : ∑ d ∈ Finset.range N, (-1 : k) ^ d • (F d + F (d + 1)) =
        F 0 - (-1 : k) ^ N • F N := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, pow_succ, mul_neg_one, neg_smul, smul_add]
        abel
    have h₀ : F 0 = 0 := by simp [F, elemSymm_eq_zero, facetDecor]
    have h₂ : F (a + 2) = 0 := by
      simp only [F]
      rw [elemSymm_eq_zero a (.inl (by push_cast; omega))]
      simp [facetDecor]
    rw [t, h₀, h₂, smul_zero, sub_zero]
  rw [h, map_zero]

end FurtherTheory
