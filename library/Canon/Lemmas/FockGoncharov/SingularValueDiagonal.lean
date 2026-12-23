import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Singular values of a diagonal matrix

The singular values of a real diagonal matrix are the absolute values of its entries in decreasing
order.

## Main statements

* `FockGoncharov.singularValues_toEuclideanLin_diagonal`: that value.
-/

namespace FockGoncharov

open Matrix Polynomial

variable {m : ℕ}

/-- If `|d ∘ e|` is antitone for a permutation `e`, the `i`-th singular value of `diag d` is
`|d (e i)|`. -/
theorem singularValues_toEuclideanLin_diagonal (d : Fin m → ℝ) (e : Equiv.Perm (Fin m))
    (h : Antitone fun i => |d (e i)|) (i : Fin m) :
    (toEuclideanLin (diagonal d)).singularValues i = |d (e i)| := by
  set T := toEuclideanLin (diagonal d)
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := by simp
  have hT := T.isSymmetric_adjoint_comp_self
  have hcomp : LinearMap.adjoint T ∘ₗ T = toEuclideanLin (diagonal fun j => d j ^ 2) := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]
    ext v j
    simp [T, toLpLin_apply, mulVec_diagonal, sq, mul_assoc]
  have hchar : (LinearMap.adjoint T ∘ₗ T).charpoly = ∏ j, (X - C (d j ^ 2)) := by
    rw [hcomp, toEuclideanLin, toLpLin_eq_toLin, charpoly_toLin, charpoly_diagonal]
  have hroots : ((LinearMap.adjoint T ∘ₗ T).charpoly.roots.map RCLike.re).sort (· ≥ ·) =
      List.ofFn fun j => d (e j) ^ 2 := by
    rw [hchar, ← Equiv.prod_comp e, roots_prod _ _
      (Finset.prod_ne_zero_iff.2 fun j _ => X_sub_C_ne_zero _)]
    simp only [roots_X_sub_C, Multiset.bind_singleton, Fin.univ_val_map, Multiset.map_coe,
      List.map_ofFn, Multiset.coe_sort, Function.comp_def, RCLike.re_to_real]
    convert List.mergeSort_of_pairwise ?_ using 1
    simp only [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    refine Antitone.sortedGE_ofFn fun a b hab => ?_
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h hab) 2
  have hev : hT.eigenvalues hn = fun j => d (e j) ^ 2 := by
    rw [← List.ofFn_inj, ← hT.sort_roots_charpoly_eq_eigenvalues hn, hroots]
  rw [T.singularValues_fin hn i, hev, Real.sqrt_sq_eq_abs]

end FockGoncharov
