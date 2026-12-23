import Canon.Lemmas.TensorCat.VecG.GaussSum
import Canon.Lemmas.WRT.OhtsukiCongruence.GaussSum

/-!
# The Gauss sum of a category and the classical one

For an odd prime `p` and a primitive `p`-th root of unity `ξ` the graded vector spaces of `ℤ/p` with
the twists `ξ ^ (x * x)` are a pre-modular category. Its Gauss sum is Mathlib's Gauss sum of the
quadratic character and the additive character of `ξ`.

## Main results

* `FurtherNotions.gaussSum_twist_cyclic`: that comparison.
-/

open OhtsukiGauss TensorCat groupCohomology

namespace FurtherNotions

variable {p : ℕ} [Fact p.Prime] {ξ : ℂˣ}

/-- The Gauss sum of the graded vector spaces of `ℤ/p` is the classical quadratic Gauss sum. -/
theorem gaussSum_twist_cyclic (hξ : IsPrimitiveRoot (ξ : ℂ) p) (hp : p ≠ 2)
    (h₁ : ξ ^ (2 * p) = 1) (h₂ : ξ ^ (p * p) = 1) :
    TensorCat.gaussSum ℂ (VecG.twist (mulAbelianCocycles₃.cyclic ξ h₁ h₂)) 1 =
      _root_.gaussSum (legendre p) (character hξ) := by
  have h := sum_addChar_sq hξ hp (one_ne_zero : (1 : ZMod p) ≠ 0)
  rw [map_one, one_mul] at h
  rw [VecG.gaussSum_twist, ← h]
  refine Fintype.sum_equiv Multiplicative.toAdd _ _ fun x => ?_
  have hx : ((ξ ^ (x.toAdd.val * x.toAdd.val) : ℂˣ) : ℂ) = (ξ : ℂ) ^ (x.toAdd ^ 2).val := by
    rw [Units.val_pow_eq_pow_val, sq, ZMod.val_mul]
    exact pow_eq_pow_mod _ hξ.pow_eq_one
  rw [one_mul, character_apply, ← hx]
  exact zpow_one _

end FurtherNotions
