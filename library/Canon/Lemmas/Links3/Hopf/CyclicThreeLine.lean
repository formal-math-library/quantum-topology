import Canon.Lemmas.Hopf.CyclicThreeStar
import Canon.Lemmas.QuantumGroup.QuantumDModule.CyclicThreeCompletion

/-!
# The line of a character of the group of order three

The group algebra of `ℤ/3` with the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` is a ribbon Hopf *-algebra.
On the line of the character `g ↦ ζ` the adjoint of an element acts as the conjugate of its scalar,
and the ribbon element acts as `ζ²`.
-/

namespace Published3.CyclicThreeLine

open Hopf Hopf.CyclicThree Hopf.RibbonCompletion.CyclicThree

attribute [local instance] starRing

variable {ζ : ℂ} (hζ : ζ ^ 2 + ζ + 1 = 0)

/-- The value of the character at `a*` is the conjugate of its value at `a`. -/
theorem lift_character_star (hs : star ζ = ζ ^ 2)
    (a : MonoidAlgebra ℂ (Multiplicative (ZMod 3))) :
    MonoidAlgebra.lift ℂ ℂ _ (character hζ) (star a) =
      starRingEnd ℂ (MonoidAlgebra.lift ℂ ℂ _ (character hζ) a) := by
  have h3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [star_add, map_add, hx, hy, map_add, map_add]
  | single g c =>
    rw [star_single, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single, smul_eq_mul, smul_eq_mul,
      map_mul, ← starRingEnd_apply]
    congr 1
    have h1 : starRingEnd ℂ (character hζ g) * character hζ g = 1 := by
      change starRingEnd ℂ (ζ ^ _) * ζ ^ _ = 1
      rw [map_pow, ← mul_pow, starRingEnd_apply, hs, ← pow_succ, h3, one_pow]
    have h2 : character hζ g⁻¹ * character hζ g = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one]
    exact (eq_inv_of_mul_eq_one_left h2).trans (eq_inv_of_mul_eq_one_left h1).symm

/-- The value of the character at the ribbon element is `ζ²`. -/
theorem lift_character_drinfeldElement [Invertible (3 : ℂ)] :
    MonoidAlgebra.lift ℂ ℂ _ (character hζ) (drinfeldElement ℂ (rMatrix ℂ ζ (gen ℂ))) = ζ ^ 2 := by
  rw [drinfeldElement_rMatrix ζ (isGroupLikeElem_gen ℂ) (gen_pow_three ℂ)]
  simp only [map_smul, map_add, map_one, (lift_character_gen hζ).1, (lift_character_gen hζ).2,
    smul_eq_mul, invOf_eq_inv]
  linear_combination (ζ + 1) / 3 * hζ

end Published3.CyclicThreeLine
