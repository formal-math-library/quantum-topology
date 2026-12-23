/-
The value of a word under affine maps and the Fox Jacobian matrix.
-/
import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Lemmas.Manifold3.SeifertIsotopy.PairRelator
import Canon.Published3.Alexander.FoxJacobian
import Mathlib.Data.Matrix.Mul

/-!
# Words acting by affine maps and the Fox Jacobian matrix

A letter `i` of weight `w i` acts on a commutative ring by `x ↦ t ^ w i * x + v i`.  The value at
`0` of the action of a word is linear in `v`; its coefficients are the Fox derivatives of the word,
with every letter `i` sent to `t ^ w i`.

## Main results

* `Published3.Links.FoxValue.foxValue_eq`
-/

open Manifold3.SeifertIsotopy
open scoped Matrix

namespace Published3.Links.FoxValue

/-- **The value at `0`** of a word that acts by affine maps is the product of its row of Fox
derivatives with the vector of the translations of the letters. -/
theorem foxValue_eq {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (t : Rˣ) (w : ι → ℤ)
    (v : ι → R) (g : FreeGroup ι) :
    foxValue t w v g =
      (foxJacobian ((Units.coeHom R).comp (FreeGroup.lift fun i => t ^ w i)) (fun _ : Unit => g) *ᵥ
        v) () := by
  set φ := (Units.coeHom R).comp (FreeGroup.lift fun i => t ^ w i)
  have hφ (g : FreeGroup ι) : φ g = ((t ^ (wordWeight w g).toAdd : Rˣ) : R) := by
    have h : FreeGroup.lift (fun i => t ^ w i) = (zpowersHom Rˣ t).comp (wordWeight w) :=
      FreeGroup.ext_hom _ _ fun i => by simp
    exact congrArg Units.val (DFunLike.congr_fun h g)
  have hrow (g : FreeGroup ι) : (foxJacobian φ (fun _ : Unit => g) *ᵥ v) () =
      ∑ j, MonoidAlgebra.lift ℤ R _ φ (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ _ g)) * v j :=
    rfl
  have hone : (foxJacobian φ (fun _ : Unit => 1) *ᵥ v) () = 0 := by
    rw [hrow]
    exact Finset.sum_eq_zero fun j _ => by
      rw [map_one, FreeGroup.foxDerivative_one, map_zero, zero_mul]
  have hmul (g h : FreeGroup ι) : (foxJacobian φ (fun _ : Unit => g * h) *ᵥ v) () =
      (foxJacobian φ (fun _ : Unit => g) *ᵥ v) () +
        φ g * (foxJacobian φ (fun _ : Unit => h) *ᵥ v) () := by
    rw [hrow, hrow, hrow, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [FreeGroup.foxDerivative_of_mul, map_add, map_mul, MonoidAlgebra.lift_of, add_mul, mul_assoc]
  induction g using FreeGroup.induction_on with
  | C1 => rw [foxValue_one, hone]
  | of i =>
    rw [hrow, foxValue_of, Finset.sum_eq_single i]
    · simp [FreeGroup.foxDerivative_of_of, -MonoidAlgebra.of_apply]
    · intro j _ hj
      simp [FreeGroup.foxDerivative_of_of, hj.symm, -MonoidAlgebra.of_apply]
    · simp
  | inv_of i ih =>
    have h := hmul (FreeGroup.of i)⁻¹ (FreeGroup.of i)
    rw [inv_mul_cancel, hone, ← ih, hφ, map_inv, toAdd_inv, zpow_neg] at h
    rw [foxValue_inv, eq_neg_of_add_eq_zero_left h.symm]
  | mul g h hg hh => rw [foxValue_mul, hmul, hg, hh, hφ]

end Published3.Links.FoxValue
