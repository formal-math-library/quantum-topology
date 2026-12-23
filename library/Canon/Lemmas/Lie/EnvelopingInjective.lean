import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# A module inside its symmetric algebra, a matrix Lie algebra inside its enveloping algebra

The canonical map from a module to its symmetric algebra is injective, and so is the canonical map
from a Lie algebra to its universal enveloping algebra as soon as the Lie algebra embeds into an
associative algebra, for example for a Lie algebra of matrices.  The file also records the standard
`sl₂`-triples of elementary matrices in `sl n R`.

## Main results

* `SymmetricAlgebra.ι_injective`: `M → S(M)` is injective.
* `UniversalEnvelopingAlgebra.ι_injective_of_lieHom`: `L → U(L)` is injective when `L` has an
  injective Lie algebra homomorphism to an associative algebra.
* `UniversalEnvelopingAlgebra.ι_injective_of_lieSubalgebra`: the case of a Lie subalgebra of an
  associative algebra.
* `LieAlgebra.SpecialLinear.isSl2Triple`: `(E_ii - E_jj, E_ij, E_ji)` is an `sl₂`-triple.
-/

namespace SymmetricAlgebra

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The canonical map from a module to its symmetric algebra is injective. -/
theorem ι_injective : Function.Injective (ι R M) := by
  let _ : Module Rᵐᵒᵖ M := Module.compHom _ ((RingHom.id R).fromOpposite mul_comm)
  have _ : IsCentralScalar R M := ⟨fun r m => rfl⟩
  have h : Function.LeftInverse
      ((TrivSqZeroExt.sndHom R M).comp (lift (TrivSqZeroExt.inrHom R M)).toLinearMap) (ι R M) :=
    fun m => by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, lift_ι_apply, TrivSqZeroExt.inrHom_apply,
        TrivSqZeroExt.sndHom_apply, TrivSqZeroExt.snd_inr]
  exact h.injective

end SymmetricAlgebra

namespace UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R L A : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Ring A] [Algebra R A]

/-- A Lie algebra with an injective homomorphism to an associative algebra embeds into its
universal enveloping algebra. -/
theorem ι_injective_of_lieHom (f : L →ₗ⁅R⁆ A) (hf : Function.Injective f) :
    Function.Injective (ι R : L → UniversalEnvelopingAlgebra R L) := fun x y h =>
  hf (by rw [← lift_ι_apply R f x, ← lift_ι_apply R f y, h])

/-- A Lie subalgebra of an associative algebra embeds into its universal enveloping algebra. -/
theorem ι_injective_of_lieSubalgebra (K : LieSubalgebra R A) :
    Function.Injective (ι R : K → UniversalEnvelopingAlgebra R K) :=
  ι_injective_of_lieHom K.incl Subtype.val_injective

end UniversalEnvelopingAlgebra

namespace LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- For `i ≠ j` the elementary matrices `E_ii - E_jj`, `E_ij` and `E_ji` form an `sl₂`-triple in
`sl n R`. -/
theorem isSl2Triple [Nontrivial R] {i j : n} (hij : i ≠ j) :
    IsSl2Triple (singleSubSingle i j (1 : R)) (single i j hij 1) (single j i hij.symm 1) where
  h_ne_zero h := by
    have h' := congrArg (fun x : sl n R => x.val i i) h
    simp [hij.symm] at h'
  lie_e_f := Subtype.ext <| by
    rw [sl_bracket, val_single, val_single, val_singleSubSingle, Matrix.single_mul_single_same,
      Matrix.single_mul_single_same, mul_one]
  lie_h_e_nsmul := Subtype.ext <| by
    rw [sl_bracket, val_single, val_singleSubSingle, sub_mul, mul_sub,
      Matrix.single_mul_single_same, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm]
    simp [two_smul]
  lie_h_f_nsmul := Subtype.ext <| by
    rw [sl_bracket, val_single, val_singleSubSingle, sub_mul, mul_sub,
      Matrix.single_mul_single_same, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ hij, Matrix.single_mul_single_of_ne _ _ _ _ hij]
    simp [two_smul, sub_eq_add_neg]

end LieAlgebra.SpecialLinear
