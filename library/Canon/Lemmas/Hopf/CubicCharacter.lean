/-
Evaluations of tensors of functions on a finite group, and a bicharacter of `ℤ/3`.
-/
import Canon.Lemmas.Hopf.BicharacterRMatrix
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Field.ZMod

/-!
# Evaluation in four positions and the bicharacter `2 ^ (a b)` of `ℤ/3` in `𝔽₇`

* `Hadic.FunctionMonoid.evalPositions x y`: the value at `(x, x, y, y)` of an element of
  `(A ⊗ Aᵐᵒᵖ) ⊗ (A ⊗ Aᵐᵒᵖ)`, where `A` is the algebra of functions on `G`.
* `Hadic.FunctionMonoid.cubicChar`: the bicharacter `(a, b) ↦ 2 ^ (a b)` of `ℤ/3` in `𝔽₇`, and
  `isQuasitriangular_cubicChar`, its R-matrix.
-/

noncomputable section

namespace Hadic.FunctionMonoid

open TensorProduct MulOpposite

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra

variable {k : Type*} [CommRing k] {G : Type*}

/-- The four positions evaluated at `x` and `y`. -/
def evalPositions (x y : G) :
    ((G → k) ⊗[k] (G → k)ᵐᵒᵖ) ⊗[k] ((G → k) ⊗[k] (G → k)ᵐᵒᵖ) →ₐ[k] k :=
  let e : G → ((G → k) ⊗[k] (G → k)ᵐᵒᵖ →ₐ[k] k) := fun z : G =>
    Algebra.TensorProduct.lift (Pi.evalAlgHom k (fun _ : G => k) z)
      ((Pi.evalAlgHom k (fun _ : G => k) z).fromOpposite fun _ _ => Commute.all _ _)
      fun _ _ => Commute.all _ _
  Algebra.TensorProduct.lift (e x) (e y) fun _ _ => Commute.all _ _

theorem evalPositions_tmul (a b g g' : G → k) (x y : G) :
    evalPositions (k := k) x y ((a ⊗ₜ op g) ⊗ₜ (b ⊗ₜ op g')) = a x * g x * (b y * g' y) := by
  simp only [evalPositions, Algebra.TensorProduct.lift_tmul]
  rfl

theorem fact_prime_seven : Fact (Nat.Prime 7) := ⟨by decide⟩

attribute [local instance] fact_prime_seven

/-- The bicharacter `(a, b) ↦ 2^{ab}` of `ℤ/3` with values in `𝔽₇`. -/
abbrev cubicChar (a b : Multiplicative (ZMod 3)) : ZMod 7 :=
  2 ^ (a.toAdd * b.toAdd).val

theorem cubicChar_inv : ∀ a b : Multiplicative (ZMod 3),
    cubicChar a b * (4 : ZMod 7) ^ (a.toAdd * b.toAdd).val = 1 := by
  decide

theorem cubicChar_mul_left : ∀ a b c : Multiplicative (ZMod 3),
    cubicChar (a * b) c = cubicChar a c * cubicChar b c := by
  decide

theorem cubicChar_mul_right : ∀ a b c : Multiplicative (ZMod 3),
    cubicChar a (b * c) = cubicChar a b * cubicChar a c := by
  decide

theorem isQuasitriangular_cubicChar : HopfAlgebra.IsQuasitriangular (ofFun₂ cubicChar) :=
  isQuasitriangular_ofFun₂ cubicChar_inv cubicChar_mul_left cubicChar_mul_right

/-- The generator of `ℤ/3`. -/
abbrev gen : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1

theorem cubicChar_gen : cubicChar gen gen = 2 := by decide

end Hadic.FunctionMonoid

end
