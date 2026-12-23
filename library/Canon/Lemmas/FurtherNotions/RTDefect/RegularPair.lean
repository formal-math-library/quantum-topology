/-
Algebras as bimodules over themselves.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.Multimodule

/-!
# Algebras as bimodules over themselves

An algebra acts on itself from both sides, so it is a cyclic multimodule over itself and its
opposite: the label of a line in a wall at which nothing happens.

* `FurtherNotions.RTDefect.regularPair a`: this multimodule for the algebra of `a`.
-/

open CategoryTheory MonoidalCategory TensorCat MonObj FurtherTheory.RTDefect

universe v

namespace FurtherNotions.RTDefect

/-- The product of an algebra commutes with that of the opposite algebra. -/
theorem braidCommute_mul {B : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B] (A : B)
    [MonObj A] : BraidCommute μ[A] ((β_ A A).hom ≫ μ[A]) := by
  rw [BraidCommute, BraidedCategory.braiding_naturality_right_assoc, MonObj.mul_assoc,
    BraidedCategory.braiding_tensor_right_hom]
  simp

/-- An algebra as a cyclic multimodule over itself and its opposite. -/
noncomputable def regularPair {k : Type v} [Field k] {B : LinearRibbonCat.{v + 1, v} k} {L : Type*}
    {alg : L → Mon B.Obj} (a : L) : CyclicMultimodule B alg ![(a, 1), (a, -1)] :=
  .ofActions two_ne_zero (CyclicMultimodule.isAsymmetric_pair a a) (alg a).X
    (fun i _ h => h ▸ match i with
      | 0 => ModObj.regular (signedAlgebra B alg (a, 1)).X
      | 1 => ModObj.regular (signedAlgebra B alg (a, -1)).X)
    fun i j hij => match i, j with
      | 0, 1 => braidCommute_mul (alg a).X
      | 0, 0 | 1, 0 | 1, 1 => absurd hij (by decide)

end FurtherNotions.RTDefect
