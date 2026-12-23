import Canon.Lemmas.Links2.LocalCoefficients.CapBoundary
import Canon.Lemmas.Links2.LocalCoefficients.ConstantCone

/-!
# Cap products with constant coefficients

The tensor product of two constant systems is constant, and the cap product of a singular simplex
with a constant function multiplies the coefficient with its value.
-/

universe u v w w'

open scoped TensorProduct

namespace Published2.LocalCoefficients.Constant

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (A : ModuleCat.{w} R)
  (B : ModuleCat.{w'} R) {n : ℕ}

/-- The tensor product of two constant systems is constant. -/
theorem tensor_constant :
    tensor (constant X A) (constant X B) = constant X (ModuleCat.of R (A ⊗[R] B)) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => ModuleCat.hom_ext TensorProduct.map_id

open scoped Classical in
/-- A singular simplex with a coefficient in the tensor product of two constant systems. -/
noncomputable def tensorSingle (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    A ⊗[R] B →ₗ[R] Chain (tensor (constant X A) (constant X B)) n :=
  DFinsupp.lsingle (M := fun _ => A ⊗[R] B) σ

/-- The cap product of a singular simplex with a constant function. -/
theorem cap_const (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (a : A) (b : B) :
    cap (constant X A) (constant X B) (add_zero n) (fun _ => a : C(stdSimplex ℝ (Fin 1), X) → A)
      (single B σ b) = tensorSingle A B σ (a ⊗ₜ[R] b) :=
  (cap_single (constant X A) (constant X B) (add_zero n) _ σ b).trans
    (congrArg (fun f => tensorSingle A B (σ.comp f) (a ⊗ₜ[R] b)) (simplexMap_id n))

end Published2.LocalCoefficients.Constant
