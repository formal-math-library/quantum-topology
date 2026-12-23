/-
Base change of a quadratic algebra with its coordinate trace.
-/
import Canon.Lemmas.Frobenius.RankTwoUniversal
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Base change of quadratic algebras

Extending the scalars of `U[ω]/(ω² - b ω - a)` along `U → R` gives `R[ω]/(ω² - b ω - a)`, and the
coefficient of `ω` extends to the coefficient of `ω`.

## Main results

* `RankTwoFrobenius.exists_baseChangeEquiv`: the isomorphism with its action on elementary
  tensors and on the coefficient of `ω`.
* `RankTwoFrobenius.exists_baseChange_twist`: universality in the form of a base change of the
  quadratic algebra over two generators followed by a twist.
-/

open scoped TensorProduct

namespace RankTwoFrobenius

variable {U R : Type*} [CommRing U] [CommRing R] [Algebra U R]

/-- Extending the scalars of a quadratic algebra gives the quadratic algebra of the images of its
parameters, and the coefficient of `ω` extends to the coefficient of `ω`. -/
theorem exists_baseChangeEquiv (a b : U) :
    ∃ e : R ⊗[U] QuadraticAlgebra U a b ≃ₐ[R]
        QuadraticAlgebra R (algebraMap U R a) (algebraMap U R b),
      (∀ r z, e (r ⊗ₜ z) = ⟨r * algebraMap U R z.re, r * algebraMap U R z.im⟩) ∧
        ∀ x, (e x).im = TensorProduct.AlgebraTensorModule.rid U R R
          ((QuadraticAlgebra.imₗ (R := U) (a := a) (b := b)).baseChange R x) := by
  let g : QuadraticAlgebra U a b →ₐ[U] QuadraticAlgebra R (algebraMap U R a) (algebraMap U R b) :=
    QuadraticAlgebra.lift ⟨⟨0, 1⟩, by
      refine QuadraticAlgebra.ext ?_ ?_ <;>
        simp [Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]⟩
  let f : R ⊗[U] QuadraticAlgebra U a b →ₐ[R]
      QuadraticAlgebra R (algebraMap U R a) (algebraMap U R b) :=
    Algebra.TensorProduct.lift (Algebra.ofId R _) g fun _ _ => Commute.all _ _
  have hg : ∀ z, g z = ⟨algebraMap U R z.re, algebraMap U R z.im⟩ := fun z => by
    refine QuadraticAlgebra.ext ?_ ?_ <;>
      simp [g, QuadraticAlgebra.lift, Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one]
  have hf : ∀ r z, f (r ⊗ₜ z) = ⟨r * algebraMap U R z.re, r * algebraMap U R z.im⟩ := fun r z => by
    simp only [f, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, hg]
    refine QuadraticAlgebra.ext ?_ ?_ <;> simp
  let inv : QuadraticAlgebra R (algebraMap U R a) (algebraMap U R b) →
      R ⊗[U] QuadraticAlgebra U a b := fun z => z.re ⊗ₜ 1 + z.im ⊗ₜ ⟨0, 1⟩
  have left : ∀ x, inv (f x) = x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp [inv, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]
    | tmul r z =>
      have hz : z = z.re • (1 : QuadraticAlgebra U a b) + z.im • ⟨0, 1⟩ := by
        refine QuadraticAlgebra.ext ?_ ?_ <;>
          simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      conv_rhs => rw [hz, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      simp only [inv, hf, Algebra.smul_def]
      rw [mul_comm r, mul_comm r]
    | add x y hx hy =>
      conv_rhs => rw [← hx, ← hy]
      simp only [inv, map_add, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        TensorProduct.add_tmul]
      abel
  have right : ∀ z, f (inv z) = z := fun z => by
    simp only [inv, map_add, hf]
    refine QuadraticAlgebra.ext ?_ ?_ <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  refine ⟨AlgEquiv.ofBijective f ⟨Function.LeftInverse.injective left,
    Function.RightInverse.surjective right⟩, hf, fun x => ?_⟩
  show (f x).im = _
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r z => simp [hf, Algebra.smul_def, mul_comm]
  | add x y hx hy => simp only [map_add, QuadraticAlgebra.im_add, hx, hy]

/-- **Universality in rank two, base change form.**  For generators `h`, `t` of `U` through which
every pair of elements of a ring factors, a nondegenerate functional on a free algebra of rank two
is the base change of the coefficient of `ω`, twisted by a unit. -/
theorem exists_baseChange_twist {U : Type*} [CommRing U] (h t : U) {R A : Type*} [CommRing R]
    [CommRing A] [Algebra R A]
    (hU : ∀ h' t' : R, ∃ ψ : U →+* R, ψ h = h' ∧ ψ t = t')
    (hrank : Nonempty (Module.Basis (Fin 2) R A)) (ε : A →ₗ[R] R)
    (hε : Function.Bijective fun a : A => ε ∘ₗ LinearMap.mulLeft R a) :
    ∃ ψ : U →+* R, letI := ψ.toAlgebra
      ∃ φ : R ⊗[U] QuadraticAlgebra U t h ≃ₐ[R] A, ∃ y : Aˣ, ∀ a,
        ε a = TensorProduct.AlgebraTensorModule.rid U R R
          ((QuadraticAlgebra.imₗ (R := U) (a := t) (b := h)).baseChange R (φ.symm (y * a))) := by
  obtain ⟨h', t', e, y, hy⟩ := exists_algEquiv_twist hrank ε hε
  obtain ⟨ψ, rfl, rfl⟩ := hU h' t'
  let := ψ.toAlgebra
  obtain ⟨b, -, hb⟩ := exists_baseChangeEquiv (U := U) (R := R) t h
  refine ⟨ψ, b.trans e, y, fun a => ?_⟩
  rw [hy, ← hb]
  simp only [AlgEquiv.symm_trans_apply, AlgEquiv.apply_symm_apply]

end RankTwoFrobenius
