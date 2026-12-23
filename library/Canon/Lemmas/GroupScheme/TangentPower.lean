import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# Powers of tangent vectors

The tangent vectors of an affine group scheme `N = Spec A` at its zero section are the functionals
`f : A → R` with `f (a b) = ε(a) f(b) + ε(b) f(a)`.  In characteristic `p` the `p`-th power of a
tangent vector, for the convolution product of functionals, is again a tangent vector.

* `Bialgebra.TangentPower.isTangent_pow`: the `p`-th power of a tangent vector is a tangent vector.
-/

open Coalgebra TensorProduct WithConv

noncomputable section

namespace Bialgebra.TangentPower

variable {R A : Type*} [CommRing R] [CommRing A] [Bialgebra R A]

theorem tmul_eq_one_tmul_mul (x y : R) : x ⊗ₜ[R] y = 1 ⊗ₜ (x * y) := by
  rw [← smul_eq_mul, ← TensorProduct.smul_tmul, smul_eq_mul, mul_one]

/-- Functionals on `A` as functionals of a product: `f` goes to `a ⊗ b ↦ 1 ⊗ f (a b)`, which is
multiplicative for the convolution products. -/
def convOfMul : WithConv (A →ₗ[R] R) →* WithConv (A ⊗[R] A →ₗ[R] R ⊗[R] R) where
  toFun f := toConv ((Algebra.TensorProduct.lid R R).symm.toLinearMap ∘ₗ f.ofConv ∘ₗ
    LinearMap.mul' R A)
  map_one' := by
    refine WithConv.ofConv_injective (TensorProduct.ext' fun a b => ?_)
    change (1 : R) ⊗ₜ counit (R := R) (a * b) = counit (R := R) (a ⊗ₜ[R] b) ⊗ₜ (1 : R)
    rw [tmul_eq_one_tmul_mul (counit (R := R) (a ⊗ₜ[R] b)), counit_tmul, counit_mul, smul_eq_mul,
      mul_one, mul_comm]
  map_mul' f g := by
    have h1 := LinearMap.convMul_comp_coalgHom_distrib f g (mulCoalgHom R A)
    have h2 := LinearMap.algHom_comp_convMul_distrib (Algebra.TensorProduct.lid R R).symm.toAlgHom
      (toConv (f.ofConv.comp (mulCoalgHom R A).toLinearMap))
      (toConv (g.ofConv.comp (mulCoalgHom R A).toLinearMap))
    exact WithConv.ofConv_injective ((congrArg
      (fun h => (Algebra.TensorProduct.lid R R).symm.toLinearMap ∘ₗ h) h1).trans h2)

/-- The functional `a ⊗ b ↦ f a ⊗ g b`, multiplicative in the pair `(f, g)` for the convolution
products. -/
def convTmul : WithConv (A →ₗ[R] R) × WithConv (A →ₗ[R] R) →*
    WithConv (A ⊗[R] A →ₗ[R] R ⊗[R] R) where
  toFun f := toConv (_root_.TensorProduct.map f.1.ofConv f.2.ofConv)
  map_one' := by
    refine WithConv.ofConv_injective (TensorProduct.ext' fun a b => ?_)
    change counit (R := R) a ⊗ₜ counit (R := R) b = counit (R := R) (a ⊗ₜ[R] b) ⊗ₜ (1 : R)
    rw [tmul_eq_one_tmul_mul, tmul_eq_one_tmul_mul (counit (R := R) (a ⊗ₜ[R] b)), counit_tmul,
      smul_eq_mul, mul_one, mul_comm]
  map_mul' f g := (_root_.TensorProduct.map_convMul_map (f := f.1) (h := g.1) (g := f.2)
    (k := g.2)).symm

/-- A functional `f` on `A` is a tangent vector at the zero section exactly when
`f ∘ m = ε ⊗ f + f ⊗ ε` for the multiplication `m` of `A`. -/
theorem isTangent_iff (f : WithConv (A →ₗ[R] R)) :
    (∀ a b : A, f (a * b) = counit (R := R) a * f b + counit (R := R) b * f a) ↔
      convOfMul f = convTmul (1, f) + convTmul (f, 1) := by
  have e (a b : A) : convOfMul f (a ⊗ₜ b) = 1 ⊗ₜ f (a * b) := rfl
  have e' (a b : A) : (convTmul (1, f) + convTmul (f, 1)) (a ⊗ₜ b) =
      1 ⊗ₜ (counit (R := R) a * f b + counit (R := R) b * f a) := by
    change counit (R := R) a ⊗ₜ f b + f a ⊗ₜ counit (R := R) b = _
    rw [tmul_eq_one_tmul_mul, tmul_eq_one_tmul_mul (f a), TensorProduct.tmul_add, mul_comm (f a)]
  refine ⟨fun h => WithConv.ofConv_injective (TensorProduct.ext' fun a b =>
    (e a b).trans ((congrArg _ (h a b)).trans (e' a b).symm)), fun h a b => ?_⟩
  simpa using congrArg (TensorProduct.lid R R)
    ((e a b).symm.trans ((congrArg (fun g => g (a ⊗ₜ b)) h).trans (e' a b)))

/-- In characteristic `p` the `p`-th power of a tangent vector at the zero section of `Spec A`, for
the convolution product of functionals on `A`, is a tangent vector. -/
theorem isTangent_pow (p : ℕ) [Fact p.Prime] [CharP R p] {f : WithConv (A →ₗ[R] R)}
    (hf : ∀ a b : A, f (a * b) = counit (R := R) a * f b + counit (R := R) b * f a) (a b : A) :
    (f ^ p) (a * b) = counit (R := R) a * (f ^ p) b + counit (R := R) b * (f ^ p) a := by
  revert a b
  rw [isTangent_iff] at hf ⊢
  have hc : Commute (convTmul (1, f)) (convTmul (f, 1)) :=
    Commute.map (show ((1, f) : WithConv (A →ₗ[R] R) × WithConv (A →ₗ[R] R)) * (f, 1) =
      (f, 1) * (1, f) by simp) convTmul
  obtain ⟨r, hr⟩ := Commute.exists_add_pow_prime_eq (R := WithConv (A ⊗[R] A →ₗ[R] R ⊗[R] R))
    (Fact.out : p.Prime) hc
  have hp : (p : WithConv (A ⊗[R] A →ₗ[R] R ⊗[R] R)) = 0 := by
    rw [← map_natCast (algebraMap R _), CharP.cast_eq_zero, map_zero]
  rw [map_pow, hf, hr, hp, zero_mul, zero_mul, zero_mul, add_zero, ← map_pow, ← map_pow,
    Prod.pow_mk, Prod.pow_mk, one_pow]

end Bialgebra.TangentPower
