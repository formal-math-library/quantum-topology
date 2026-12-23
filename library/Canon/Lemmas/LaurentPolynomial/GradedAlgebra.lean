import Canon.Lemmas.LaurentPolynomial.Derivative
import Mathlib.RingTheory.RingHom.Smooth

/-!
# Laurent polynomials over a graded algebra

A grading of an algebra by the integers is an action of the multiplicative group. It gives an
automorphism of the Laurent polynomials over the algebra.

## Main results

* `LaurentPolynomial.exists_algEquiv`: the automorphism.
* `LaurentPolynomial.exists_derivation`: the derivation that multiplies `T ^ n` by `n`.
* `LaurentPolynomial.exists_algEquiv_smul`: the automorphism that multiplies `T` by a unit.
* `LaurentPolynomial.injective_of_algEquiv`, `LaurentPolynomial.smooth_of_algEquiv`,
  `LaurentPolynomial.exists_basis`: Laurent polynomials are smooth and free over the coefficients.
-/

open scoped LaurentPolynomial

namespace LaurentPolynomial

variable {k R S : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- **A grading** of an algebra by the integers gives an automorphism of its Laurent polynomials. -/
theorem exists_algEquiv {α : R →ₐ[k] R[T;T⁻¹]}
    (hα : Submodule.span k {r | ∃ n : ℤ, α r = C r * T n} = ⊤) :
    ∃ σ : R[T;T⁻¹] ≃ₐ[k] R[T;T⁻¹], (∀ r, σ (C r) = α r) ∧ ∀ n, σ (T n) = T n := by
  let u : R[T;T⁻¹]ˣ := (AddMonoidAlgebra.of R ℤ).toHomUnits (.ofAdd 1)
  have hu (n : ℤ) : (↑(u ^ n) : R[T;T⁻¹]) = T n := by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
    rfl
  let σ (β : R →ₐ[k] R[T;T⁻¹]) : R[T;T⁻¹] →ₐ[k] R[T;T⁻¹] :=
    { eval₂ β.toRingHom u with commutes' := fun c => (eval₂_C _ _ _).trans (β.commutes c) }
  have hσC (β r) : σ β (C r) = β r := eval₂_C _ _ _
  have hσT (β n) : σ β (T n) = T n := (eval₂_T _ _ _).trans (hu n)
  let α' : R →ₐ[k] R[T;T⁻¹] := ((invert (R := R)).toAlgHom.restrictScalars k).comp α
  have hα' {r : R} {n : ℤ} (h : α r = C r * T n) : α' r = C r * T (-n) := by
    change invert (α r) = _
    rw [h, map_mul, invert_C, invert_T]
  have key {β γ : R →ₐ[k] R[T;T⁻¹]} (h : ∀ r, (∃ n : ℤ, α r = C r * T n) → σ β (γ r) = C r) :
      (σ β).comp (σ γ) = AlgHom.id k _ := by
    have h1 : (σ β).toLinearMap ∘ₗ γ.toLinearMap =
        (IsScalarTower.toAlgHom k R R[T;T⁻¹]).toLinearMap :=
      LinearMap.ext_on hα fun r hr => h r hr
    refine AlgHom.coe_ringHom_injective (AddMonoidAlgebra.ringHom_ext (fun r => ?_) fun n => ?_)
    · exact (congrArg (σ β) (hσC γ r)).trans (LinearMap.congr_fun h1 r)
    · exact (congrArg (σ β) (hσT γ n)).trans (hσT β n)
  refine ⟨AlgEquiv.ofAlgHom (σ α) (σ α') (key ?_) (key ?_), hσC α, hσT α⟩
  · rintro r ⟨n, h⟩
    rw [hα' h, map_mul, hσC, hσT, h, mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
  · rintro r ⟨n, h⟩
    rw [h, map_mul, hσC, hσT, hα' h, mul_assoc, ← T_add, neg_add_cancel, T_zero, mul_one]

variable [CommRing S] [Algebra k S] (E : R[T;T⁻¹] ≃ₐ[k] S)

/-- The derivation of Laurent polynomials that multiplies `T ^ n` by `n`. -/
theorem exists_derivation : ∃ θ : Derivation k S S, (∀ r, θ (E (C r)) = 0) ∧
    ∀ n : ℤ, θ (E (T n)) = n • E (T n) := by
  let d : R[T;T⁻¹] →ₗ[k] R[T;T⁻¹] := (LinearMap.mulLeft R (T 1) ∘ₗ derivative).restrictScalars k
  have hd (f g : R[T;T⁻¹]) : d (f * g) = f * d g + g * d f := by
    change T 1 * derivative (f * g) = f * (T 1 * derivative g) + g * (T 1 * derivative f)
    rw [derivative_mul]
    ring
  refine ⟨Derivation.mk' (E.toLinearMap ∘ₗ d ∘ₗ E.symm.toLinearMap) fun f g => by simp [hd],
    fun r => ?_, fun n => ?_⟩
  · change E (T 1 * derivative (E.symm (E (C r)))) = 0
    rw [E.symm_apply_apply, derivative_C, mul_zero, map_zero]
  · change E (T 1 * derivative (E.symm (E (T n)))) = n • E (T n)
    rw [E.symm_apply_apply, derivative_TB, mul_smul_comm, ← T_add, add_sub_cancel, map_zsmul]

/-- **Translations of the multiplicative group**: the automorphism of Laurent polynomials that
multiplies `T` by a unit of the ground ring. -/
theorem exists_algEquiv_smul (ζ : kˣ) : ∃ σ : S ≃ₐ[k] S, (∀ r, σ (E (C r)) = E (C r)) ∧
    ∀ n : ℤ, σ (E (T n)) = (↑(ζ ^ n) : k) • E (T n) := by
  let u : R[T;T⁻¹]ˣ := (AddMonoidAlgebra.of R ℤ).toHomUnits (.ofAdd 1)
  have hu (n : ℤ) : (↑(u ^ n) : R[T;T⁻¹]) = T n := by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
    rfl
  let c (ξ : kˣ) : R[T;T⁻¹]ˣ := Units.map (algebraMap k R[T;T⁻¹]) ξ * u
  have hc (ξ : kˣ) (n : ℤ) : (↑(c ξ ^ n) : R[T;T⁻¹]) = (↑(ξ ^ n) : k) • T n := by
    rw [mul_zpow, Units.val_mul, hu, ← map_zpow, Algebra.smul_def]
    rfl
  let f (ξ : kˣ) : R[T;T⁻¹] →ₐ[k] R[T;T⁻¹] :=
    { eval₂ (C : R →+* R[T;T⁻¹]) (c ξ) with commutes' := fun a => eval₂_C _ _ _ }
  have hf (ξ r) : f ξ (C r) = C r := eval₂_C _ _ _
  have hfT (ξ n) : f ξ (T n) = (↑(ξ ^ n) : k) • T n := (eval₂_T _ _ _).trans (hc ξ n)
  have key (ξ : kˣ) : (f ξ⁻¹).comp (f ξ) = AlgHom.id k _ := by
    refine AlgHom.coe_ringHom_injective (AddMonoidAlgebra.ringHom_ext (fun r => ?_) fun n => ?_)
    · exact (congrArg (f ξ⁻¹) (hf ξ r)).trans (hf _ r)
    · refine (congrArg (f ξ⁻¹) (hfT ξ n)).trans ?_
      rw [map_smul, hfT, smul_smul, ← Units.val_mul, inv_zpow, mul_inv_cancel, Units.val_one,
        one_smul]
      rfl
  let σ : R[T;T⁻¹] ≃ₐ[k] R[T;T⁻¹] := .ofAlgHom (f ζ) (f ζ⁻¹) (by simpa using key ζ⁻¹) (key ζ)
  refine ⟨(E.symm.trans σ).trans E, fun r => ?_, fun n => ?_⟩
  · simp [σ, hf]
  · simp [σ, hfT]

variable {E} in
/-- The coefficients embed into Laurent polynomials. -/
theorem injective_of_algEquiv {f : R →ₐ[k] S} (h : ∀ r, E (C r) = f r) : Function.Injective f :=
  fun a b hab => AddMonoidAlgebra.single_right_inj.1
    (E.injective ((h a).trans (hab.trans (h b).symm)))

variable {E} in
/-- Laurent polynomials are smooth over the coefficients. -/
theorem smooth_of_algEquiv {f : R →ₐ[k] S} (h : ∀ r, E (C r) = f r) : f.toRingHom.Smooth := by
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower R (Polynomial R) R[T;T⁻¹] :=
    .of_algebraMap_eq fun r => (Polynomial.toLaurent_C r).symm
  have : Algebra.Smooth R (Polynomial R) := {}
  have : Algebra.Smooth (Polynomial R) R[T;T⁻¹] :=
    Algebra.Smooth.of_isLocalization_Away (Polynomial.X : Polynomial R)
  have : Algebra.Smooth R R[T;T⁻¹] := Algebra.Smooth.comp R (Polynomial R) R[T;T⁻¹]
  exact Algebra.Smooth.of_equiv (A := R[T;T⁻¹]) (AlgEquiv.ofRingEquiv (f := E.toRingEquiv) h)

variable {E} in
/-- Laurent polynomials are free over the coefficients. -/
theorem exists_basis [Algebra R S] (h : ∀ r, E (C r) = algebraMap R S r) :
    ∃ b : Module.Basis ℤ R S, ∀ n, b n = E (T n) := by
  refine ⟨(AddMonoidAlgebra.basis ℤ R).map
    (AlgEquiv.ofRingEquiv (f := E.toRingEquiv) h).toLinearEquiv, fun n => ?_⟩
  rw [Module.Basis.map_apply, AddMonoidAlgebra.basis_apply]
  rfl

end LaurentPolynomial
