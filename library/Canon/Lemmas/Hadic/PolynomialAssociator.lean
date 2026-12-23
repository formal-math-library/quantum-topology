/-
The Hopf algebra of polynomials in one primitive variable, for examples of associators.
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.PowerSeries.Exp
import Canon.Lemmas.Hadic.FormalSeriesContraction

/-!
# Polynomials in one primitive variable

For a commutative ring `k`, the polynomial algebra `k[x]` is a Hopf algebra with `x` primitive:
`Δ x = x ⊗ 1 + 1 ⊗ x`, `ε x = 0` and `S x = -x`.

* `Hadic.FormalSeries.mulLegsAlgHom φ`: for a commutative algebra `U` and algebra maps `φᵢ` of
  `U`, the algebra map `U^{⊗ n} → U` with `a₁ ⊗ ⋯ ⊗ aₙ ↦ φ₁(a₁) ⋯ φₙ(aₙ)`; its linear map is
  `mulLegsPlain`.
* `Hadic.FormalSeries.polyComul k`, `Hadic.FormalSeries.polyAntipode k`: the coproduct and the
  antipode of `k[x]`.
* `Hadic.FormalSeries.mulLegsPlain_polyAntipode_polyComul`,
  `Hadic.FormalSeries.mulLegsPlain_polyComul_polyAntipode`: the identities
  `∑ S(a₁) a₂ = ε(a) 1 = ∑ a₁ S(a₂)`.
* `Hadic.FormalSeries.expSeries k y`: the series `exp(h y) = ∑ yⁿ hⁿ / n!`, over a `ℚ`-algebra
  `k`; `map_expSeries`, `expSeries_mul_expSeries_neg`, `expSeries_eq_one_iff`.
-/

open PowerSeries
open scoped TensorProduct

namespace Hadic

namespace FormalSeries

variable {k : Type*} [CommRing k] {U : Type*} [CommRing U] [Algebra k U]

/-- For a commutative algebra `U` and algebra maps `φ₁, …, φₙ` of `U`, the algebra map
`U^{⊗ n} → U` that sends `a₁ ⊗ ⋯ ⊗ aₙ` to `φ₁(a₁) ⋯ φₙ(aₙ)`. -/
noncomputable def mulLegsAlgHom {n : ℕ} (φ : Fin n → U →ₐ[k] U) :
    (⨂[k] (_ : Fin n), U) →ₐ[k] U :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebraFin k n U).compLinearMap fun i => (φ i).toLinearMap)
    (by
      rw [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply,
        List.prod_ofFn]
      simp)
    (fun x y => by
      rw [MultilinearMap.compLinearMap_apply, MultilinearMap.compLinearMap_apply,
        MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply,
        MultilinearMap.mkPiAlgebraFin_apply, MultilinearMap.mkPiAlgebraFin_apply,
        List.prod_ofFn, List.prod_ofFn, List.prod_ofFn, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => map_mul (φ i) (x i) (y i))

/-- The linear map of `mulLegsAlgHom φ` is `mulLegsPlain` of the linear maps of the `φᵢ`. -/
theorem mulLegsAlgHom_apply {n : ℕ} (φ : Fin n → U →ₐ[k] U) (t : ⨂[k] (_ : Fin n), U) :
    mulLegsAlgHom φ t = mulLegsPlain k (fun i => (φ i).toLinearMap) t :=
  rfl

/-- `mulLegsPlain` of the linear maps of two algebra maps of a commutative algebra. -/
theorem mulLegsPlain_two_eq (φ₀ φ₁ : U →ₐ[k] U) (t : ⨂[k] (_ : Fin 2), U) :
    mulLegsPlain k ![φ₀.toLinearMap, φ₁.toLinearMap] t = mulLegsAlgHom ![φ₀, φ₁] t := by
  rw [mulLegsAlgHom_apply]
  congr 2
  funext i
  fin_cases i <;> rfl

/-- `mulLegsPlain` of the linear maps of three algebra maps of a commutative algebra. -/
theorem mulLegsPlain_three_eq (φ₀ φ₁ φ₂ : U →ₐ[k] U) (t : ⨂[k] (_ : Fin 3), U) :
    mulLegsPlain k ![φ₀.toLinearMap, φ₁.toLinearMap, φ₂.toLinearMap] t =
      mulLegsAlgHom ![φ₀, φ₁, φ₂] t := by
  rw [mulLegsAlgHom_apply]
  congr 2
  funext i
  fin_cases i <;> rfl

variable (k)

/-- The coproduct of the polynomial algebra `k[x]` with `x` primitive: the algebra map with
`Δ x = x ⊗ 1 + 1 ⊗ x`. -/
noncomputable def polyComul : Polynomial k →ₐ[k] ⨂[k] (_ : Fin 2), Polynomial k :=
  Polynomial.aeval
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => Polynomial k) 0 Polynomial.X +
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => Polynomial k) 1 Polynomial.X)

/-- The antipode of the polynomial algebra `k[x]` with `x` primitive: the algebra map with
`S x = -x`. -/
noncomputable def polyAntipode : Polynomial k →ₐ[k] Polynomial k :=
  Polynomial.aeval (-Polynomial.X)

variable {k}

/-- The coproduct of `x` is `x ⊗ 1 + 1 ⊗ x`. -/
theorem polyComul_X :
    polyComul k Polynomial.X =
      PiTensorProduct.tprod k ![(Polynomial.X : Polynomial k), 1] +
        PiTensorProduct.tprod k ![(1 : Polynomial k), Polynomial.X] := by
  rw [polyComul, Polynomial.aeval_X, ← single_mul_single_two, ← single_mul_single_two, map_one,
    map_one, mul_one, one_mul]

/-- The antipode of `x` is `-x`. -/
theorem polyAntipode_X : polyAntipode k Polynomial.X = -Polynomial.X :=
  Polynomial.aeval_X _

/-- The antipode of `k[x]` is an involution. -/
theorem polyAntipode_involutive : Function.Involutive (polyAntipode k).toLinearMap := by
  have h : (polyAntipode k).comp (polyAntipode k) = AlgHom.id k (Polynomial k) :=
    Polynomial.algHom_ext (by
      rw [AlgHom.comp_apply, polyAntipode_X, map_neg, polyAntipode_X, neg_neg, AlgHom.id_apply])
  exact fun a => DFunLike.congr_fun h a

/-- `∑ S(a₁) a₂ = ε(a) 1` in `k[x]`. -/
theorem mulLegsPlain_polyAntipode_polyComul (a : Polynomial k) :
    mulLegsPlain k ![(polyAntipode k).toLinearMap, LinearMap.id] (polyComul k a) =
      Polynomial.aeval (0 : k) a • (1 : Polynomial k) := by
  have h : (mulLegsAlgHom ![polyAntipode k, AlgHom.id k (Polynomial k)]).comp (polyComul k) =
      (Algebra.ofId k (Polynomial k)).comp (Polynomial.aeval (0 : k)) :=
    Polynomial.algHom_ext (by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, polyComul_X, map_add, ← mulLegsPlain_two_eq,
        ← mulLegsPlain_two_eq, mulLegsPlain_tprod_two, mulLegsPlain_tprod_two,
        Polynomial.aeval_X, map_zero]
      simp [polyAntipode_X])
  have h' := DFunLike.congr_fun h a
  rw [AlgHom.comp_apply, AlgHom.comp_apply, ← mulLegsPlain_two_eq] at h'
  rw [Algebra.smul_def, mul_one]
  exact h'

/-- `∑ a₁ S(a₂) = ε(a) 1` in `k[x]`. -/
theorem mulLegsPlain_polyComul_polyAntipode (a : Polynomial k) :
    mulLegsPlain k ![LinearMap.id, (polyAntipode k).toLinearMap] (polyComul k a) =
      Polynomial.aeval (0 : k) a • (1 : Polynomial k) := by
  have h : (mulLegsAlgHom ![AlgHom.id k (Polynomial k), polyAntipode k]).comp (polyComul k) =
      (Algebra.ofId k (Polynomial k)).comp (Polynomial.aeval (0 : k)) :=
    Polynomial.algHom_ext (by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, polyComul_X, map_add, ← mulLegsPlain_two_eq,
        ← mulLegsPlain_two_eq, mulLegsPlain_tprod_two, mulLegsPlain_tprod_two,
        Polynomial.aeval_X, map_zero]
      simp [polyAntipode_X])
  have h' := DFunLike.congr_fun h a
  rw [AlgHom.comp_apply, AlgHom.comp_apply, ← mulLegsPlain_two_eq] at h'
  rw [Algebra.smul_def, mul_one]
  exact h'

/-- In `k[x]` the element `c x³` is zero only for `c = 0`. -/
theorem smul_X_pow_three_eq_zero_iff (c : k) :
    c • (Polynomial.X : Polynomial k) ^ 3 = 0 ↔ c = 0 := by
  constructor
  · intro h
    have h1 := congrArg (fun p => Polynomial.coeff p 3) h
    simpa using h1
  · rintro rfl
    rw [zero_smul]

/-- In the third tensor power of `k[x]` the element `c x ⊗ x ⊗ x` is zero only for `c = 0`. -/
theorem smul_tprod_X_eq_zero_iff (c : k) :
    c • PiTensorProduct.tprod k ![(Polynomial.X : Polynomial k), Polynomial.X, Polynomial.X] = 0 ↔
      c = 0 := by
  constructor
  · intro h
    have h1 := congrArg (mulLegsAlgHom ![AlgHom.id k (Polynomial k), AlgHom.id k (Polynomial k),
      AlgHom.id k (Polynomial k)]) h
    rw [map_smul, map_zero, ← mulLegsPlain_three_eq, mulLegsPlain_tprod_three] at h1
    simp only [AlgHom.toLinearMap_apply, AlgHom.id_apply] at h1
    refine (smul_X_pow_three_eq_zero_iff c).1 ?_
    rw [← h1]
    congr 1
    ring
  · rintro rfl
    rw [zero_smul]

section Exp

variable (k) [Algebra ℚ k]

/-- The series `exp(h y) = ∑ yⁿ hⁿ / n!` of an element `y` of an algebra `T` over a
`ℚ`-algebra `k`. -/
noncomputable def expSeries {T : Type*} [Ring T] [Algebra k T] (y : T) : PowerSeries T :=
  PowerSeries.mk fun n => algebraMap ℚ k (n.factorial : ℚ)⁻¹ • y ^ n

variable {k}

/-- An algebra map `φ`, applied to the coefficients, sends `exp(h y)` to `exp(h φ(y))`. -/
theorem map_expSeries {T T' : Type*} [Ring T] [Algebra k T] [Ring T'] [Algebra k T']
    (φ : T →ₐ[k] T') (y : T) :
    PowerSeries.map φ.toRingHom (expSeries k y) = expSeries k (φ y) := by
  ext n
  rw [coeff_map, expSeries, coeff_mk, expSeries, coeff_mk]
  exact (map_smul φ _ _).trans (congrArg _ (map_pow φ y n))

/-- `exp(h y) exp(-h y) = 1` in a commutative algebra. -/
theorem expSeries_mul_expSeries_neg {T : Type*} [CommRing T] [Algebra k T] (y : T) :
    expSeries k y * expSeries k (-y) = 1 := by
  let _ : Algebra ℚ T := ((algebraMap k T).comp (algebraMap ℚ k)).toAlgebra
  have h : ∀ z : T, expSeries k z = rescale z (PowerSeries.exp T) := fun z => by
    ext n
    rw [expSeries, coeff_mk, coeff_rescale, coeff_exp, Algebra.smul_def, mul_comm, one_div]
    rfl
  rw [h, h, exp_mul_exp_eq_exp_add, add_neg_cancel, rescale_zero, RingHom.comp_apply,
    constantCoeff_exp, map_one]

/-- The coefficient of `h` in `exp(h y)` is `y`, so `exp(h y) = 1` only for `y = 0`. -/
theorem expSeries_eq_one_iff {T : Type*} [Ring T] [Algebra k T] (y : T) :
    expSeries k y = 1 ↔ y = 0 := by
  constructor
  · intro h
    have h1 := congrArg (coeff 1) h
    rw [expSeries, coeff_mk, coeff_one, if_neg (by decide), Nat.factorial_one, Nat.cast_one,
      inv_one, map_one, one_smul, pow_one] at h1
    exact h1
  · rintro rfl
    ext n
    rw [expSeries, coeff_mk, coeff_one]
    rcases n with _ | n <;> simp

end Exp

end FormalSeries

end Hadic
