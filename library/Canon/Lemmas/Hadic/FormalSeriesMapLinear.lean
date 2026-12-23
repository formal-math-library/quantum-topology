/-
Coefficientwise linear maps of formal series and products of the legs of a tensor power.
-/
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.RingTheory.PiTensorProduct
import Canon.Hadic.FormalSeries
import Canon.Lemmas.Hadic.FormalSeriesComplete
import Canon.Lemmas.Hadic.TensorLiftBijective

/-!
# Coefficientwise linear maps of formal series

Let `U` be an algebra over a commutative ring `k`.  A `k`-linear map `φ : U → T` acts on the
coefficients of the series of `U[[h]]`; this map is linear over `k⟦X⟧`, carries constant series
to constant series, and is unital, reverses products or is bijective exactly when `φ` is so.
For `k`-linear maps `φ₁, …, φₙ` of `U` there is the `k`-linear map `U^{⊗ n} → U` with
`a₁ ⊗ ⋯ ⊗ aₙ ↦ φ₁(a₁) ⋯ φₙ(aₙ)`.

* `Hadic.FormalSeries.mapLinear φ`: the coefficientwise map of series of a `k`-linear map.
* `Hadic.FormalSeries.mulLegsPlain k φ`: the `k`-linear map `U^{⊗ n} → U` with
  `a₁ ⊗ ⋯ ⊗ aₙ ↦ φ₁(a₁) ⋯ φₙ(aₙ)`.
-/

open PowerSeries
open scoped TensorProduct

namespace Hadic

namespace FormalSeries

variable {k : Type*} [CommRing k] {U : Type*} [Ring U] [Algebra k U]

/-- The `k⟦X⟧`-linear map `U[[h]] → T[[h]]` that applies a `k`-linear map `φ : U → T` to every
coefficient. -/
noncomputable def mapLinear {T : Type*} [Ring T] [Algebra k T] (φ : U →ₗ[k] T) :
    FormalSeries U →ₗ[k⟦X⟧] FormalSeries T where
  toFun x := toPowerSeries.symm (PowerSeries.mk fun n => φ (coeff n (toPowerSeries x)))
  map_add' x y := by
    apply toPowerSeries.injective
    ext n
    simp only [map_add, RingEquiv.apply_symm_apply, coeff_mk]
  map_smul' r x := by
    apply toPowerSeries.injective
    ext n
    simp only [RingHom.id_apply, toPowerSeries_smul, RingEquiv.apply_symm_apply, coeff_mk,
      coeff_mul, coeff_map, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Algebra.smul_def, map_smul, Algebra.smul_def]

/-- The coefficients of the coefficientwise map. -/
theorem coeff_mapLinear {T : Type*} [Ring T] [Algebra k T] (φ : U →ₗ[k] T) (x : FormalSeries U)
    (n : ℕ) : coeff n (toPowerSeries (mapLinear φ x)) = φ (coeff n (toPowerSeries x)) := by
  change coeff n (PowerSeries.mk fun n => φ (coeff n (toPowerSeries x))) = _
  rw [coeff_mk]

/-- The coefficientwise map carries constant series to constant series. -/
theorem mapLinear_const {T : Type*} [Ring T] [Algebra k T] (φ : U →ₗ[k] T) (a : U) :
    mapLinear φ (const a) = const (φ a) := by
  apply toPowerSeries.injective
  ext n
  rw [coeff_mapLinear, toPowerSeries_const, toPowerSeries_const, coeff_C, coeff_C]
  split_ifs
  · rfl
  · rw [map_zero]

/-- The `k`-linear map `U^{⊗ n} → U` that sends `a₁ ⊗ ⋯ ⊗ aₙ` to the product
`φ₁(a₁) ⋯ φₙ(aₙ)`, in this order, of the values of `k`-linear maps `φᵢ` of `U`. -/
noncomputable def mulLegsPlain (k : Type*) [CommRing k] {U : Type*} [Ring U] [Algebra k U]
    {n : ℕ} (φ : Fin n → U →ₗ[k] U) : (⨂[k] (_ : Fin n), U) →ₗ[k] U :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebraFin k n U).compLinearMap φ)

/-- The value of `mulLegsPlain` on a pure tensor. -/
theorem mulLegsPlain_tprod {n : ℕ} (φ : Fin n → U →ₗ[k] U) (a : Fin n → U) :
    mulLegsPlain k φ (PiTensorProduct.tprod k a) = (List.ofFn fun i => φ i (a i)).prod := by
  rw [mulLegsPlain, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply]

/-- `mulLegsPlain k (φ₀, φ₁)` sends `a ⊗ b` to `φ₀(a) φ₁(b)`. -/
theorem mulLegsPlain_tprod_two (φ₀ φ₁ : U →ₗ[k] U) (a b : U) :
    mulLegsPlain k ![φ₀, φ₁] (PiTensorProduct.tprod k ![a, b]) = φ₀ a * φ₁ b := by
  rw [mulLegsPlain_tprod]
  simp [List.ofFn_succ]

/-- `mulLegsPlain k (φ₀, φ₁, φ₂)` sends `a ⊗ b ⊗ c` to `φ₀(a) (φ₁(b) φ₂(c))`. -/
theorem mulLegsPlain_tprod_three (φ₀ φ₁ φ₂ : U →ₗ[k] U) (a b c : U) :
    mulLegsPlain k ![φ₀, φ₁, φ₂] (PiTensorProduct.tprod k ![a, b, c]) =
      φ₀ a * (φ₁ b * φ₂ c) := by
  rw [mulLegsPlain_tprod]
  simp [List.ofFn_succ]

/-- The constant series of `a` determines `a`. -/
theorem const_injective : Function.Injective (const : U → FormalSeries U) := fun a b h => by
  have h' := congrArg (fun x => coeff 0 (toPowerSeries x)) h
  simpa [toPowerSeries_const] using h'

/-- The coefficientwise map of `φ` is unital exactly when `φ` is. -/
theorem mapLinear_one_iff (φ : U →ₗ[k] U) : mapLinear φ 1 = 1 ↔ φ 1 = 1 := by
  rw [← map_one (const : U →+* FormalSeries U), mapLinear_const]
  exact const_injective.eq_iff

/-- The coefficientwise map of `φ` reverses products exactly when `φ` does. -/
theorem mapLinear_mul_rev_iff (φ : U →ₗ[k] U) :
    (∀ x y : FormalSeries U, mapLinear φ (x * y) = mapLinear φ y * mapLinear φ x) ↔
      ∀ a b : U, φ (a * b) = φ b * φ a := by
  constructor
  · intro h a b
    have h' := h (const a) (const b)
    rw [← map_mul, mapLinear_const, mapLinear_const, mapLinear_const, ← map_mul] at h'
    exact const_injective h'
  · intro h x y
    apply toPowerSeries.injective
    ext n
    rw [coeff_mapLinear, map_mul toPowerSeries x y, map_mul toPowerSeries, coeff_mul, coeff_mul,
      map_sum, ← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [h, coeff_mapLinear, coeff_mapLinear]
    rfl

/-- The coefficientwise map of `φ` is bijective exactly when `φ` is. -/
theorem mapLinear_bijective_iff (φ : U →ₗ[k] U) :
    Function.Bijective (mapLinear φ) ↔ Function.Bijective φ := by
  constructor
  · rintro ⟨hi, hs⟩
    refine ⟨fun a b hab => const_injective (hi ?_), fun b => ?_⟩
    · rw [mapLinear_const, mapLinear_const, hab]
    · obtain ⟨x, hx⟩ := hs (const b)
      refine ⟨coeff 0 (toPowerSeries x), ?_⟩
      rw [← coeff_mapLinear, hx, toPowerSeries_const, coeff_zero_C]
  · rintro ⟨hi, hs⟩
    refine ⟨fun x y hxy => toPowerSeries.injective ?_, fun y => ?_⟩
    · ext n
      apply hi
      rw [← coeff_mapLinear, ← coeff_mapLinear, hxy]
    · choose g hg using hs
      refine ⟨toPowerSeries.symm (PowerSeries.mk fun n => g (coeff n (toPowerSeries y))),
        toPowerSeries.injective ?_⟩
      ext n
      rw [coeff_mapLinear, RingEquiv.apply_symm_apply, coeff_mk, hg]

end FormalSeries

end Hadic
