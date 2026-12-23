/-
The nonsymmetric skein modules of the two-strand torus knots and the deformed algebra.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.AffineHecke
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.PlatLongitude
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.TorusKnotPlat
import Canon.Skein.DAHADeformation.Proofs.ConjectureProofs.KnotReduction

/-!
# The nonsymmetric skein modules of the torus knots `T(2, 2p + 1)`

The operator `U₀ = (1 - q² X²)⁻¹ (1 - s Y)` preserves a module over `A_q ⋊ ℤ/2`, inside its
localisation, exactly when the algebras `H_{q,t₁,t₂,1,1}` do for all `t₁` and `t₂`. They preserve
the nonsymmetric skein modules of the torus knots `T(2, 2p + 1)`, which are plats of full twists.

## Main results

* `FurtherTheorems.BerestSamuelson.forall_mem_deformedAlgebra_iff`: the equivalence.
* `FurtherTheorems.BerestSamuelson.mem_divisibleVectors_torusKnot`: the divisibility by the denominator
  of `T₀`.
* `FurtherTheorems.BerestSamuelson.exists_smul_torusKnot`: **the deformed algebras preserve the
  nonsymmetric skein module of `T(2, 2p + 1)`**.
-/

open scoped Manifold
open Metric LaurentPolynomial

noncomputable section

namespace FurtherTheorems.BerestSamuelson

open Skein DAHA.RankOne ConjectureProofs.DAHA

variable {A : ℂˣ}

/-- The operator `T₀` in terms of `U₀`. -/
theorem affineHeckeOperator_eq {u : DifferenceAlgebra ℂ A}
    (hu : toDifferenceAlgebra A (evalX A (1 - (A : ℂ) ^ 2 • T 2)) * u =
      1 - toDifferenceAlgebra A (s A * Y A)) (t₁ t₂ : ℂˣ) :
    affineHeckeOperator A t₁ t₂ = (t₁ : ℂ) • toDifferenceAlgebra A (s A * Y A) -
      toDifferenceAlgebra A (evalX A ((((A : ℂ) * (t₁ - ↑t₁⁻¹)) • T 1 +
        ((t₂ : ℂ) - ↑t₂⁻¹) • T 0) * (A : ℂ) • T 1)) * u := by
  have h1 : (1 - (A : ℂ) ^ 2 • T 2 : ℂ[T;T⁻¹]) = operatorDenominator A * (A : ℂ) • T 1 := by
    have hT : (T (-1) * T 1 : ℂ[T;T⁻¹]) = 1 := by rw [← T_add, neg_add_cancel, T_zero]
    have hA : (C ((A⁻¹ : ℂˣ) : ℂ) * C (A : ℂ) : ℂ[T;T⁻¹]) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    simp only [operatorDenominator, smul_eq_C_mul, map_pow, show (2 : ℤ) = 1 + 1 from rfl, T_add]
    linear_combination -C ((A⁻¹ : ℂˣ) : ℂ) * C (A : ℂ) * hT - hA
  have h2 : overPolynomial A _ (operatorDenominator_ne_zero A) *
      (1 - toDifferenceAlgebra A (s A * Y A)) =
        toDifferenceAlgebra A (evalX A ((A : ℂ) • T 1)) * u := by
    rw [← hu, h1, map_mul, map_mul, mul_assoc, ← mul_assoc,
      (toDifferenceAlgebra_evalX_mul_overPolynomial A _ (operatorDenominator_ne_zero A)).1, one_mul]
  rw [map_mul (evalX A), map_mul (toDifferenceAlgebra A) (evalX A _), mul_assoc, ← h2, ← mul_assoc]
  rfl

/-- **The deformed algebras and `U₀`**: the algebras `H_{q,t₁,t₂,1,1}` preserve a module over
`A_q ⋊ ℤ/2`, inside its localisation, for all parameters `t₁` and `t₂` exactly when
`U₀ = (1 - q² X²)⁻¹ (1 - s Y)` does. -/
theorem forall_mem_deformedAlgebra_iff {N : Type*} [AddCommGroup N] [Module (CrossedProduct ℂ A) N]
    [Module ℂ N] [IsScalarTower ℂ (CrossedProduct ℂ A) N] {u : DifferenceAlgebra ℂ A}
    (hu : toDifferenceAlgebra A (evalX A (1 - (A : ℂ) ^ 2 • T 2)) * u =
      1 - toDifferenceAlgebra A (s A * Y A)) :
    (∀ t₁ t₂ : ℂˣ, ∀ a ∈ deformedAlgebra A t₁ t₂, ∀ x : N, ∃ y,
      a • localizationMap A N x = localizationMap A N y) ↔
    ∀ x : N, ∃ y, u • localizationMap A N x = localizationMap A N y := by
  constructor
  · intro h x
    set t : ℂˣ := Units.mk0 2 two_ne_zero
    obtain ⟨y, hy⟩ := h 1 t (affineHeckeOperator A 1 t)
      (deformedAlgebra_eq_adjoin A 1 t ▸ Algebra.subset_adjoin (by simp)) x
    have hT := affineHeckeOperator_eq hu 1 t
    have hu' : u = toDifferenceAlgebra A (evalX A ((2 / 3 * ((A⁻¹ : ℂˣ) : ℂ)) • T (-1))) *
        (toDifferenceAlgebra A (s A * Y A) - affineHeckeOperator A 1 t) := by
      have h1 : ((2 / 3 * ((A⁻¹ : ℂˣ) : ℂ)) • T (-1) * ((((A : ℂ) * (1 - 1)) • T 1 +
          ((t : ℂ) - ↑t⁻¹) • T 0) * (A : ℂ) • T 1) : ℂ[T;T⁻¹]) = 1 := by
        have h2 : 2 / 3 * ((A⁻¹ : ℂˣ) : ℂ) * (((t : ℂ) - ↑t⁻¹) * A) = 1 := by
          rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, Units.val_mk0]
          field_simp
          norm_num
        rw [sub_self, mul_zero, zero_smul, zero_add, smul_mul_smul_comm, smul_mul_smul_comm,
          ← T_add, ← T_add, h2, one_smul, zero_add, neg_add_cancel, T_zero]
      rw [hT, inv_one, Units.val_one, one_smul, sub_sub_cancel, ← mul_assoc, ← map_mul, ← map_mul,
        h1, map_one, map_one, one_mul]
    rw [hu', mul_smul, sub_smul, hy, toDifferenceAlgebra_smul_localizationMap, ← map_sub,
      toDifferenceAlgebra_smul_localizationMap]
    exact ⟨_, rfl⟩
  · intro h t₁ t₂ a ha
    refine exists_smul_of_mem_deformedAlgebra t₁ t₂ (fun x => ?_) ha
    obtain ⟨y, hy⟩ := h x
    rw [affineHeckeOperator_eq hu, sub_smul, smul_assoc, mul_smul, hy,
      toDifferenceAlgebra_smul_localizationMap, toDifferenceAlgebra_smul_localizationMap,
      ← map_smul, ← map_sub]
    exact ⟨_, rfl⟩

variable (A) in
/-- The denominator `1 - q² X²` is invertible in `D_q`, and it takes `U₀` to `1 - s Y`. -/
theorem exists_unit_denominator : ∃ u : (DifferenceAlgebra ℂ A)ˣ,
    (u : DifferenceAlgebra ℂ A) = toDifferenceAlgebra A
      (1 - (A : ℂ) ^ 2 • ofTorus A (QuantumTorus.e A detForm (2, 0))) ∧
    toDifferenceAlgebra A (evalX A (1 - (A : ℂ) ^ 2 • T 2)) *
      (↑u⁻¹ * (1 - demazureLusztigOperator A 1 1 *
        toDifferenceAlgebra A (ofTorus A (QuantumTorus.e A detForm (0, 1))))) =
      1 - toDifferenceAlgebra A (s A * Y A) := by
  set f : ℂ[T;T⁻¹] := 1 - (A : ℂ) ^ 2 • T 2
  have hf : f ≠ 0 := fun h => by
    have h1 := congrArg (fun f : ℂ[T;T⁻¹] => f.coeff 0) h
    simp [f] at h1
  obtain ⟨h1, h2⟩ := toDifferenceAlgebra_evalX_mul_overPolynomial A f hf
  let u : (DifferenceAlgebra ℂ A)ˣ := ⟨_, _, h2, h1⟩
  refine ⟨u, congrArg (toDifferenceAlgebra A) (by simp [f, evalX_T]), ?_⟩
  rw [map_mul, ← demazureLusztigOperator_one_one]
  exact u.mul_inv_cancel_left _

variable {p : ℤ} {h : Int.gcd 2 (2 * p + 1) = 1}
  {ρ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[ℂ]
    Module.End ℂ (KnotSkeinModule (Knot.torusKnot 2 (2 * p + 1) h) ℂ A)}
  (hρ : IsKnotPeripheralAction (Knot.torusKnot 2 (2 * p + 1) h) A ρ)
include hρ

/-- The skein module of the complement of `T(2, 2p + 1)` is finite over the meridian. -/
theorem finite_peripheralAction_torusKnot : Module.Finite (Polynomial ℂ)
    (Module.AEval' (ρ (QuantumTorus.threaded A detForm (1, 0)))) := by
  obtain ⟨T, -, h', rfl⟩ := hρ
  have e : peripheralAction h' ℂ A (QuantumTorus.threaded A detForm (1, 0)) =
      collarAction h' ℂ A (torusThreaded ℂ A (1, 0)) := by
    show collarAction h' ℂ A ((torusIdentification ℂ A).symm _) = _
    rw [← torusIdentification_torusThreaded, AlgEquiv.symm_apply_apply]
  rw [e]
  exact OtherBridge.finite_aeval_meridian_torusKnot p h (isMeridianOperator_collarAction h' ℂ A)

variable (hA : ∀ n : ℕ, 0 < n → (A : ℂ) ^ n ≠ 1)
include hA

/-- The vectors of the nonsymmetric skein module of `T(2, 2p + 1)` are divisible: `1 - s Y` maps
them to multiples of the denominator of `T₀`. -/
theorem mem_divisibleVectors_torusKnot (x : InducedModule ρ) :
    x ∈ divisibleVectors A (InducedModule ρ) :=
  mem_divisibleVectors_inducedModule ρ (hA 4 (by norm_num))
    (exists_denominator_of_plat hA (Knot.exists_diffeomorph_torusKnot_plat_even p h) hρ) x

/-- **The deformed algebras and `T(2, 2p + 1)`**: the algebras `H_{q,t₁,t₂,1,1}` preserve the
nonsymmetric skein module of a two-strand torus knot inside its localisation. -/
theorem exists_smul_torusKnot (t₁ t₂ : ℂˣ) {a : DifferenceAlgebra ℂ A}
    (ha : a ∈ deformedAlgebra A t₁ t₂) (x : InducedModule ρ) :
    ∃ y, a • localizationMap A (InducedModule ρ) x = localizationMap A (InducedModule ρ) y :=
  exists_smul_of_mem_deformedAlgebra t₁ t₂ (fun x => exists_smul_eq_of_mem_divisibleVectors t₁ t₂
    (mem_divisibleVectors_torusKnot hρ hA x)) ha x

end FurtherTheorems.BerestSamuelson

end
