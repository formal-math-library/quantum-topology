/-
Induced modules preserved by the affine Demazure–Lusztig operator of rank one.
-/
import Canon.DAHA.RankOne.InducedModule
import Canon.DAHA.RankOne.Operators
import Canon.Lemmas.DAHA.NonsymmetricLift.Induced
import Canon.Lemmas.DAHA.RankOne.AskeyWilsonAction
import Mathlib.Data.Complex.Basic

/-!
# When `T₀` preserves an induced module

The operator `T₀` carries a vector `x` of a module over `A_q ⋊ ℤ/2` into the module itself as soon
as `x - s Y x` is a multiple of the denominator `q⁻¹ X⁻¹ - q X`. Such vectors are stable under `X`,
`X⁻¹` and `s Y`, so for a nonsymmetric module of `M` it is enough to look at `M`. There the
condition is that one element of the symmetric part of the quantum torus maps `M` into the
multiples of another one, provided `q⁴ - 1` is invertible.

## Main results

* `DAHA.RankOne.exists_smul_eq_of_mem_divisibleVectors`: the vectors that `T₀` keeps.
* `DAHA.RankOne.mem_divisibleVectors_inducedModule`: the criterion for the induced module.
-/

open Skein LaurentPolynomial

noncomputable section

namespace DAHA.RankOne

section Divisible

variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ} {V : Type*} [AddCommGroup V] [Module R V]
  [Module (CrossedProduct R q) V] [IsScalarTower R (CrossedProduct R q) V]

variable (q V) in
/-- The vectors `x` for which `x - s Y x` is a multiple of the denominator `q⁻¹ X⁻¹ - q X`. -/
def divisibleVectors : Submodule R V :=
  (LinearMap.range (Algebra.lsmul R R V (evalX q (operatorDenominator q)))).comap
    (1 - Algebra.lsmul R R V (s q * Y q))

omit [IsDomain R] in
/-- The defining condition, as an equation. -/
theorem mem_divisibleVectors {x : V} : x ∈ divisibleVectors q V ↔
    ∃ z, evalX q (operatorDenominator q) • z = x - (s q * Y q) • x :=
  Iff.rfl

/-- The operator `T₀` carries a divisible vector into the module. -/
theorem exists_smul_eq_of_mem_divisibleVectors (t₁ t₂ : Rˣ) {x : V}
    (hx : x ∈ divisibleVectors q V) : ∃ y, affineHeckeOperator q t₁ t₂ • localizationMap q V x =
      localizationMap q V y := by
  obtain ⟨z, hz⟩ := mem_divisibleVectors.1 hx
  set c := evalX q (((q : R) * (t₁ - ↑t₁⁻¹)) • T 1 + ((t₂ : R) - ↑t₂⁻¹) • T 0)
  have hu := (toDifferenceAlgebra_evalX_mul_overPolynomial q (operatorDenominator q)
    (operatorDenominator_ne_zero q)).1
  refine ⟨(t₁ : R) • (s q * Y q) • x - c • z, ?_⟩
  have h1 : (1 - toDifferenceAlgebra q (s q * Y q)) • localizationMap q V x =
      toDifferenceAlgebra q (evalX q (operatorDenominator q)) • localizationMap q V z := by
    rw [sub_smul, one_smul, toDifferenceAlgebra_smul_localizationMap,
      toDifferenceAlgebra_smul_localizationMap, hz, map_sub]
  have h2 : (toDifferenceAlgebra q c * overPolynomial q (operatorDenominator q)
      (operatorDenominator_ne_zero q) * (1 - toDifferenceAlgebra q (s q * Y q))) •
        localizationMap q V x = localizationMap q V (c • z) := by
    rw [mul_smul, h1, ← mul_smul, mul_assoc, hu, mul_one, toDifferenceAlgebra_smul_localizationMap]
  rw [map_sub, map_smul, ← toDifferenceAlgebra_smul_localizationMap (s q * Y q), ← h2, ← smul_assoc]
  exact sub_smul _ _ _

/-- If `T₀` keeps the image of a module in its localisation, so does the deformed algebra. -/
theorem exists_smul_of_mem_deformedAlgebra (t₁ t₂ : Rˣ)
    (hT : ∀ x : V, ∃ y, affineHeckeOperator q t₁ t₂ • localizationMap q V x =
      localizationMap q V y)
    {a : DifferenceAlgebra R q} (ha : a ∈ deformedAlgebra q t₁ t₂) (x : V) :
    ∃ y, a • localizationMap q V x = localizationMap q V y := by
  rw [deformedAlgebra_eq_adjoin] at ha
  induction ha using Algebra.adjoin_induction generalizing x with
  | mem a ha =>
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨_, toDifferenceAlgebra_smul_localizationMap _ x⟩
    · exact ⟨_, toDifferenceAlgebra_smul_localizationMap _ x⟩
    · exact ⟨_, toDifferenceAlgebra_smul_localizationMap _ x⟩
    · exact hT x
  | algebraMap r =>
    exact ⟨r • x, (algebraMap_smul (DifferenceAlgebra R q) r _).trans (map_smul _ r x).symm⟩
  | add a b _ _ iha ihb =>
    obtain ⟨y, hy⟩ := iha x
    obtain ⟨z, hz⟩ := ihb x
    exact ⟨y + z, by rw [add_smul, hy, hz, map_add]⟩
  | mul a b _ _ iha ihb =>
    obtain ⟨y, hy⟩ := ihb x
    obtain ⟨z, hz⟩ := iha y
    exact ⟨z, by rw [mul_smul, hy, hz]⟩

omit [IsDomain R] in
/-- For a divisible vector `x`, the difference `x - s Y x` is a multiple of `1 - q² X²`. -/
theorem exists_sub_smul_eq_of_mem_divisibleVectors {x : V} (hx : x ∈ divisibleVectors q V) :
    ∃ y : V, (1 - s q * Y q) • x = (1 - (q : R) ^ 2 • X q ^ 2) • y := by
  obtain ⟨z, hz⟩ := mem_divisibleVectors.1 hx
  have h : operatorDenominator q =
      (1 - (q : R) ^ 2 • T 1 ^ 2) * (((q⁻¹ : Rˣ) : R) • T (-1) : R[T;T⁻¹]) := by
    rw [operatorDenominator, sub_mul, one_mul, smul_mul_smul_comm, pow_two, pow_two, mul_assoc,
      Units.mul_inv, mul_one, mul_assoc, ← T_add 1 (-1), add_neg_cancel, T_zero, mul_one]
  refine ⟨evalX q (((q⁻¹ : Rˣ) : R) • T (-1)) • z, ?_⟩
  rw [sub_smul, one_smul, ← hz, h, map_mul, mul_smul, map_sub, map_one, map_smul, map_pow, evalX_T]
  rfl

omit [IsDomain R] [Module R V] [IsScalarTower R (CrossedProduct R q) V] in
/-- The element `s Y` of the crossed product acts as an involution. -/
theorem s_mul_Y_smul_smul (x : V) : (s q * Y q) • (s q * Y q) • x = x := by
  rw [← mul_smul]
  nth_rw 1 [Y, s_mul_ofTorus]
  rw [mul_assoc, ← mul_assoc (s q), s_mul_s, one_mul, Y, ← map_mul, QuantumTorus.sigma_e,
    QuantumTorus.e_mul_e, neg_add_cancel, QuantumTorus.e_zero,
    show detForm (-((0 : ℤ), (1 : ℤ))) ((0 : ℤ), (1 : ℤ)) = 0 from rfl, zpow_zero, Units.val_one,
    one_smul, map_one, one_smul]

omit [IsDomain R] in
/-- Divisible vectors are stable under the involution `s Y`. -/
theorem s_mul_Y_smul_mem_divisibleVectors {x : V} (hx : x ∈ divisibleVectors q V) :
    (s q * Y q) • x ∈ divisibleVectors q V := by
  obtain ⟨z, hz⟩ := mem_divisibleVectors.1 hx
  exact mem_divisibleVectors.2 ⟨-z, by rw [smul_neg, hz, s_mul_Y_smul_smul, neg_sub]⟩

/-- Divisible vectors are stable under the powers of `X`. -/
theorem evalX_T_smul_mem_divisibleVectors (n : ℤ) {x : V} (hx : x ∈ divisibleVectors q V) :
    evalX q (T n) • x ∈ divisibleVectors q V := by
  have step : ∀ (k : ℤ) (c : R), (T k - ((q ^ (-2 * k) : Rˣ) : R) • T (-k) : R[T;T⁻¹]) =
      c • operatorDenominator q → ∀ y ∈ divisibleVectors q V,
        evalX q (T k) • y ∈ divisibleVectors q V := fun k c hc y hy => by
    obtain ⟨z, hz⟩ := mem_divisibleVectors.1 hy
    have h : (s q * Y q) • evalX q (T k) • y =
        evalX q (((q ^ (-2 * k) : Rˣ) : R) • T (-k)) • (s q * Y q) • y := by
      rw [← mul_smul, reflection_mul_evalX_T, mul_smul]
    refine mem_divisibleVectors.2
      ⟨c • y + evalX q (((q ^ (-2 * k) : Rˣ) : R) • T (-k)) • z, ?_⟩
    rw [h, smul_add, smul_comm _ c, ← smul_assoc c, ← map_smul (evalX q) c, ← hc, ← mul_smul,
      ← map_mul, mul_comm (operatorDenominator q), map_mul, mul_smul, hz, map_sub, sub_smul,
      smul_sub]
    abel
  have h1 : ∀ y ∈ divisibleVectors q V, evalX q (T 1) • y ∈ divisibleVectors q V :=
    step 1 (-((q⁻¹ : Rˣ) : R)) (by
      rw [show ((q ^ (-2 * (1 : ℤ)) : Rˣ) : R) = ((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) by
        rw [← Units.val_mul, ← sq, inv_pow]; rfl, operatorDenominator, smul_sub, smul_smul,
        smul_smul, neg_mul, neg_mul, Units.inv_mul]
      module)
  have h2 : ∀ y ∈ divisibleVectors q V, evalX q (T (-1)) • y ∈ divisibleVectors q V :=
    step (-1) q (by
      rw [show ((q ^ (-2 * (-1 : ℤ)) : Rˣ) : R) = q * q by rw [← Units.val_mul, ← sq]; rfl,
        operatorDenominator, smul_sub, smul_smul, smul_smul, Units.mul_inv, one_smul, neg_neg])
  induction n using Int.induction_on with
  | zero => simpa using hx
  | succ n ih =>
    rw [add_comm, T_add, map_mul, mul_smul]
    exact h1 _ ih
  | pred n ih =>
    rw [sub_eq_neg_add, T_add, map_mul, mul_smul]
    exact h2 _ ih

variable [Algebra ℚ R] {M : Type*} [AddCommGroup M] [Module R M]
  {ρ : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R M} {η : M →ₗ[R] V}
  (hη : IsNonsymmetricModule ρ η)
include hη

/-- If the symmetric part consists of divisible vectors, so do its translates by monomials. -/
theorem mono_mem_divisibleVectors (h : ∀ w, η w ∈ divisibleVectors q V) (i k : ℤ) (w : M) :
    (TorusRep.ofModule q V).mono i k (η w) ∈ divisibleVectors q V := by
  set τ := TorusRep.ofModule q V with hτ
  have hr : ∀ (b : ℤ) w, (s q * Y q) • τ.mono 0 b (η w) = τ.mono 0 (-(b + 1)) (η w) :=
    fun b w => by
      have h1 : (s q * Y q) • τ.mono 0 b (η w) = τ.s (τ.mono 0 1 (τ.mono 0 b (η w))) := by
        rw [mul_smul, τ.mono_zero_one]
        rfl
      rw [h1, τ.mono_mono_apply, mul_zero, zpow_zero, Units.val_one, one_smul, τ.s_mono_apply,
        add_zero, neg_zero, add_comm 1 b]
      exact congrArg _ (s_smul_eta hη w)
  have hsymm : ∀ (b : ℤ) w, τ.mono 0 b (η w) =
      η (ρ (QuantumTorus.threaded q detForm (0, b)) w) - τ.mono 0 (-b) (η w) := fun b w => by
    have h1 := TorusRep.ofModule_symm_apply q V 0 b (η w)
    rw [zero_mul, zpow_zero, Units.val_one, one_smul, ← hη.2.2, ← hτ, TorusRep.symm, neg_zero] at h1
    exact eq_sub_of_add_eq h1
  have hY : ∀ (n : ℕ) w, τ.mono 0 n (η w) ∈ divisibleVectors q V := fun n => by
    induction n with
    | zero => exact fun w => by simpa [τ.mono_zero_zero_apply] using h w
    | succ n ih =>
      intro w
      rw [hsymm, Nat.cast_succ, ← hr]
      exact sub_mem (h _) (s_mul_Y_smul_mem_divisibleVectors (ih w))
  have hmono : τ.mono i k (η w) = evalX q (T i) • τ.mono 0 k (η w) := by
    have h1 := evalX_C_mul_T_smul q V 1 i (τ.mono 0 k (η w))
    rw [map_one, one_mul, one_smul, ← hτ, τ.mono_mono_apply, mul_zero, zpow_zero,
      Units.val_one, one_smul, add_zero, zero_add] at h1
    exact h1.symm
  rw [hmono]
  refine evalX_T_smul_mem_divisibleVectors i ?_
  rcases k with n | n
  · exact hY n w
  · rw [Int.negSucc_eq, ← hr]
    exact s_mul_Y_smul_mem_divisibleVectors (hY n w)

/-- If the symmetric part consists of divisible vectors and `q⁴ - 1` is invertible, every vector
is divisible. -/
theorem mem_divisibleVectors_of_isUnit (hq : IsUnit ((q : R) ^ 4 - 1))
    (h : ∀ w, η w ∈ divisibleVectors q V) (x : V) : x ∈ divisibleVectors q V := by
  set τ := TorusRep.ofModule q V with hτ
  have he : ∀ i k v, τ.mono i k (τ.e v) ∈ divisibleVectors q V := fun i k v => by
    obtain ⟨m, hm⟩ := (hη.2.1 _).2 ((symmetrizer_smul_eq_self_iff _).2 (τ.s_e_apply v))
    rw [← hm]
    exact mono_mem_divisibleVectors hη h i k m
  refine (Submodule.smul_mem_iff_of_isUnit _ hq).1 ?_
  rw [τ.pow_four_sub_one_smul x]
  exact add_mem (sub_mem (sub_mem (he _ _ _) (he _ _ _)) (he _ _ _))
    (Submodule.smul_mem _ _ (he _ _ _))

/-- With `q⁴ - 1` invertible, a vector of the symmetric part is divisible if
`(q⁻¹ - q) (1, 0)_T + q² (1, 1)_T - q⁻² (1, -1)_T` carries it to a multiple of
`(q² + q⁻² + 2) - (1, 0)_T²`. -/
theorem eta_mem_divisibleVectors (hq : IsUnit ((q : R) ^ 4 - 1)) {w u : M}
    (hu : ((q : R) ^ 2 + ((q⁻¹ : Rˣ) : R) ^ 2 + 2) • u -
        ρ (QuantumTorus.threaded q detForm (1, 0))
          (ρ (QuantumTorus.threaded q detForm (1, 0)) u) =
      (((q⁻¹ : Rˣ) : R) - q) • ρ (QuantumTorus.threaded q detForm (1, 0)) w +
        (q : R) ^ 2 • ρ (QuantumTorus.threaded q detForm (1, 1)) w -
        ((q⁻¹ : Rˣ) : R) ^ 2 • ρ (QuantumTorus.threaded q detForm (1, -1)) w) :
    η w ∈ divisibleVectors q V := by
  obtain ⟨k, hk⟩ := hq.exists_left_inv
  set m := η w with hm
  set y := m - (s q * Y q) • m with hy
  set den := operatorDenominator q with hden
  set c : R[T;T⁻¹] := ((q⁻¹ : Rˣ) : R) • T 1 - (q : R) • T (-1) with hc
  have hT : (T 1 * T (-1) : R[T;T⁻¹]) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  have hqq : (C ((q⁻¹ : Rˣ) : R) * C (q : R) : R[T;T⁻¹]) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have h1 : evalX q (den * c) • η u = evalX q c • y + evalX q den • (m - Y q • m) := by
    have hsY : (s q * Y q) • m = ofTorus q (QuantumTorus.e q detForm (0, -1)) • m := by
      rw [Y, s_mul_ofTorus, mul_smul, hm, s_smul_eta hη, QuantumTorus.sigma_e]
      simp
    have hmul : ∀ (i k j : ℤ), evalX q (T i) • ofTorus q (QuantumTorus.e q detForm (j, k)) • m =
        ((q ^ (i * k) : Rˣ) : R) • ofTorus q (QuantumTorus.e q detForm (i + j, k)) • m :=
      fun i k j => by
        rw [evalX_T, ← mul_smul, ← map_mul, QuantumTorus.e_mul_e, TorusRep.detForm_val, mul_zero,
          sub_zero, Prod.mk_add_mk, zero_add, map_smul, smul_assoc]
    have hX : ∀ i : ℤ, evalX q (T i) • m = ofTorus q (QuantumTorus.e q detForm (i, 0)) • m :=
      fun i => by rw [evalX_T]
    have hdc : den * c = C ((q : R) ^ 2 + ((q⁻¹ : Rˣ) : R) ^ 2) - T 2 - T (-2) := by
      simp only [hc, hden, operatorDenominator, smul_eq_C_mul, map_add, map_pow,
        show (2 : ℤ) = 1 + 1 from rfl, neg_add, T_add]
      linear_combination (C (q : R) ^ 2 + C ((q⁻¹ : Rˣ) : R) ^ 2) * hT -
        (T 1 ^ 2 + T (-1) ^ 2) * hqq
    rw [hdc, ← eta_meridian_sq hη, hu, hy, hsY, hc, hden, operatorDenominator, Y]
    simp only [map_sub, map_add, map_smul, hη.2.2, QuantumTorus.coe_threaded, ← hm, add_smul,
      sub_smul, smul_sub, smul_assoc, hX, hmul]
    norm_num [sq, mul_smul]
    abel
  have h2 : (-(k * q) • T 1 : R[T;T⁻¹]) * ((q : R) ^ 2 • c + den) = 1 := by
    have hk : (C k * (C (q : R) ^ 4 - 1) : R[T;T⁻¹]) = 1 := by
      rw [← map_one C, ← map_pow, ← map_sub, ← map_mul, hk]
    simp only [hc, hden, operatorDenominator, smul_eq_C_mul, map_neg, map_mul, map_pow]
    linear_combination hk + C k * (C (q : R) ^ 4 - 1) * hT -
      C k * T 1 * (C (q : R) ^ 2 * T 1 + T (-1)) * hqq
  refine mem_divisibleVectors.2 ⟨evalX q (-(k * q) • T 1) •
    ((q : R) ^ 2 • (evalX q c • η u - (m - Y q • m)) + y), ?_⟩
  calc evalX q den • evalX q (-(k * q) • T 1) •
        ((q : R) ^ 2 • (evalX q c • η u - (m - Y q • m)) + y)
      = evalX q (-(k * q) • T 1) • ((q : R) ^ 2 • (evalX q (den * c) • η u -
          evalX q den • (m - Y q • m)) + evalX q den • y) := by
        rw [← mul_smul, ← map_mul, mul_comm den, map_mul, mul_smul, smul_add,
          smul_comm _ ((q : R) ^ 2), smul_sub, ← mul_smul _ (evalX q c), ← map_mul]
    _ = evalX q ((-(k * q) • T 1) * ((q : R) ^ 2 • c + den)) • y := by
        rw [h1, add_sub_cancel_right, map_mul, mul_smul (evalX q _), map_add, add_smul,
          map_smul _ ((q : R) ^ 2), smul_assoc ((q : R) ^ 2)]
    _ = y := by rw [h2, map_one, one_smul]

end Divisible

variable {A : ℂˣ} {N : Type*} [AddCommGroup N] [Module ℂ N]
  (ρ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[ℂ] Module.End ℂ N)

/-- **When every vector of the nonsymmetric module is divisible.** Let `A⁴ ≠ 1`, and let
`(A⁻¹ - A) (1, 0)_T + A² (1, 1)_T - A⁻² (1, -1)_T` carry every vector of `N` to a multiple of
`(A² + A⁻² + 2) - (1, 0)_T²`. Then `x - s Y x` is a multiple of `q⁻¹ X⁻¹ - q X` for every vector
`x` of the nonsymmetric module of `N`. -/
theorem mem_divisibleVectors_inducedModule (hA : (A : ℂ) ^ 4 ≠ 1)
    (hD : ∀ w : N, ∃ u : N, ((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 + 2) • u -
        ρ (QuantumTorus.threaded A detForm (1, 0))
          (ρ (QuantumTorus.threaded A detForm (1, 0)) u) =
      (((A⁻¹ : ℂˣ) : ℂ) - A) • ρ (QuantumTorus.threaded A detForm (1, 0)) w +
        (A : ℂ) ^ 2 • ρ (QuantumTorus.threaded A detForm (1, 1)) w -
        ((A⁻¹ : ℂˣ) : ℂ) ^ 2 • ρ (QuantumTorus.threaded A detForm (1, -1)) w)
    (x : InducedModule ρ) : x ∈ divisibleVectors A (InducedModule ρ) := by
  have hq : IsUnit ((A : ℂ) ^ 4 - 1) := (sub_ne_zero.2 hA).isUnit
  have hη := isNonsymmetricModule_inducedModule ρ
  refine mem_divisibleVectors_of_isUnit hη hq (fun w => ?_) x
  obtain ⟨u, hu⟩ := hD w
  exact eta_mem_divisibleVectors hη hq hu

end DAHA.RankOne

end
