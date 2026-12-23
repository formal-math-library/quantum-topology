/-
The homomorphism `γ` of Khovanov and Lauda is semilinear, and surjective when the classes of the
divided power sequences span the Grothendieck ring.
-/
import Canon.Lemmas.KLR.Gamma.Defs

/-!
# Semilinearity and surjectivity of the homomorphism `γ`

Let `A_f` be Lusztig's integral form of the algebra `f`, a module over the subring `ℤ[q, q⁻¹]`
of `ℚ(q)`, and let `K` be a module over the Laurent polynomials `ℤ[T; T⁻¹]`. An additive map
`γ : A_f → K` with `γ (q x) = T γ (x)` is semilinear over the identification
`KLRAlgebra.laurentEquiv` of `ℤ[T; T⁻¹]` with `ℤ[q, q⁻¹]`. This applies to a ring homomorphism
`γ` from the integral form of the algebra `f` of a graph to the Grothendieck ring
`K₀(R) = ⨁_ν K₀(R(ν))` with the property `KLRAlgebra.IsGamma`.

## Main results

* `QuantumGroup.LusztigAlgebraB.map_laurent_smul_of_map_X_smul`: an additive map on `A_f` that
  turns `q` into `T` is semilinear.
* `KLRAlgebra.IsGamma.map_smul`: `γ (s • x) = e (s) • γ (x)` for `s` in `ℤ[q, q⁻¹]`, where `e`
  is the identification of `ℤ[q, q⁻¹]` with `ℤ[T; T⁻¹]`.
* `KLRAlgebra.prod_dividedPower_mem_integralForm`: the products of divided powers lie in `A_f`.
* `KLRAlgebra.IsGamma.surjective_of_span`: if the classes of the divided power sequences span
  `K₀(R)` over `ℤ[T; T⁻¹]`, then `γ` is surjective.
-/

universe u v

open scoped DirectSum

namespace QuantumGroup

namespace LusztigAlgebraB

open KLRAlgebra

variable {I : Type*} {C : CartanDatum I} {K : Type*} [AddCommGroup K]
  [Module (LaurentPolynomial ℤ) K] {F : Type*} [FunLike F (integralForm C) K]
  [AddMonoidHomClass F (integralForm C) K]

/-- An additive map `γ` on Lusztig's integral form with `γ (q x) = T γ (x)` is semilinear:
`γ (f(q) x) = f(T) γ (x)` for every Laurent polynomial `f` with integer coefficients. -/
theorem map_laurent_smul_of_map_X_smul (γ : F)
    (hγ : ∀ x y : integralForm C, (y : LusztigAlgebraB C) =
      (RatFunc.X : RatFunc ℚ) • (x : LusztigAlgebraB C) →
        γ y = (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • γ x)
    (f : LaurentPolynomial ℤ) (x : integralForm C) :
    γ (laurentEquiv f • x) = f • γ x := by
  have hq : ∀ y : integralForm C,
      γ (laurentEquiv (LaurentPolynomial.T 1) • y) =
        (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • γ y := by
    intro y
    refine hγ y _ ?_
    rw [Subalgebra.coe_smul, Subalgebra.smul_def, coe_laurentEquiv_T, zpow_one]
  have hmul : ∀ (g : LaurentPolynomial ℤ) (y : integralForm C),
      γ (laurentEquiv (LaurentPolynomial.T 1 * g) • y) =
        (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) •
          γ (laurentEquiv g • y) := by
    intro g y
    rw [map_mul, mul_smul, hq]
  induction f using LaurentPolynomial.induction_on generalizing x with
  | h_C a =>
    rw [LaurentPolynomial.C_eq_algebraMap, eq_intCast, map_intCast, Int.cast_smul_eq_zsmul,
      Int.cast_smul_eq_zsmul, map_zsmul]
  | h_add hp hq' =>
    rw [map_add, add_smul, map_add, hp, hq', add_smul]
  | h_C_mul_T n a h =>
    have e : (LaurentPolynomial.C a * LaurentPolynomial.T (n + 1) : LaurentPolynomial ℤ) =
        LaurentPolynomial.T 1 * (LaurentPolynomial.C a * LaurentPolynomial.T n) := by
      rw [LaurentPolynomial.T_add]; ring
    rw [e, hmul, h]
    exact (mul_smul _ _ _).symm
  | h_C_mul_T_Z n a h =>
    have e : (LaurentPolynomial.C a * LaurentPolynomial.T (-n) : LaurentPolynomial ℤ) =
        LaurentPolynomial.T 1 * (LaurentPolynomial.C a * LaurentPolynomial.T (-n - 1)) := by
      rw [← mul_assoc, mul_comm (LaurentPolynomial.T 1), mul_assoc, ← LaurentPolynomial.T_add]
      congr 2; ring
    have h' := h x
    rw [e, hmul] at h'
    have := congrArg (fun v => (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) • v) h'
    simpa only [smul_smul, ← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel,
      LaurentPolynomial.T_zero, one_smul, one_mul] using this

end LusztigAlgebraB

end QuantumGroup

namespace KLRAlgebra

open QuantumGroup

/-- The identification of `ℤ[q, q⁻¹]` with `ℤ[T; T⁻¹]` sends `q ^ n` to `T ^ n`. -/
theorem laurentEquiv_symm_eq_T (n : ℤ) (s : laurentSubalgebra ℤ ℚ)
    (h : (s : RatFunc ℚ) = (RatFunc.X : RatFunc ℚ) ^ n) :
    laurentEquiv.symm s = LaurentPolynomial.T n :=
  laurentEquiv.symm_apply_eq.2 (Subtype.ext (h.trans (coe_laurentEquiv_T n).symm))

variable {I : Type u} [DecidableEq I] (G : SimpleGraph I) (k : Type v) [Field k]

/-- The homomorphism `γ` is semilinear for the identification of `ℤ[q, q⁻¹]` with
`ℤ[T; T⁻¹]`: `γ (s • x) = e (s) • γ (x)`. -/
theorem IsGamma.map_smul {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
    ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ)
    (s : laurentSubalgebra ℤ ℚ) (x : LusztigAlgebraB.integralForm (graphCartanDatum G)) :
    γ (s • x) = laurentEquiv.symm s • γ x := by
  have h := LusztigAlgebraB.map_laurent_smul_of_map_X_smul γ hγ.1 (laurentEquiv.symm s) x
  rwa [RingEquiv.apply_symm_apply] at h

omit [DecidableEq I] in
/-- A product of divided powers `θ_{i₁}^(a₁) ⋯ θ_{i_r}^(a_r)` lies in `A_f`. -/
theorem prod_dividedPower_mem_integralForm (w : List (I × ℕ)) :
    (w.map fun p => dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (LusztigAlgebraB.theta (graphCartanDatum G) p.1) p.2).prod ∈
      LusztigAlgebraB.integralForm (graphCartanDatum G) := by
  refine list_prod_mem fun z hz => ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hz
  refine Algebra.subset_adjoin ⟨p.1, p.2, ?_⟩
  show _ = dividedPowerB (_ ^ 1) _ _
  rw [pow_one]

/-- If the classes of the divided power sequences span the Grothendieck ring `K₀(R)` over
`ℤ[T; T⁻¹]`, then the homomorphism `γ` is surjective. -/
theorem IsGamma.surjective_of_span {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
    ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ)
    (hspan : Submodule.span (LaurentPolynomial ℤ)
      (Set.range (K0.divClass (graphForm G) (graphDatum (k := k) G))) = ⊤) :
    Function.Surjective γ := by
  let M : Submodule (LaurentPolynomial ℤ) (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) :=
    { carrier := Set.range γ
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
        exact ⟨x + x', map_add γ x x'⟩
      zero_mem' := ⟨0, map_zero γ⟩
      smul_mem' := by
        rintro r _ ⟨x, rfl⟩
        exact ⟨laurentEquiv r • x, by rw [hγ.map_smul, RingEquiv.symm_apply_apply]⟩ }
  have hle : Submodule.span (LaurentPolynomial ℤ)
      (Set.range (K0.divClass (graphForm G) (graphDatum (k := k) G))) ≤ M := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, rfl⟩
    exact ⟨⟨_, prod_dividedPower_mem_integralForm G w⟩, hγ.2 w _ rfl⟩
  intro y
  have hy : y ∈ M := hle (by
    rw [hspan]
    exact Submodule.mem_top)
  exact hy

end KLRAlgebra
