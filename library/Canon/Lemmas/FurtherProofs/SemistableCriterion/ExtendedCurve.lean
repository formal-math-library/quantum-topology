/-
A curve on two charts over an extension of the ground field.
-/
import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Point
import Canon.Lemmas.FurtherProofs.BundleQuotient.ChartCohomology

/-!
# A curve over an extension of the ground field

A two-chart curve over an algebraically closed field stays one over an extension if the functions on
its charts stay Dedekind domains.

## Main definitions and results

* `ClassicalLanglands.Picard.TwoChartCurve.baseChange`: the curve over the extension.
* `ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField`: its field of functions, with the parts
  of it that are regular on the charts.
-/

noncomputable section

open AlgebraicSet CurveField Polynomial TensorProduct

universe u

/-- A transcendental element stays transcendental over an extension of the ground field. -/
theorem Transcendental.one_tmul {k A : Type*} [Field k] [CommRing A] [Algebra k A] {t : A}
    (ht : Transcendental k t) (K : Type*) [Field K] [Algebra k K] :
    Transcendental K ((1 : K) ⊗ₜ[k] t) := by
  have h : LinearIndependent k fun i : ℕ ↦ t ^ i := by
    have h : (fun i : ℕ ↦ t ^ i) = (Polynomial.aeval t).toLinearMap ∘ basisMonomials k :=
      funext fun i ↦ by simp [coe_basisMonomials]
    exact h ▸ (basisMonomials k).linearIndependent.map' (Polynomial.aeval t).toLinearMap
      (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 ht))
  have h' := Module.Flat.linearIndependent_one_tmul (S := K) h
  refine transcendental_iff_injective.2 ((injective_iff_map_eq_zero _).2 fun p hp ↦ ?_)
  rw [aeval_eq_sum_range] at hp
  simp only [Algebra.TensorProduct.tmul_pow, one_pow] at hp
  ext i
  by_cases hi : i ∈ Finset.range (p.natDegree + 1)
  · exact linearIndependent_iff'.1 h' _ _ hp i hi
  · exact coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hi)

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] [IsAlgClosed k] (C : TwoChartCurve k) (K : Type u) [Field K]
  [Algebra k K]

/-- The functions on the overlap form a Dedekind domain with those on the first chart. -/
theorem isDedekindDomain_tensor [IsDedekindDomain (K ⊗[k] C.A₀)] :
    IsDedekindDomain (K ⊗[k] C.A) := by
  let _ := (C.res₀ K).toRingHom.toAlgebra
  have := C.isDomain (K := K)
  have h : IsLocalization.Away ((1 : K) ⊗ₜ[k] C.t) (K ⊗[k] C.A) := by
    refine IsLocalization.Away.mk _ ?_ (fun a ↦ ?_) fun a b h ↦
      ⟨0, by simpa using C.res₀_injective K h⟩
    · change IsUnit (C.res₀ K (1 ⊗ₜ C.t))
      rw [C.res₀_tmul_t]
      exact (C.coord K).isUnit
    · obtain ⟨n, b, hb⟩ := C.exists_pow_res₀ K a
      refine ⟨n, b, ?_⟩
      change a * C.res₀ K (1 ⊗ₜ C.t) ^ n = C.res₀ K b
      rw [C.res₀_tmul_t, mul_comm]
      exact hb.symm
  refine IsLocalization.isDedekindDomain (K ⊗[k] C.A₀) (M := .powers ((1 : K) ⊗ₜ[k] C.t)) ?_ _
  exact powers_le_nonZeroDivisors_of_noZeroDivisors fun h ↦ by
    have h' := C.res₀_tmul_t K
    rw [h, map_zero] at h'
    exact (C.coord K).ne_zero h'.symm

variable [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)]

/-- The curve over an extension of the ground field. -/
def baseChange : TwoChartCurve K :=
  have := C.isDedekindDomain_tensor K
  { A₀ := K ⊗[k] C.A₀
    A₁ := K ⊗[k] C.A₁
    A := K ⊗[k] C.A
    t := 1 ⊗ₜ C.t
    s := 1 ⊗ₜ C.s
    i₀ := C.res₀ K
    i₁ := C.res₁ K
    injective₀ := C.res₀_injective K
    injective₁ := C.res₁_injective K
    exists_pow₀ := fun a ↦ by
      obtain ⟨n, b, hb⟩ := C.exists_pow_res₀ K a
      exact ⟨n, b, by rw [C.res₀_tmul_t]; exact hb⟩
    exists_pow₁ := fun a ↦ by
      obtain ⟨n, b, hb⟩ := C.exists_pow_res₁ K a
      exact ⟨n, b, by rw [C.res₁_tmul_s]; exact hb⟩
    mul_eq_one := by rw [C.res₀_tmul_t, C.res₁_tmul_s, Units.mul_inv]
    finite₀ := finite_aeval_tensor C.finite₀ C.transcendental₀
    finite₁ := finite_aeval_tensor C.finite₁ C.transcendental₁
    transcendental₀ := C.transcendental₀.one_tmul K
    transcendental₁ := C.transcendental₁.one_tmul K }

variable {C K} {F : Type u} [Field F] [Algebra K F]

/-- The map `ψ` embeds the functions on the overlap in their field of fractions. -/
structure IsFunctionField {k : Type u} [Field k] {C : TwoChartCurve k} {K : Type u} [Field K]
    [Algebra k K] {F : Type u} [Field F] [Algebra K F] (ψ : K ⊗[k] C.A →ₐ[K] F) : Prop where
  injective : Function.Injective ψ
  exists_eq_div : ∀ z, ∃ a b, z = ψ a / ψ b

namespace IsFunctionField

variable {ψ : K ⊗[k] C.A →ₐ[K] F} (hψ : IsFunctionField ψ)

include hψ

omit [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)] in
/-- The field of functions is a field of fractions of the functions on the overlap. -/
theorem isFractionRing :
    letI := ψ.toRingHom.toAlgebra
    IsFractionRing (K ⊗[k] C.A) F :=
  let _ := ψ.toRingHom.toAlgebra
  have := C.isDomain (K := K)
  have : FaithfulSMul (K ⊗[k] C.A) F := (faithfulSMul_iff_algebraMap_injective _ F).2 hψ.injective
  .of_field _ F hψ.exists_eq_div

/-- The field of functions is a curve field. -/
theorem isCurveField : IsCurveField K F :=
  let _ : Algebra (C.baseChange K).A F := ψ.toRingHom.toAlgebra
  have : IsScalarTower K (C.baseChange K).A F := .of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
  have : IsFractionRing (C.baseChange K).A F := hψ.isFractionRing
  (C.baseChange K).isCurveField F

/-- The coordinate is transcendental. -/
theorem transcendental : Transcendental K (ψ (C.coord K)) :=
  let _ : Algebra (C.baseChange K).A F := ψ.toRingHom.toAlgebra
  have : IsScalarTower K (C.baseChange K).A F := .of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
  have : IsFractionRing (C.baseChange K).A F := hψ.isFractionRing
  C.res₀_tmul_t K ▸ (C.baseChange K).transcendental_coordField F

variable [IsAlgClosed K]

/-- The functions on the first chart. -/
theorem mem_range_iff₀ (z : F) :
    z ∈ Set.range (fun b ↦ ψ (C.res₀ K b)) ↔ IsRegularAway K (ψ (C.coord K)) z :=
  let _ : Algebra (C.baseChange K).A F := ψ.toRingHom.toAlgebra
  have : IsScalarTower K (C.baseChange K).A F := .of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
  have : IsFractionRing (C.baseChange K).A F := hψ.isFractionRing
  have := hψ.isCurveField
  C.res₀_tmul_t K ▸ (C.baseChange K).mem_range_iff₀ F z

/-- The functions on the second chart. -/
theorem mem_range_iff₁ (z : F) :
    z ∈ Set.range (fun b ↦ ψ (C.res₁ K b)) ↔ IsRegularAway K (ψ (C.coord K))⁻¹ z :=
  let _ : Algebra (C.baseChange K).A F := ψ.toRingHom.toAlgebra
  have : IsScalarTower K (C.baseChange K).A F := .of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
  have : IsFractionRing (C.baseChange K).A F := hψ.isFractionRing
  have := hψ.isCurveField
  C.res₀_tmul_t K ▸ (C.baseChange K).mem_range_iff₁ F z

/-- The functions on the overlap. -/
theorem mem_range_iff (z : F) : z ∈ Set.range ψ ↔
    ∀ x : Place K F, ψ (C.coord K) ∈ x.ring → (ψ (C.coord K))⁻¹ ∈ x.ring → z ∈ x.ring :=
  let _ : Algebra (C.baseChange K).A F := ψ.toRingHom.toAlgebra
  have : IsScalarTower K (C.baseChange K).A F := .of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
  have : IsFractionRing (C.baseChange K).A F := hψ.isFractionRing
  have := hψ.isCurveField
  C.res₀_tmul_t K ▸ (C.baseChange K).mem_range_iff F z

end IsFunctionField

end ClassicalLanglands.Picard.TwoChartCurve
