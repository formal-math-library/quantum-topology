import Canon.KLR.GrothendieckRing
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The grading of the Grothendieck ring of the algebras `R(ν)` by `ℕ[I]`, and its counit

The summands `K₀(R(ν))` of `K₀(R) = ⨁_ν K₀(R(ν))` are indexed by multisets `ν` of vertices; read
through `Finsupp.toMultiset` they are indexed by `ℕ[I] = I →₀ ℕ`, and they make `K₀(R)` a graded
algebra over `ℤ[q, q⁻¹]` (`KLRAlgebra.K0.gradedAlgebra`). Over a field `k`, where `R(0) = k`, the
graded dimension of the component in `K₀(R(0))` is a homomorphism of algebras
`K₀(R) → ℤ[q, q⁻¹]` (`KLRAlgebra.K0.counit`).
-/

universe u v

open scoped DirectSum

open LaurentPolynomial

namespace KLRAlgebra.K0

section Grading

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] [DecidableEq I]

/-- An element of the summand `K₀(R(μ))` lies in the summand `K₀(R(μ'))` for `μ = μ'`. -/
theorem lof_mem_range {μ μ' : Multiset I} (h : μ = μ') (x : K₀ c Q μ) :
    DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) μ x ∈
      LinearMap.range (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) μ') := by
  subst h
  exact ⟨x, rfl⟩

/-- The summands `K₀(R(ν))`, for `ν` in `ℕ[I]`, are multiplicative: the unit lies in `K₀(R(0))`
and the product of `K₀(R(ν))` and `K₀(R(ν'))` lies in `K₀(R(ν + ν'))`. -/
theorem gradedMonoid_range_lof : SetLike.GradedMonoid fun ν : I →₀ ℕ =>
    LinearMap.range (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (Finsupp.toMultiset ν)) where
  one_mem := lof_mem_range c Q (map_zero Finsupp.toMultiset).symm GradedMonoid.GOne.one
  mul_mem := by
    rintro ν ν' _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_mul_of,
      ← DirectSum.lof_eq_of ℤ[T;T⁻¹]]
    exact lof_mem_range c Q (map_add Finsupp.toMultiset ν ν').symm _

/-- The summands `K₀(R(ν))`, for `ν` in `ℕ[I]`, make `K₀(R) = ⨁_ν K₀(R(ν))` a graded algebra over
`ℤ[q, q⁻¹]`. -/
@[instance_reducible]
noncomputable def gradedAlgebra : GradedAlgebra fun ν : I →₀ ℕ =>
    LinearMap.range (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (Finsupp.toMultiset ν)) :=
  letI := gradedMonoid_range_lof c Q
  { toGradedMonoid := gradedMonoid_range_lof c Q
    toDecomposition := DirectSum.Decomposition.ofLinearMap _
      (DirectSum.toModule ℤ[T;T⁻¹] (Multiset I) _ fun μ =>
        DirectSum.lof ℤ[T;T⁻¹] (I →₀ ℕ)
            (fun ν : I →₀ ℕ => LinearMap.range (DirectSum.lof ℤ[T;T⁻¹] (Multiset I)
              (K₀ c Q) (Finsupp.toMultiset ν))) (Multiset.toFinsupp μ) ∘ₗ
          (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) μ).codRestrict _
            fun x => lof_mem_range c Q (Multiset.toFinsupp_toMultiset μ).symm x)
      (by
        refine DirectSum.linearMap_ext _ fun μ => LinearMap.ext fun x => ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.toModule_lof,
          LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
          DirectSum.lof_eq_of ℤ[T;T⁻¹] (I →₀ ℕ), DirectSum.coeLinearMap_of]
        rfl)
      (by
        refine DirectSum.linearMap_ext _ fun ν => LinearMap.ext fun z => ?_
        obtain ⟨_, x, rfl⟩ := z
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
          DirectSum.lof_eq_of ℤ[T;T⁻¹] (I →₀ ℕ), DirectSum.coeLinearMap_of,
          ← DirectSum.lof_eq_of ℤ[T;T⁻¹] (I →₀ ℕ), DirectSum.toModule_lof,
          LinearMap.comp_apply]
        have key : ∀ (ν' : I →₀ ℕ) (_ : ν' = ν)
            (z : LinearMap.range (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q)
              (Finsupp.toMultiset ν')))
            (z' : LinearMap.range (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q)
              (Finsupp.toMultiset ν))), (z : ⨁ ν, K₀ c Q ν) = z' →
            DirectSum.lof ℤ[T;T⁻¹] (I →₀ ℕ)
              (fun ν : I →₀ ℕ => LinearMap.range (DirectSum.lof ℤ[T;T⁻¹]
                (Multiset I) (K₀ c Q) (Finsupp.toMultiset ν))) ν' z =
            DirectSum.lof ℤ[T;T⁻¹] (I →₀ ℕ)
              (fun ν : I →₀ ℕ => LinearMap.range (DirectSum.lof ℤ[T;T⁻¹]
                (Multiset I) (K₀ c Q) (Finsupp.toMultiset ν))) ν z' := by
          rintro ν' rfl z z' h
          rw [Subtype.ext h]
        exact key _ (Finsupp.toMultiset_toFinsupp ν) _ _ rfl) }

end Grading

section Counit

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] [DecidableEq I]

/-- An element `x` of the summand `K₀(R(0))` of `K₀(R)` is the multiple `gdim x • 1` of the
unit. -/
theorem of_zero_eq_gdim_smul_one (x : K₀ c Q (0 : Multiset I)) :
    DirectSum.of (K₀ c Q) 0 x = gdim c Q x • (1 : ⨁ ν, K₀ c Q ν) := by
  conv_lhs => rw [← gdim_smul_one c Q x]
  rw [← DirectSum.lof_eq_of ℤ[T;T⁻¹], map_smul]
  rfl

/-- The graded dimension of the component in `K₀(R(0))` of a multiple `r • 1` of the unit is
`r`. -/
theorem gdim_component_smul_one (r : ℤ[T;T⁻¹]) :
    gdim c Q (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0
      (r • (1 : ⨁ ν, K₀ c Q ν))) = r := by
  have h1 : DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0 (1 : ⨁ ν, K₀ c Q ν) =
      one c Q := DirectSum.of_eq_same (0 : Multiset I) (one c Q)
  rw [map_smul, map_smul, h1, gdim_one, smul_eq_mul, mul_one]

/-- The graded dimension of the component in `K₀(R(0))` is multiplicative on `K₀(R)`. -/
theorem gdim_component_mul (x y : ⨁ ν, K₀ c Q ν) :
    gdim c Q (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0 (x * y)) =
      gdim c Q (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0 x) *
        gdim c Q (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0 y) := by
  induction x using DirectSum.induction_on with
  | zero => rw [zero_mul, map_zero, map_zero, zero_mul]
  | add x x' hx hx' => rw [add_mul, map_add, map_add, hx, hx', map_add, map_add, add_mul]
  | of ν a =>
    induction y using DirectSum.induction_on with
    | zero => rw [mul_zero, map_zero, map_zero, mul_zero]
    | add y y' hy hy' => rw [mul_add, map_add, map_add, hy, hy', map_add, map_add, mul_add]
    | of ν' b =>
      by_cases h0 : ν = 0 ∧ ν' = 0
      · obtain ⟨rfl, rfl⟩ := h0
        rw [of_zero_eq_gdim_smul_one, of_zero_eq_gdim_smul_one, smul_mul_smul_comm, mul_one,
          gdim_component_smul_one, gdim_component_smul_one, gdim_component_smul_one]
      · have hne : ν + ν' ≠ 0 := fun h => h0 (add_eq_zero.1 h)
        have h1 : DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0
            (DirectSum.of (K₀ c Q) ν a * DirectSum.of (K₀ c Q) ν' b) = 0 := by
          rw [DirectSum.of_mul_of]
          exact DirectSum.of_eq_of_ne _ _ _ hne.symm
        rw [h1, map_zero]
        by_cases hν : ν = 0
        · have hν' : ν' ≠ 0 := fun h => h0 ⟨hν, h⟩
          have h2 : DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0
              (DirectSum.of (K₀ c Q) ν' b) = 0 := DirectSum.of_eq_of_ne _ _ _ hν'.symm
          rw [h2, map_zero, mul_zero]
        · have h2 : DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0
              (DirectSum.of (K₀ c Q) ν a) = 0 := DirectSum.of_eq_of_ne _ _ _ (Ne.symm hν)
          rw [h2, map_zero, zero_mul]

/-- The counit of `K₀(R)`: the homomorphism of algebras to `ℤ[q, q⁻¹]` taking the graded
dimension of the component in `K₀(R(0))`, where `R(0) = k`. -/
noncomputable def counit : (⨁ ν, K₀ c Q ν) →ₐ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  AlgHom.ofLinearMap (gdim c Q ∘ₗ DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0)
    (by
      have h := gdim_component_smul_one c Q (1 : ℤ[T;T⁻¹])
      rwa [one_smul] at h)
    (gdim_component_mul c Q)

/-- The counit takes the graded dimension of the component in `K₀(R(0))`. -/
theorem counit_apply (x : ⨁ ν, K₀ c Q ν) :
    counit c Q x = gdim c Q (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0 x) :=
  rfl

/-- The counit vanishes on the summand `K₀(R(ν))` for `ν ≠ 0`. -/
theorem counit_lof_of_ne {ν : Multiset I} (hν : ν ≠ 0) (x : K₀ c Q ν) :
    counit c Q (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν x) = 0 := by
  have h : DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) 0
      (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν x) = 0 :=
    DirectSum.of_eq_of_ne _ _ _ (Ne.symm hν)
  rw [counit_apply, h, map_zero]

end Counit

end KLRAlgebra.K0
