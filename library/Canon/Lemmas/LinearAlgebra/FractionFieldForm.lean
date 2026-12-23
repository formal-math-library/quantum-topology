/-
Bases and semilinear forms over the fraction field of a domain.
-/
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Bases and semilinear forms over the fraction field

Elements of a module over a domain can give a basis over the fraction field.  Together with a
functional for each of them they define a semilinear form over that field.

## Main results

* `TensorProduct.exists_basis_eq`: the basis of a family.
* `TensorProduct.exists_form_eq`: the form of a family of functionals.
* `Submodule.exists_smul_eq_sum_of_mem_span`: common denominators.
-/

open scoped TensorProduct nonZeroDivisors

/-- **Common denominators.**  An element of the span of finitely many elements over the fraction
field has a multiple that is a combination of them over the domain. -/
theorem Submodule.exists_smul_eq_sum_of_mem_span {L K V ι : Type*} [CommRing L] [IsDomain L]
    [Field K] [Algebra L K] [IsFractionRing L K] [AddCommGroup V] [Module K V] [Module L V]
    [IsScalarTower L K V] [Fintype ι] {v : ι → V} {x : V} (hx : x ∈ span K (Set.range v)) :
    ∃ (c : L) (b : ι → L), c ≠ 0 ∧ c • x = ∑ i, b i • v i := by
  obtain ⟨r, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hx
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite L⁰ r
  choose b hb using hc
  refine ⟨c, b, nonZeroDivisors.coe_ne_zero c, ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← algebraMap_smul K (b i), hb, smul_assoc]

/-- **The basis of a family.**  Elements of a module that are independent, and of which every
element has a multiple that is a combination, are a basis over the fraction field. -/
theorem TensorProduct.exists_basis_eq {L K M : Type*} [CommRing L] [IsDomain L] [Field K]
    [Algebra L K] [IsFractionRing L K] [AddCommGroup M] [Module L M] {k : ℕ} {v : Fin k → M}
    (hv : LinearIndependent L fun i => (1 : K) ⊗ₜ[L] v i)
    (hspan : ∀ x : M, ∃ (c : L) (b : Fin k → L), c ≠ 0 ∧
      c • (1 : K) ⊗ₜ[L] x = ∑ i, b i • (1 : K) ⊗ₜ[L] v i) :
    ∃ e : Module.Basis (Fin k) K (K ⊗[L] M), ∀ i, e i = 1 ⊗ₜ v i := by
  have hli : LinearIndependent K fun i => (1 : K) ⊗ₜ[L] v i := hv.localization K L⁰
  have htop : ⊤ ≤ Submodule.span K (Set.range fun i => (1 : K) ⊗ₜ[L] v i) := fun x _ => by
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | tmul r x =>
      obtain ⟨c, b, hc, h⟩ := hspan x
      have hc' : algebraMap L K c ≠ 0 := fun h0 =>
        hc (IsFractionRing.injective L K (h0.trans (map_zero _).symm))
      have : r ⊗ₜ[L] x = (r * (algebraMap L K c)⁻¹) • c • (1 : K) ⊗ₜ[L] x := by
        rw [← algebraMap_smul K c, smul_smul, mul_assoc, inv_mul_cancel₀ hc', mul_one,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this, h]
      refine Submodule.smul_mem _ _ (sum_mem fun i _ => ?_)
      rw [← algebraMap_smul K (b i)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Module.Basis.mk hli htop, Module.Basis.mk_apply hli htop⟩

/-- **The form of a family of functionals.**  Functionals `fᵢ` of a module, one for every member of
a basis over a larger field, define a form that is semilinear in the first argument and has the
value `fᵢ x` at the `i`-th member and `x`. -/
theorem TensorProduct.exists_form_eq {L K M : Type*} [CommRing L] [Field K] [Algebra L K]
    [AddCommGroup M] [Module L M] (σ : K →+* K) {k : ℕ} (e : Module.Basis (Fin k) K (K ⊗[L] M))
    (f : Fin k → Module.Dual L M) :
    ∃ B : K ⊗[L] M →ₛₗ[σ] K ⊗[L] M →ₗ[K] K,
      ∀ i x, B (e i) (1 ⊗ₜ x) = algebraMap L K (f i x) := by
  let g : Fin k → (K ⊗[L] M →ₗ[K] K) := fun i => (Algebra.linearMap L K ∘ₗ f i).liftBaseChange K
  refine ⟨
    { toFun x := ∑ i, σ (e.repr x i) • g i
      map_add' x y := by
        simp only [map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' r x := by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, mul_smul, Finset.smul_sum] },
    fun i x => ?_⟩
  change (∑ j, σ (e.repr (e i) j) • g j) (1 ⊗ₜ x) = _
  rw [Finset.sum_eq_single i, e.repr_self, Finsupp.single_eq_same, map_one, one_smul]
  · exact (LinearMap.liftBaseChange_tmul ..).trans (one_smul _ _)
  · intro j _ hj
    rw [e.repr_self, Finsupp.single_eq_of_ne hj, map_zero, zero_smul]
  · simp

/-- A semilinear form respects relations with coefficients in a subring. -/
theorem LinearMap.map_algebraMap_mul_eq_sum {R K V ι : Type*} [CommRing R] [CommRing K]
    [Algebra R K] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V] [Fintype ι]
    {σ : K →+* K} (B : V →ₛₗ[σ] V →ₗ[K] K) {c : R} {b : ι → R} {x : V} {v : ι → V}
    (h : c • x = ∑ i, b i • v i) (y : V) :
    σ (algebraMap R K c) * B x y = ∑ i, σ (algebraMap R K (b i)) * B (v i) y := by
  have h1 := congrArg (fun x => B x y) h
  simp only [← algebraMap_smul K c, ← algebraMap_smul K (b _), map_sum, map_smulₛₗ,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h1
  exact h1

/-- A functional vanishes on the elements that become zero over a larger ring. -/
theorem TensorProduct.dual_eq_zero {R K M : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [FaithfulSMul R K] [AddCommGroup M] [Module R M] {x : M} (h : (1 : K) ⊗ₜ[R] x = 0)
    (f : Module.Dual R M) : f x = 0 := by
  refine FaithfulSMul.algebraMap_injective R K ?_
  have h1 := congrArg (TensorProduct.rid R K ∘ f.lTensor K) h
  simpa [Algebra.algebraMap_eq_smul_one] using h1
