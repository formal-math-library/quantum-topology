import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Functions with values in a finite extension of the `ℓ`-adic numbers

The continuous functions on a compact space with values in a finite extension of `ℚ_ℓ` are the sums
of products of continuous functions to `ℤ_ℓ` with constants.

## Main definitions

* `tensorToFunction`: the products of functions to `ℤ_ℓ` with constants.

## Main results

* `injective_tensorToFunction`, `exists_tensorToFunction_eq`: the tensor product of the functions to
  `ℤ_ℓ` with the constants consists of functions.
-/

open TensorProduct

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime] {U : Type*} [TopologicalSpace U]

variable (ℓ U) in
/-- The products of continuous functions to the `ℓ`-adic integers with constants in the algebraic
closure of `ℚ_ℓ`. -/
noncomputable def tensorToFunction : C(U, ℤ_[ℓ]) ⊗[ℤ_[ℓ]] PadicAlgCl ℓ →ₗ[ℤ_[ℓ]] U → PadicAlgCl ℓ :=
  TensorProduct.lift
    { toFun g := LinearMap.pi fun x ↦ LinearMap.lsmul ℤ_[ℓ] (PadicAlgCl ℓ) (g x)
      map_add' g g' := by ext; simp
      map_smul' c g := by ext; simp [mul_smul] }

/-- A pure tensor goes to the constant multiplied by the continuous function. -/
theorem tensorToFunction_tmul (g : C(U, ℤ_[ℓ])) (a : PadicAlgCl ℓ) (x : U) :
    tensorToFunction ℓ U (g ⊗ₜ a) x = g x • a := rfl

/-- An element of the tensor product is determined by the function. -/
theorem injective_tensorToFunction : Function.Injective (tensorToFunction ℓ U) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht ↦ ?_
  obtain ⟨n, g, a, rfl⟩ := TensorProduct.exists_sum_tmul_eq t
  let Λ := Submodule.span ℤ_[ℓ] (Set.range a)
  have : Module.Finite ℤ_[ℓ] Λ := .span_of_finite _ (Set.finite_range a)
  have : Module.IsTorsionFree ℤ_[ℓ] (PadicAlgCl ℓ) := .trans_faithfulSMul _ ℚ_[ℓ] _
  let e := Module.Free.chooseBasis ℤ_[ℓ] Λ
  let b (i) : Λ := ⟨a i, Submodule.subset_span ⟨i, rfl⟩⟩
  have h (k) : ∑ i, e.repr (b i) k • g i = 0 := by
    ext x
    have h₁ : ∑ i, g i x • b i = 0 := by
      refine Subtype.ext ?_
      simpa [b, tensorToFunction_tmul] using congrFun ht x
    have := congrArg (e.repr · k) h₁
    simpa [mul_comm] using this
  have h' (i) : a i = ∑ k, e.repr (b i) k • (e k : PadicAlgCl ℓ) := by
    refine (congrArg Subtype.val (e.sum_repr (b i)).symm).trans ?_
    rw [Submodule.coe_sum]
    rfl
  simp_rw [h', TensorProduct.tmul_sum, ← TensorProduct.smul_tmul]
  rw [Finset.sum_comm]
  simp_rw [← TensorProduct.sum_tmul, h, TensorProduct.zero_tmul, Finset.sum_const_zero]

/-- Continuous functions on a compact space with values in one finite extension of `ℚ_ℓ` are sums of
products of functions to the `ℓ`-adic integers with constants. -/
theorem exists_tensorToFunction_eq [CompactSpace U] {f : U → PadicAlgCl ℓ} (hf : Continuous f)
    {E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)} [FiniteDimensional ℚ_[ℓ] E] (hE : ∀ x, f x ∈ E) :
    ∃ t, tensorToFunction ℓ U t = f := by
  let e := Module.finBasis ℚ_[ℓ] E
  let f' (x : U) : E := ⟨f x, hE x⟩
  have hf' : Continuous f' := hf.subtype_mk hE
  have : ContinuousSMul ℚ_[ℓ] E := inferInstance
  have hc (i) : Continuous fun x ↦ e.repr (f' x) i :=
    (LinearMap.continuous_of_finiteDimensional (e.coord i)).comp hf'
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_pi hc).continuousOn
  have hC' (i) (x : U) : ‖e.repr (f' x) i‖ ≤ max C 1 :=
    ((norm_le_pi_norm (fun i ↦ e.repr (f' x) i) i).trans (hC x trivial)).trans (le_max_left _ _)
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt ℓ
    (inv_pos.2 (zero_lt_one.trans_le (le_max_right C 1)))
  have hm' (i) (x : U) : ‖(ℓ : ℚ_[ℓ]) ^ m * e.repr (f' x) i‖ ≤ 1 := by
    rw [norm_mul, Padic.norm_p_pow]
    exact (mul_le_mul hm.le (hC' i x) (norm_nonneg _) (by positivity)).trans
      (inv_mul_cancel₀ (by positivity)).le
  let g (i) : C(U, ℤ_[ℓ]) := ⟨fun x ↦ ⟨(ℓ : ℚ_[ℓ]) ^ m * e.repr (f' x) i, hm' i x⟩,
    (continuous_const.mul (hc i)).subtype_mk _⟩
  refine ⟨∑ i, g i ⊗ₜ (((ℓ : ℚ_[ℓ]) ^ m)⁻¹ • (e i : PadicAlgCl ℓ)), funext fun x ↦ ?_⟩
  rw [map_sum, Finset.sum_apply]
  refine Eq.trans ?_ (congrArg Subtype.val (e.sum_repr (f' x)))
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : ((ℓ : ℚ_[ℓ]) ^ m * e.repr (f' x) i) • (((ℓ : ℚ_[ℓ]) ^ m)⁻¹ • (e i : PadicAlgCl ℓ)) =
      e.repr (f' x) i • (e i : PadicAlgCl ℓ) := by
    rw [smul_smul, mul_right_comm, mul_inv_cancel₀, one_mul]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne ℓ))
  exact h

end ComparisonTheorems.GeometricCanonicalBasis
