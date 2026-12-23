/-
The top component of a perfect balanced form and the denominator of a weight system.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Contravariant.Top

/-!
# The top component of a perfect form

Let the possible top components at `i` of a module `N` be the multiples of one form `p` with a value
`1`.  A balanced form `c` on `N` has the top component `a p ⊗ p` for some `a` in `H`.  If `N` has a
finite basis over `R` with a dual basis for `c`, then `a` divides the denominator at `i`: the
quotient is the value of `p ⊗ p` at the sum of the products of dual elements.

## Main results

* `WeightSystem.mul_sum_eq_denom`: the quotient.
-/

open TensorProduct

namespace FurtherTheory.GinzburgKazhdan.WeightSystem

variable {R H O W L : Type*} [CommRing R] [CommRing H] [Algebra R H] [CommRing O] [Algebra R O]
  [Group W] [MulSemiringAction W H] [SMulCommClass W R H] [Fintype W] [LinearOrder L]
  [LocallyFiniteOrderBot L] [IsDomain H] {S : WeightSystem R H O W L} {N : Type*} [AddCommGroup N]
  [Module R N] [Module O N] [IsScalarTower R O N] {i : L} {p : N →ₗ[R] H} (hp : S.IsTopForm i p)
  {v : N} (hv : p v = 1) (c : N ⊗[O] N →ₗ[R] R)

include hv in
/-- The top component of a balanced form is a multiple of the square of the extremal form. -/
theorem exists_hasTop_smul_tensorForm
    (hNi : ∀ z : N →ₗ[R] R, extendForm H z ∈ weightForms N (S.weights (Finset.Iic i)))
    (hpi : ∀ q, S.IsTopForm i q → ∃ a : H, q = a • p) :
    ∃ a : H, S.HasTop i (extendForm H c) (a • tensorForm hp.1 hp.1) := by
  obtain ⟨ξ, -, -, -, hξ, -⟩ := S.exists_wall i
  have hc : extendForm H c ∈ weightForms (N ⊗[O] N) (S.weights (Finset.Iic i)) :=
    mem_weightForms_of_forall_slice (hξ 0) fun w ↦
      hNi (pullForm ((TensorProduct.mk O N N).flip w) c)
  obtain ⟨τ, hτ⟩ := S.exists_hasTop hc
  exact ⟨_, hp.eq_smul_tensorForm hv hpi hτ.isTopForm ▸ hτ⟩

variable {c}

include hv in
/-- **The denominator.**  It is the product of the coefficient of the top component of a perfect
form and the value of the square of the extremal form at the dual bases. -/
theorem mul_sum_eq_denom {a : H} (ha : S.HasTop i (extendForm H c) (a • tensorForm hp.1 hp.1))
    {κ : Type*} [Fintype κ] (b : Module.Basis κ R N) {b' : κ → N}
    (hb : ∀ j u, c (b' j ⊗ₜ u) = b.repr u j) : a * ∑ j, p (b j) * p (b' j) = S.denom i := by
  have h1 : S.HasTop i p (S.denom i • p) :=
    ⟨Submodule.smul_mem _ _ hp.1, by rw [sub_self]; exact zero_mem _⟩
  have h2 := hasTop_sum Finset.univ fun j _ ↦
    (ha.pull (TensorProduct.mk O N N (b' j))).smul (p (b j))
  have h3 : ∑ j, p (b j) • pullForm (TensorProduct.mk O N N (b' j)) (extendForm H c) = p := by
    refine LinearMap.ext fun u ↦ ?_
    conv_rhs => rw [← b.sum_repr u]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, pullForm_apply, TensorProduct.mk_apply,
      extendForm_apply, hb, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ (mul_comm _ _).trans (Algebra.smul_def _ _).symm
  rw [h3] at h2
  have h := LinearMap.congr_fun (h2.unique h1) v
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, pullForm_apply, TensorProduct.mk_apply,
    tensorForm_tmul, hv, mul_one, smul_eq_mul] at h
  rw [← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

include hv in
/-- If the coefficient of the top component of a balanced form is invertible in `R`, the extremal
form is itself a top component. -/
theorem exists_hasTop_of_mul_eq_one {a : H}
    (ha : S.HasTop i (extendForm H c) (a • tensorForm hp.1 hp.1)) {r : R}
    (hr : algebraMap R H r * a = 1) : ∃ z : N →ₗ[R] R, S.HasTop i (extendForm H z) p := by
  refine ⟨r • pullForm (TensorProduct.mk O N N v) c, ?_⟩
  convert (ha.pull (TensorProduct.mk O N N v)).smul (algebraMap R H r) using 1
  · exact LinearMap.ext fun u ↦ by simp
  · exact LinearMap.ext fun u ↦ by simp [hv, ← smul_mul_assoc, Algebra.smul_def r a, hr]

end FurtherTheory.GinzburgKazhdan.WeightSystem
