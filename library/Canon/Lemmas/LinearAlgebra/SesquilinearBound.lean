import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Injective linear maps are bounded below for sesquilinear forms

A sesquilinear form over `ℂ` whose diagonal values are real is Hermitian, so a positive definite
one is an inner product.  On a finite-dimensional space this gives the estimate used for the
trace norms of a unitary module category: an injective linear map `L` satisfies
`re b(x, x) ≤ K * re b'(L x, L x)` for every sesquilinear form `b` on the source and every
positive definite sesquilinear form `b'` on the target.

## Main results

* `TensorCat.conj_apply_eq_of_forall_im_eq_zero`: polarisation.
* `TensorCat.exists_forall_re_le_mul_re_of_injective`: the estimate.
-/

open scoped ComplexOrder ComplexConjugate

namespace TensorCat

variable {V V' : Type*} [AddCommGroup V] [Module ℂ V]

/-- Polarisation: a sesquilinear form over `ℂ` with real values on the diagonal is Hermitian. -/
theorem conj_apply_eq_of_forall_im_eq_zero (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (h : ∀ x, (b x x).im = 0) (x y : V) : conj (b y x) = b x y := by
  have e₁ : b (x + y) (x + y) = b x x + b x y + b y x + b y y := by
    simp only [map_add, LinearMap.add_apply]; ring
  have e₂ : b (x + Complex.I • y) (x + Complex.I • y) =
      b x x + Complex.I * b x y - Complex.I * b y x + b y y := by
    simp only [map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
      map_smul, smul_eq_mul, Complex.conj_I]
    linear_combination -(b y y) * Complex.I_mul_I
  have h₁ := h (x + y)
  have h₂ := h (x + Complex.I • y)
  have hx := h x
  have hy := h y
  rw [e₁] at h₁
  rw [e₂] at h₂
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_add] at h₁ h₂
  apply Complex.ext
  · rw [Complex.conj_re]; linarith
  · rw [Complex.conj_im]; linarith

/-- The inner product on the source of an injective linear map `L` pulled back from a positive
definite sesquilinear form `b'` on its target: `⟪x, y⟫ = b' (L x) (L y)`. -/
@[instance_reducible]
noncomputable def pullbackCore [AddCommGroup V'] [Module ℂ V'] (b' : V' →ₗ⋆[ℂ] V' →ₗ[ℂ] ℂ)
    (hb' : ∀ x, 0 ≤ b' x x) (hdef : ∀ x, b' x x = 0 → x = 0) (L : V →ₗ[ℂ] V')
    (hL : Function.Injective L) :
    InnerProductSpace.Core ℂ V where
  inner x y := b' (L x) (L y)
  conj_inner_symm x y :=
    conj_apply_eq_of_forall_im_eq_zero b' (fun z => (Complex.nonneg_iff.1 (hb' z)).2.symm) _ _
  re_inner_nonneg x := (Complex.nonneg_iff.1 (hb' _)).1
  add_left x y z := by simp
  smul_left x y r := by simp
  definite x hx := hL (by simpa using hdef _ hx)

/-- An injective linear map `L` from a finite-dimensional complex vector space is bounded below:
for a sesquilinear form `b` on the source and a positive definite sesquilinear form `b'` on the
target there is a constant `K ≥ 0` with `re b(x, x) ≤ K * re b'(L x, L x)` for all `x`. -/
theorem exists_forall_re_le_mul_re_of_injective [FiniteDimensional ℂ V] [AddCommGroup V']
    [Module ℂ V'] (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (b' : V' →ₗ⋆[ℂ] V' →ₗ[ℂ] ℂ)
    (hb' : ∀ x, 0 ≤ b' x x) (hdef : ∀ x, b' x x = 0 → x = 0)
    (L : V →ₗ[ℂ] V') (hL : Function.Injective L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, (b x x).re ≤ K * (b' (L x) (L x)).re := by
  let cd : InnerProductSpace.Core ℂ V := pullbackCore b' hb' hdef L hL
  let _ : NormedAddCommGroup V := @InnerProductSpace.Core.toNormedAddCommGroup ℂ V _ _ _ cd
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore cd.toCore
  let e := stdOrthonormalBasis ℂ V
  refine ⟨∑ i, ∑ j, ‖b (e i) (e j)‖,
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _, fun x => ?_⟩
  have hx : ‖x‖ ^ 2 = (b' (L x) (L x)).re := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x
  have hc : ∀ i, ‖inner ℂ (e i) x‖ ≤ ‖x‖ := fun i => by
    simpa using norm_inner_le_norm (𝕜 := ℂ) (e i) x
  have hrepr : b x x = ∑ i, ∑ j, conj (inner ℂ (e i) x) * (inner ℂ (e j) x * b (e i) (e j)) := by
    conv_lhs => rw [← e.sum_repr' x]
    simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
      map_smul, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  calc (b x x).re ≤ ‖b x x‖ := Complex.re_le_norm _
    _ ≤ ∑ i, ∑ j, ‖x‖ * (‖x‖ * ‖b (e i) (e j)‖) := by
        rw [hrepr]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, norm_mul, RCLike.norm_conj]
        gcongr
        · exact hc i
        · exact hc j
    _ = (∑ i, ∑ j, ‖b (e i) (e j)‖) * (b' (L x) (L x)).re := by
        rw [← hx, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring

end TensorCat
