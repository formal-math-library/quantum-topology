/-
Balanced forms from pairs of forms, by the Bezout polynomial of an operator.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Forms.Tensor
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.LinearAlgebra.Lagrange

/-!
# Bezout products

Let `ξ` be an operator with pairwise different eigenvalues at the characters of a finite set `F`
stable under `W`, and let `f` be the polynomial with these eigenvalues as roots.  The polynomial
`(f x - f y) / (x - y)` has coefficients in `R` and turns the product of a form on `A` and a form
on `B` with weights in `F` into a form on `A ⊗[O] B`.
-/

noncomputable section

open TensorProduct Polynomial

namespace FurtherTheory.GinzburgKazhdan

variable {R H O W L : Type*} [CommRing R] [CommRing H] [Algebra R H] [CommRing O] [Algebra R O]

/-- The value at `(r, s)` of the polynomial `(p x - p y) / (x - y)`. -/
def bezoutValue (p : H[X]) (r s : H) : H :=
  ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * ∑ i ∈ Finset.range k, r ^ i * s ^ (k - 1 - i)

/-- The defining property of the Bezout polynomial. -/
theorem bezoutValue_mul (p : H[X]) (r s : H) :
    bezoutValue p r s * (r - s) = p.eval r - p.eval s := by
  rw [bezoutValue, Finset.sum_mul, eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, (Commute.all r s).geom_sum₂_mul, mul_sub]

/-- The Bezout polynomial on the diagonal. -/
theorem bezoutValue_self (p : H[X]) (r : H) : bezoutValue p r r = p.derivative.eval r := by
  rw [bezoutValue, derivative_eval, sum_over_range _ (by simp)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [geom_sum₂_self, mul_assoc]

section

variable [Group W] [MulSemiringAction W H] [SMulCommClass W R H] [Algebra.IsInvariant R H W]

open scoped Classical in
/-- The polynomial with the eigenvalues of an operator at a stable set of characters as roots has
coefficients in the invariants. -/
theorem exists_map_eq_nodal {F : Finset (O →ₐ[R] H)} (hF : ∀ w : W, F.image (conjChar w) = F)
    (ξ : O) : ∃ p : R[X], p.map (algebraMap R H) = Lagrange.nodal F fun χ ↦ χ ξ := by
  rw [← mem_lifts, lifts_iff_coeff_lifts]
  intro n
  refine Algebra.IsInvariant.isInvariant (G := W) _ fun w ↦ ?_
  have h : (Lagrange.nodal F fun χ ↦ χ ξ).map (MulSemiringAction.toRingHom W H w) =
      Lagrange.nodal F fun χ ↦ χ ξ := by
    conv_rhs => rw [← hF w]
    rw [Lagrange.nodal_eq, Lagrange.nodal_eq, Finset.prod_image (conjChar_injective w).injOn,
      Polynomial.map_prod]
    exact Finset.prod_congr rfl fun χ _ ↦ by simp
  conv_rhs => rw [← h]
  rw [coeff_map, MulSemiringAction.toRingHom_apply]

variable [IsDomain H] [FaithfulSMul R H]
  {A B : Type*} [AddCommGroup A] [Module R A] [Module O A] [IsScalarTower R O A]
  [AddCommGroup B] [Module R B] [Module O B] [IsScalarTower R O B]

open scoped Classical in
/-- The Bezout product of two forms with given components. -/
theorem exists_bezoutForm {F : Finset (O →ₐ[R] H)} (hF : ∀ w : W, F.image (conjChar w) = F)
    {ξ : O} (hξ : Set.InjOn (fun χ : O →ₐ[R] H ↦ χ ξ) F) {a : A →ₗ[R] R} {b : B →ₗ[R] R}
    {d d' : H} (hd : d ≠ 0) (hd' : d' ≠ 0) {y : (O →ₐ[R] H) → A →ₗ[R] H}
    {y' : (O →ₐ[R] H) → B →ₗ[R] H} (hy : ∀ χ, y χ ∈ eigenforms A χ)
    (hy' : ∀ χ, y' χ ∈ eigenforms B χ) (ha : d • extendForm H a = ∑ χ ∈ F, y χ)
    (hb : d' • extendForm H b = ∑ χ ∈ F, y' χ) :
    ∃ G : A ⊗[O] B →ₗ[R] R, (d * d') • extendForm H G =
      ∑ χ ∈ F, (∏ ψ ∈ F.erase χ, (χ ξ - ψ ξ)) • tensorForm (hy χ) (hy' χ) := by
  obtain ⟨p, hp⟩ := exists_map_eq_nodal hF ξ
  set P := Lagrange.nodal F fun χ : O →ₐ[R] H ↦ χ ξ
  let f : A →ₗ[R] B →ₗ[R] R := ∑ k ∈ Finset.range (P.natDegree + 1), p.coeff k •
    ∑ i ∈ Finset.range k, (precomp (ξ ^ i) a).smulRight (precomp (ξ ^ (k - 1 - i)) b)
  have hf (u : A) (v : B) : d * d' * algebraMap R H (f u v) =
      ∑ χ ∈ F, (∏ ψ ∈ F.erase χ, (χ ξ - ψ ξ)) * (y χ u * y' χ v) := by
    have h₁ (i : ℕ) : d * algebraMap R H (a (ξ ^ i • u)) = ∑ χ ∈ F, χ ξ ^ i * y χ u := by
      simpa [LinearMap.sum_apply, fun χ ↦ hy χ (ξ ^ i) u] using LinearMap.congr_fun ha (ξ ^ i • u)
    have h₂ (i : ℕ) : d' * algebraMap R H (b (ξ ^ i • v)) = ∑ χ ∈ F, χ ξ ^ i * y' χ v := by
      simpa [LinearMap.sum_apply, fun χ ↦ hy' χ (ξ ^ i) v] using LinearMap.congr_fun hb (ξ ^ i • v)
    have h₃ : d * d' * algebraMap R H (f u v) =
        ∑ χ ∈ F, ∑ ψ ∈ F, bezoutValue P (χ ξ) (ψ ξ) * (y χ u * y' ψ v) := by
      have h₀ : algebraMap R H (f u v) = ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k *
          ∑ i ∈ Finset.range k, algebraMap R H (a (ξ ^ i • u)) *
            algebraMap R H (b (ξ ^ (k - 1 - i) • v)) := by
        simp [f, LinearMap.sum_apply, ← hp]
      simp_rw [h₀, bezoutValue, Finset.sum_mul]
      rw [Finset.sum_congr rfl fun χ _ ↦ Finset.sum_comm, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc d * d' * (P.coeff k * ∑ i ∈ Finset.range k, algebraMap R H (a (ξ ^ i • u)) *
            algebraMap R H (b (ξ ^ (k - 1 - i) • v)))
          = ∑ i ∈ Finset.range k, P.coeff k * ((d * algebraMap R H (a (ξ ^ i • u))) *
            (d' * algebraMap R H (b (ξ ^ (k - 1 - i) • v)))) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i ∈ Finset.range k, ∑ χ ∈ F, ∑ ψ ∈ F,
              P.coeff k * (χ ξ ^ i * y χ u * (ψ ξ ^ (k - 1 - i) * y' ψ v)) := by
            simp_rw [h₁, h₂, Finset.sum_mul_sum, Finset.mul_sum]
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun χ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ψ _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h₃]
    refine Finset.sum_congr rfl fun χ hχ ↦ ?_
    have hdiag := Lagrange.eval_nodal_derivative_eval_node_eq (v := fun χ : O →ₐ[R] H ↦ χ ξ) hχ
    rw [Finset.sum_eq_single_of_mem χ hχ fun ψ hψ hψχ ↦ ?_, bezoutValue_self, hdiag,
      Lagrange.eval_nodal]
    have hroot {φ : O →ₐ[R] H} (hφ : φ ∈ F) : P.eval (φ ξ) = 0 :=
      Lagrange.eval_nodal_at_node (v := fun χ : O →ₐ[R] H ↦ χ ξ) hφ
    have := bezoutValue_mul P (χ ξ) (ψ ξ)
    rw [hroot hχ, hroot hψ, sub_zero, mul_eq_zero, sub_eq_zero] at this
    rw [this.resolve_right fun h ↦ hψχ (hξ hψ hχ h.symm), zero_mul]
  refine ⟨liftBalanced f fun x u v ↦ ?_, ?_⟩
  · refine FaithfulSMul.algebraMap_injective R H (mul_left_cancel₀ (mul_ne_zero hd hd') ?_)
    rw [hf, hf]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [hy χ x u, hy' χ x v]
    ring
  · refine ext_balanced fun u v ↦ ?_
    simpa [LinearMap.sum_apply] using hf u v

end

end FurtherTheory.GinzburgKazhdan
