import Canon.Lemmas.FurtherProofs.SeidelSmith.CriticalBound
import Canon.Lemmas.FurtherProofs.SeidelSmith.LocusFamily

/-!
# Critical points of the norm on the fibres of the slice

The equations of the fibres of the adjoint quotient and of the double loci are polynomial in the
eigenvalues and the point of the slice, and the motions of the eigenvalues lift with linear growth.
So the critical points of the norm on the fibres and on the double loci are bounded over compact
sets of eigenvalues.

## Main results

* `FurtherProofs.SeidelSmith.exists_norm_le_fibreEquation`
* `FurtherProofs.SeidelSmith.exists_norm_le_locusEquation`
-/

open Matrix Polynomial Set SymplecticKhovanov
open scoped InnerProductSpace

noncomputable section

namespace FurtherProofs.SeidelSmith

section Complex

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

variable (V) in
/-- The complex functions whose real and imaginary parts are polynomial. -/
def complexPolynomialFunctions : Subalgebra ℝ (V → ℂ) where
  carrier := {f | (fun v => (f v).re) ∈ polynomialFunctions V ∧
    (fun v => (f v).im) ∈ polynomialFunctions V}
  mul_mem' hf hg :=
    ⟨sub_mem (mul_mem hf.1 hg.1) (mul_mem hf.2 hg.2),
      add_mem (mul_mem hf.1 hg.2) (mul_mem hf.2 hg.1)⟩
  add_mem' hf hg := ⟨add_mem hf.1 hg.1, add_mem hf.2 hg.2⟩
  algebraMap_mem' r := ⟨algebraMap_mem _ r, zero_mem _⟩

/-- Constants are polynomial. -/
theorem const_mem_complexPolynomialFunctions (c : ℂ) :
    (fun _ : V => c) ∈ complexPolynomialFunctions V :=
  ⟨const_mem_polynomialFunctions c.re, const_mem_polynomialFunctions c.im⟩

/-- Linear functions are polynomial. -/
theorem mem_complexPolynomialFunctions_of_linear {f : V → ℂ} (h : IsLinearMap ℝ f) :
    f ∈ complexPolynomialFunctions V :=
  ⟨linear_mem_polynomialFunctions (Complex.reLm ∘ₗ h.mk' f),
    linear_mem_polynomialFunctions (Complex.imLm ∘ₗ h.mk' f)⟩

/-- Linear functions of tuples of polynomial functions are polynomial. -/
theorem apply_mem_polynomialFunctions {ι : Type*} [Fintype ι] {G : V → ι → ℂ}
    (hG : ∀ k, (fun v => G v k) ∈ complexPolynomialFunctions V) (l : (ι → ℂ) →ₗ[ℝ] ℝ) :
    (fun v => l (G v)) ∈ polynomialFunctions V := by
  classical
  have h : (fun v => l (G v)) = ∑ k, (l (Pi.single k 1) • (fun v => (G v k).re) +
      l (Pi.single k Complex.I) • fun v => (G v k).im) := by
    funext v
    conv_lhs => rw [← Finset.univ_sum_single (G v), map_sum]
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : Pi.single (M := fun _ => ℂ) k (G v k) =
        (G v k).re • Pi.single (M := fun _ => ℂ) k (1 : ℂ) +
          (G v k).im • Pi.single (M := fun _ => ℂ) k Complex.I := by
      rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
      congr 1
      simp [Complex.re_add_im]
    rw [h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (G v k).im]
  rw [h]
  exact sum_mem fun k _ => add_mem (Subalgebra.smul_mem _ (hG k).1 _)
    (Subalgebra.smul_mem _ (hG k).2 _)

/-- The coefficients of a product of linear factors. -/
theorem coeff_prod_mem {ι : Type*} (s : Finset ι) {a : ι → V → ℂ}
    (ha : ∀ i, a i ∈ complexPolynomialFunctions V) (k : ℕ) :
    (fun v => (∏ i ∈ s, (X - C (a i v))).coeff k) ∈ complexPolynomialFunctions V := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => exact const_mem_complexPolynomialFunctions _
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, sub_mul, coeff_sub, coeff_C_mul]
    refine sub_mem ?_ (mul_mem (ha i) (ih k))
    rcases k with _ | k
    · simp only [mul_coeff_zero, coeff_X_zero, zero_mul]
      exact zero_mem _
    · simp only [coeff_X_mul]
      exact ih k

variable {n : ℕ} {y : V → Slice n}

/-- The coefficients of the determinant on the slice. -/
theorem coeff_det_mem (hy : IsLinearMap ℝ y) (k : ℕ) :
    (fun v => (blockPolynomial (y v)).det.coeff k) ∈ complexPolynomialFunctions V := by
  have h : ∀ a b i, (fun v => (blockPolynomial (y v) a b).coeff i) ∈
      complexPolynomialFunctions V := fun a b i => by
    let f : Slice n →ₗ[ℂ] ℂ := lcoeff ℂ i ∘ₗ Matrix.entryLinearMap ℂ ℂ[X] a b ∘ₗ tail
    have h1 : (fun v => (blockPolynomial (y v) a b).coeff i) =
        (fun _ => (Matrix.scalar (Fin 2) (X ^ n) a b : ℂ[X]).coeff i) - fun v => f (y v) := by
      funext z
      rw [blockPolynomial, Matrix.sub_apply, coeff_sub]
      rfl
    rw [h1]
    exact sub_mem (const_mem_complexPolynomialFunctions _)
      (mem_complexPolynomialFunctions_of_linear ((f.restrictScalars ℝ ∘ₗ hy.mk' y).isLinear))
  have h1 : ∀ a b c d, (fun v => (blockPolynomial (y v) a b * blockPolynomial (y v) c d).coeff k) ∈
      complexPolynomialFunctions V := fun a b c d => by
    have h2 : (fun v => (blockPolynomial (y v) a b * blockPolynomial (y v) c d).coeff k) =
        ∑ i ∈ Finset.antidiagonal k, (fun v => (blockPolynomial (y v) a b).coeff i.1) *
          fun v => (blockPolynomial (y v) c d).coeff i.2 := by
      funext v
      simp [coeff_mul]
    rw [h2]
    exact sum_mem fun i _ => mul_mem (h _ _ _) (h _ _ _)
  simp only [Matrix.det_fin_two, coeff_sub]
  exact sub_mem (h1 _ _ _ _) (h1 _ _ _ _)

end Complex

variable {n : ℕ}

/-- The equation of the fibres is polynomial. -/
theorem fibreEquation_mem (l : (Fin (2 * n - 1) → ℂ) →ₗ[ℝ] ℝ) :
    (fun q => l (fibreEquation n q)) ∈ polynomialFunctions ((Fin (2 * n) → ℂ) × Slice n) := by
  refine apply_mem_polynomialFunctions (fun k => ?_) l
  simp only [fibreEquation, Pi.sub_apply, adjointQuotient_apply]
  refine sub_mem (coeff_det_mem ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _)
    (coeff_prod_mem _ (fun j => mem_complexPolynomialFunctions_of_linear ⟨fun p q => ?_,
      fun r p => ?_⟩) _)
  · simp only [centred, Prod.fst_add, Pi.add_apply, Finset.sum_add_distrib]
    ring
  · simp only [centred, Prod.smul_fst, Pi.smul_apply, Complex.real_smul, ← Finset.mul_sum]
    ring

/-- The equation of the double loci is polynomial. -/
theorem locusEquation_mem (l : (Fin 2 × Fin 2 → ℂ) × (Fin (2 * n - 1) → ℂ) →ₗ[ℝ] ℝ) :
    (fun q => l (locusEquation n q)) ∈
      polynomialFunctions ((ℂ × (Fin (2 * n) → ℂ)) × Slice (n + 1)) := by
  have h0 : (fun q => l (locusEquation n q)) =
      (fun q => (l ∘ₗ LinearMap.inl ℝ _ _) (locusEquation n q).1) +
        fun q => (l ∘ₗ LinearMap.inr ℝ _ _) (locusEquation n q).2 := by
    funext q
    simp only [Pi.add_apply, LinearMap.comp_apply, ← map_add, LinearMap.inl_apply,
      LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
  have hm : IsLinearMap ℝ fun q : (ℂ × (Fin (2 * n) → ℂ)) × Slice (n + 1) => locusMean q.1 := by
    refine ⟨fun p q => ?_, fun r p => ?_⟩
    · simp only [locusMean, Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
      ring
    · simp only [locusMean, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Complex.real_smul,
        ← Finset.mul_sum]
      ring
  have h1 : ∀ i, (fun q : (ℂ × (Fin (2 * n) → ℂ)) × Slice (n + 1) => locusRoots q.1 i) ∈
      complexPolynomialFunctions _ := fun i => by
    have h2 := mem_complexPolynomialFunctions_of_linear hm
    rcases i with i | i
    · exact sub_mem (mem_complexPolynomialFunctions_of_linear ⟨fun _ _ => rfl, fun _ _ => rfl⟩) h2
    · exact sub_mem (mem_complexPolynomialFunctions_of_linear ⟨fun _ _ => rfl, fun _ _ => rfl⟩) h2
  rw [h0]
  refine add_mem (apply_mem_polynomialFunctions (fun a => ?_) _)
    (apply_mem_polynomialFunctions (fun k => ?_) _)
  · simp only [locusEquation, eval_blockPolynomial]
    have h3 : (fun q : (ℂ × (Fin (2 * n) → ℂ)) × Slice (n + 1) => ∑ i : Fin (n + 1),
        q.2.1 (i, a.1, a.2) * (q.1.1 - locusMean q.1) ^ (n + 1 - 1 - i.val)) =
          ∑ i : Fin (n + 1), (fun q => q.2.1 (i, a.1, a.2)) *
            (fun q => q.1.1 - locusMean q.1) ^ (n + 1 - 1 - i.val) := by
      funext q
      simp
    refine sub_mem ?_ (h3 ▸ sum_mem fun i _ => ?_)
    · split_ifs
      · exact pow_mem (h1 (Sum.inl 0)) _
      · exact zero_mem _
    · exact mul_mem (mem_complexPolynomialFunctions_of_linear ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
        (pow_mem (h1 (Sum.inl 0)) _)
  · exact sub_mem (coeff_det_mem ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _) (coeff_prod_mem _ h1 _)

/-- **The critical points of the norm on the fibres over a compact set are bounded.** -/
theorem exists_norm_le_fibreEquation (hn : 1 ≤ n) {K : Set (Fin (2 * n) → ℂ)} (hK : IsCompact K) :
    ∃ R : ℝ, ∀ μ ∈ K, ∀ y, fibreEquation n (μ, y) = 0 →
      (∀ v, fderiv ℂ (fun y => fibreEquation n (μ, y)) y v = 0 → ⟪y, v⟫_ℂ = 0) → ‖y‖ ≤ R := by
  have h1 (μ) : Differentiable ℂ fun y => fibreEquation n (μ, y) :=
    ((contDiff_fibreEquation n).comp (contDiff_prodMk_right μ)).differentiable (by simp)
  refine exists_norm_le_of_critical (B := Fin (2 * n) → ℂ) (E := Slice n)
    (W := Fin (2 * n - 1) → ℂ) (G := fibreEquation n) (fun l => ?_) h1 isOpen_univ
    (fun K _ hK => ?_) (subset_univ K) hK
  · have h := fibreEquation_mem (n := n) l
    exact h
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨C, hC⟩ := exists_lift_fibreEquation hn R
    refine ⟨C, fun μ hμ y hy w => ?_⟩
    rw [((contDiff_fibreEquation n).differentiable (by simp) (μ, y)).fderiv_restrictScalars ℝ]
    exact hC μ (hR μ hμ) y hy w

/-- **The critical points of the norm on the double loci over a compact set are bounded.** -/
theorem exists_norm_le_locusEquation (hn : 1 ≤ n) {K : Set (ℂ × (Fin (2 * n) → ℂ))}
    (hK : IsCompact K) : ∃ R : ℝ, ∀ p ∈ K, ∀ y, locusEquation n (p, y) = 0 →
      (∀ v, fderiv ℂ (fun y => locusEquation n (p, y)) y v = 0 → ⟪y, v⟫_ℂ = 0) → ‖y‖ ≤ R := by
  have h1 (p) : Differentiable ℂ fun y => locusEquation n (p, y) :=
    ((contDiff_locusEquation n).comp (contDiff_prodMk_right p)).differentiable (by simp)
  refine exists_norm_le_of_critical (B := ℂ × (Fin (2 * n) → ℂ)) (E := Slice (n + 1))
    (W := (Fin 2 × Fin 2 → ℂ) × (Fin (2 * n - 1) → ℂ)) (G := locusEquation n) (fun l => ?_) h1
    isOpen_univ (fun K _ hK => ?_) (subset_univ K) hK
  · have h := locusEquation_mem (n := n) l
    exact h
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨C, hC⟩ := exists_lift_locusEquation hn R
    refine ⟨C, fun p hp y hy w => ?_⟩
    rw [((contDiff_locusEquation n).differentiable (by simp) (p, y)).fderiv_restrictScalars ℝ]
    exact hC p (hR p hp) y hy w

end FurtherProofs.SeidelSmith
