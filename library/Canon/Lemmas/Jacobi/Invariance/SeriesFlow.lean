/-
Series that change by a multiple of the anomaly.
-/
import Canon.Jacobi.KnotCorrectedSeries
import Canon.Jacobi.Primitive
import Canon.Lemmas.Jacobi.Invariance.AnomalyProduct
import Canon.Lemmas.Jacobi.KnotSeriesLowDegree
import Canon.Lemmas.RingTheory.GradedCompletionExpMul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Series that flow along an element

Let `α` have no term of degree zero and let the terms of `Z u` satisfy `Z' = W' α Z` when
evaluated by linear forms.  Then `exp (-W α) Z` is constant, so that
`Z b = exp ((W b - W a) α) Z a`.

## Main results

* `Jacobi.Invariance.eq_exp_smul_mul_of_flow`
* `Jacobi.Invariance.correctByAnomaly_eq_of_flow`
* `Jacobi.Invariance.component_bottTaubesAnomaly_mem_primitiveFiltration`

This file contains lemmas and auxiliary definitions only.
-/

open GradedCompletion Finset

noncomputable section

namespace Jacobi.Invariance

section Flow

variable {A : Type*} [CommRing A] [Algebra ℝ A] {𝒜 : ℕ → Submodule ℝ A} [SetLike.GradedMonoid 𝒜]
  {α : GradedCompletion 𝒜}

/-- The terms of a product with the exponential of a multiple. -/
theorem component_exp_smul_mul (hα : component 𝒜 0 α = 0) (c : ℝ) (y : GradedCompletion 𝒜)
    (n : ℕ) : component 𝒜 n (exp (c • α) * y) =
      ∑ j ∈ range (n + 1), (c ^ j / j.factorial) • component 𝒜 n (α ^ j * y) := by
  rw [component_exp_mul (by rw [map_smul, hα, smul_zero])]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_pow, smul_mul_assoc, map_smul, smul_smul]
  congr 1
  simp [div_eq_inv_mul]

/-- High powers have no low terms. -/
theorem component_pow_mul_eq_zero (hα : component 𝒜 0 α = 0) (y : GradedCompletion 𝒜) {n j : ℕ}
    (h : n < j) : component 𝒜 n (α ^ j * y) = 0 := by
  have h1 : α ∈ degreeGE 𝒜 1 := mem_degreeGE.2 fun d hd => by
    obtain rfl : d = 0 := by omega
    exact hα
  have h2 : ∀ j, α ^ j ∈ degreeGE 𝒜 j := fun j => by
    induction j with
    | zero => rw [degreeGE_zero]; trivial
    | succ j ih => rw [pow_succ]; exact mul_mem_degreeGE ih h1
  exact mem_degreeGE.1 (mul_mem_degreeGE (h2 j)
    (show y ∈ degreeGE 𝒜 0 by rw [degreeGE_zero]; trivial)) n (by omega)

variable {Z : ℝ → GradedCompletion 𝒜} {W W' : ℝ → ℝ}

/-- The flow passes through multiplication by a fixed element. -/
theorem hasDerivAt_mul_left {u : ℝ} (hZ : ∀ (φ : A →ₗ[ℝ] ℝ) (n : ℕ),
      HasDerivAt (fun u => φ (component 𝒜 n (Z u))) (W' u * φ (component 𝒜 n (α * Z u))) u)
    (x : GradedCompletion 𝒜) (φ : A →ₗ[ℝ] ℝ) (n : ℕ) :
    HasDerivAt (fun u => φ (component 𝒜 n (x * Z u)))
      (W' u * φ (component 𝒜 n (x * (α * Z u)))) u := by
  simp only [GradedCompletion.component_mul n x, map_sum, Finset.mul_sum]
  exact HasDerivAt.fun_sum fun p _ =>
    hZ (φ.comp (LinearMap.mulLeft ℝ (component 𝒜 p.1 x))) p.2

/-- The terms of the product with the exponential do not change. -/
theorem hasDerivAt_component_exp_mul (hα : component 𝒜 0 α = 0) {u : ℝ}
    (hW : HasDerivAt W (W' u) u) (hZ : ∀ (φ : A →ₗ[ℝ] ℝ) (n : ℕ),
      HasDerivAt (fun u => φ (component 𝒜 n (Z u))) (W' u * φ (component 𝒜 n (α * Z u))) u)
    (φ : A →ₗ[ℝ] ℝ) (n : ℕ) :
    HasDerivAt (fun u => φ (component 𝒜 n (exp ((-W u) • α) * Z u))) 0 u := by
  simp only [component_exp_smul_mul hα, map_sum, map_smul, smul_eq_mul]
  set F : ℕ → ℝ := fun j => φ (component 𝒜 n (α ^ j * Z u))
  set G : ℕ → ℝ := fun j => W' u * ((-W u) ^ j / j.factorial) * F (j + 1)
  have hterm : ∀ j, HasDerivAt
      (fun u => (-W u) ^ j / j.factorial * φ (component 𝒜 n (α ^ j * Z u)))
      (G j - if j = 0 then 0 else G (j - 1)) u := fun j => by
    have hW' : HasDerivAt (fun u => -W u) (-W' u) u := hW.neg
    refine (((hW'.pow j).div_const _).mul (hasDerivAt_mul_left hZ _ φ n)).congr_deriv ?_
    rcases j with _ | j
    · simp [G, F]
    · simp only [G, F, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, Nat.factorial_succ,
        Nat.cast_mul, Pi.pow_apply, pow_succ, mul_assoc]
      push_cast
      field_simp
      ring
  refine (HasDerivAt.fun_sum fun j (_ : j ∈ range (n + 1)) => hterm j).congr_deriv ?_
  rw [sum_sub_distrib, sum_range_succ, sum_range_succ' (fun j => if j = 0 then 0 else G (j - 1))]
  have hn : F (n + 1) = 0 := by
    simp only [F, component_pow_mul_eq_zero hα (Z u) (Nat.lt_succ_self n), map_zero]
  simp [G, hn]

/-- **A series that flows along `α` is multiplied by the exponential of a multiple of `α`.** -/
theorem eq_exp_smul_mul_of_flow (hα : component 𝒜 0 α = 0) (hW : ∀ u, HasDerivAt W (W' u) u)
    (hZ : ∀ (u : ℝ) (φ : A →ₗ[ℝ] ℝ) (n : ℕ),
      HasDerivAt (fun u => φ (component 𝒜 n (Z u))) (W' u * φ (component 𝒜 n (α * Z u))) u)
    (a b : ℝ) : Z b = exp ((W b - W a) • α) * Z a := by
  have hconst : exp ((-W b) • α) * Z b = exp ((-W a) • α) * Z a := by
    refine GradedCompletion.ext fun n => sub_eq_zero.1
      ((Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun φ => ?_)
    rw [map_sub, sub_eq_zero]
    exact is_const_of_deriv_eq_zero
      (fun u => (hasDerivAt_component_exp_mul hα (hW u) (hZ u) φ n).differentiableAt)
      (fun u => (hasDerivAt_component_exp_mul hα (hW u) (hZ u) φ n).deriv) b a
  have h0 : ∀ c : ℝ, component 𝒜 0 (c • α) = 0 := fun c => by rw [map_smul, hα, smul_zero]
  have hexp : ∀ c d : ℝ, exp (c • α) * exp (d • α) = exp ((c + d) • α) := fun c d => by
    rw [← exp_add (h0 c) (h0 d) (Commute.all _ _), add_smul]
  have h := congrArg (exp (W b • α) * ·) hconst
  simp only [← mul_assoc, hexp, add_neg_cancel, zero_smul, GradedCompletion.exp_zero, one_mul,
    ← sub_eq_add_neg] at h
  exact h

end Flow

/-- The Bott–Taubes anomaly has no term of degree zero. -/
theorem component_zero_bottTaubesAnomaly :
    component (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) 0
      (bottTaubesAnomaly ℝ) = 0 := by
  rw [component_apply]
  exact (PowerSeries.coeff_mk _ _).trans (bottTaubesAnomalyTerm_zero ℝ)

/-- **The terms of the anomaly are sums of connected diagrams.** -/
theorem component_bottTaubesAnomaly_mem_primitiveFiltration (n : ℕ) :
    component (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) n (bottTaubesAnomaly ℝ) ∈
      primitiveFiltration ℝ n (2 * n) := by
  rw [component_apply, bottTaubesAnomaly, PowerSeries.coeff_mk]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [anomalyPart_eq_sum_connected]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun D hD => Submodule.smul_mem _ _ ?_)
  rw [mem_range] at hm
  classical
  unfold Diagram.closedClass
  split_ifs with hl
  · refine Submodule.subset_span ⟨D.toTangleDiagram hl, (mem_filter.1 hD).2, ?_, ?_, rfl⟩
    · change (Fintype.card (Fin _) + Fintype.card (Fin _)) / 2 = n
      rw [Fintype.card_fin, Fintype.card_fin]
      omega
    · change (List.finRange _).length ≤ 2 * n
      rw [List.length_finRange]
      omega
  · exact Submodule.zero_mem _

/-- The half of the anomaly satisfies the conditions on a correction. -/
theorem half_bottTaubesAnomaly_mem_primitiveFiltration (n : ℕ) :
    component (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) n
      ((1 / 2 : ℝ) • bottTaubesAnomaly ℝ) ∈ primitiveFiltration ℝ n (2 * n) := by
  rw [map_smul]
  exact Submodule.smul_mem _ _ (component_bottTaubesAnomaly_mem_primitiveFiltration n)

/-- **Series related by the exponential of half the anomaly have one correction.** -/
theorem correctByAnomaly_eq_of_flow
    {Z₀ Z₁ : GradedCompletion (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle)}
    {w₀ w₁ : ℝ} (h : Z₁ = exp ((w₁ - w₀) • (1 / 2 : ℝ) • bottTaubesAnomaly ℝ) * Z₀) :
    correctByAnomaly ℝ w₀ Z₀ = correctByAnomaly ℝ w₁ Z₁ := by
  have h0 : ∀ c : ℝ, component (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) 0
      (c • bottTaubesAnomaly ℝ) = 0 := fun c => by
    rw [map_smul, component_zero_bottTaubesAnomaly, smul_zero]
  simp only [correctByAnomaly, Algebra.algebraMap_self, RingHom.id_apply, h, smul_smul]
  rw [mul_comm (exp _) Z₀, mul_assoc, ← exp_add (h0 _) (h0 _) (Commute.all _ _), ← add_smul]
  congr 3
  ring

/-- Series related by the exponential of a multiple of the anomaly agree when the factors do. -/
theorem eq_of_flow_of_eq {A : Type*} [CommRing A] [Algebra ℝ A] {𝒜 : ℕ → Submodule ℝ A}
    [SetLike.GradedMonoid 𝒜] {α Z₀ Z₁ : GradedCompletion 𝒜} {w₀ w₁ : ℝ}
    (h : Z₁ = exp ((w₁ - w₀) • α) * Z₀) (hw : w₀ = w₁) : Z₀ = Z₁ := by
  rw [h, hw, sub_self, zero_smul, GradedCompletion.exp_zero, one_mul]

end Jacobi.Invariance
