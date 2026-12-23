/-
The non-perturbative kernels of the curve of the trefoil knot.
-/
import Canon.Lemmas.FurtherTheory.FinitePart.GenusZero
import Canon.Lemmas.FurtherNotions.TrefoilCurve

/-!
# The non-perturbative kernels of the curve `ℓ m⁶ = -1` of the trefoil knot

## Main results

* `FurtherNotions.TrefoilCurve.primeFactor_eq`: the factor made of prime forms.
* `FurtherNotions.TrefoilCurve.chainSeries_eq_one`: the series are trivial.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Manifold Real

namespace FurtherNotions.TrefoilCurve

open Canon.Models.RiemannSphereOnePoint FurtherTheory

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The branch of `v` along the path. -/
theorem isLogBranch_path (a b : ℝ) : IsLogBranch ℓ (path a b) (branch a b) :=
  ⟨Continuous.continuousOn (by unfold branch; fun_prop), fun t _ => exp_branch a b t⟩

/-- The quotient in the factor made of prime forms is positive. -/
theorem sinh_ratio_pos {a b c d : ℝ} (h : Disjoint (uIcc a b) (uIcc c d)) :
    0 < Real.sinh (b - d) * Real.sinh (a - c) / (Real.sinh (a - d) * Real.sinh (b - c)) := by
  rw [disjoint_iff_inter_eq_empty, uIcc, uIcc, Icc_inter_Icc, Icc_eq_empty_iff, not_le, lt_sup_iff,
    inf_lt_iff, inf_lt_iff] at h
  have key : max a b < min c d ∨ max c d < min a b := by
    rcases h with (h | h) | h | h
    · exact absurd (h.trans_le min_le_max) (lt_irrefl _)
    · exact Or.inr h
    · exact Or.inl h
    · exact absurd (h.trans_le min_le_max) (lt_irrefl _)
  rcases key with h | h
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := by simpa only [max_lt_iff, lt_min_iff] using h
    exact div_pos (mul_pos_of_neg_of_neg
      (Real.sinh_neg_iff.2 (sub_neg.2 h4)) (Real.sinh_neg_iff.2 (sub_neg.2 h1)))
      (mul_pos_of_neg_of_neg
        (Real.sinh_neg_iff.2 (sub_neg.2 h3)) (Real.sinh_neg_iff.2 (sub_neg.2 h2)))
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := by simpa only [max_lt_iff, lt_min_iff] using h
    exact div_pos
      (mul_pos (Real.sinh_pos_iff.2 (sub_pos.2 h4)) (Real.sinh_pos_iff.2 (sub_pos.2 h1)))
      (mul_pos (Real.sinh_pos_iff.2 (sub_pos.2 h2)) (Real.sinh_pos_iff.2 (sub_pos.2 h3)))

/-- The integral of a form in two points. -/
theorem iteratedIntegral_two {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (B : X → X → ℂ)
    (γ δ : ℝ → X) : iteratedIntegral 2 ![γ, δ] (fun p => B (p 0) (p 1)) =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, B (γ s) (δ t) * velocity δ t * velocity γ s :=
  intervalIntegral.integral_congr fun _ _ => (intervalIntegral.integral_mul_const _ _).symm

/-- The factor made of prime forms. -/
theorem primeFactor_eq {N : ℕ} {a b : Fin N → ℝ} (hab : ∀ k, a k ≠ b k)
    (h : Pairwise fun k l => Disjoint (uIcc (a k) (b k)) (uIcc (a l) (b l))) :
    primeFactor curve (fun k => path (a k) (b k)) =
      ((∏ k, ∏ l ∈ Finset.Ioi k, Real.sinh (b k - b l) * Real.sinh (a k - a l) /
        (Real.sinh (a k - b l) * Real.sinh (b k - a l))) / ∏ k, Real.sinh (b k - a k) : ℝ) := by
  have h1 : ∀ k, ∀ l ∈ Finset.Ioi k, Complex.exp (iteratedIntegral 2
      ![path (a k) (b k), path (a l) (b l)] fun p => curve.bergman (p 0) (p 1)) =
        (Real.sinh (b k - b l) * Real.sinh (a k - a l) /
          (Real.sinh (a k - b l) * Real.sinh (b k - a l)) : ℝ) := fun k l hkl => by
    have h2 := h (Finset.mem_Ioi.1 hkl).ne
    rw [iteratedIntegral_two, integral_disjoint h2, ← Complex.ofReal_exp,
      Real.exp_log (sinh_ratio_pos h2)]
  have h2 : ∀ k, limUnder (𝓝[>] 0) (fun ε =>
      inversePrimeForm curve (path (a k) (b k)) ε (1 - ε)) = ((Real.sinh (b k - a k))⁻¹ : ℝ) :=
    fun k => (tendsto_diagonal_factor (hab k)).limUnder_eq
  rw [primeFactor, Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl (h1 k),
    Finset.prod_congr rfl fun k _ => h2 k]
  push_cast
  rw [div_eq_mul_inv, Finset.prod_inv_distrib]

/-- The factor for a path with positive values of `u` and its image under the inversion. -/
theorem primeFactor_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    primeFactor curve ![path a b, sphereInv ∘ path a b] =
      (-(Real.sinh (2 * a) * Real.sinh (2 * b) /
        (Real.sinh (a + b) * Real.sinh (b - a)) ^ 2) : ℝ) := by
  have h0 : ![path a b, sphereInv ∘ path a b] = fun k => path (![a, -a] k) (![b, -b] k) := by
    funext k
    fin_cases k
    · rfl
    · exact sphereInv_comp_path a b
  have h1 : Disjoint (uIcc a b) (uIcc (-a) (-b)) := disjoint_left.2 fun r hr hr' => by
    have h2 : 0 < r := (lt_min ha hb).trans_le hr.1
    have h3 : r < 0 := hr'.2.trans_lt (max_lt (neg_lt_zero.2 ha) (neg_lt_zero.2 hb))
    exact lt_asymm h2 h3
  have h2 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h3 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  rw [h0, primeFactor_eq (fun k => ?_) fun k l hkl => ?_]
  · rw [Fin.prod_univ_two, Fin.prod_univ_two, h2, h3, Finset.prod_singleton, Finset.prod_empty]
    congr 1
    show Real.sinh (b - -b) * Real.sinh (a - -a) / (Real.sinh (a - -b) * Real.sinh (b - -a)) * 1 /
      (Real.sinh (b - a) * Real.sinh (-b - -a)) = _
    rw [← neg_sub' b a, Real.sinh_neg, sub_neg_eq_add, sub_neg_eq_add, sub_neg_eq_add,
      sub_neg_eq_add, ← two_mul, ← two_mul, add_comm b a]
    ring
  · fin_cases k
    · exact hab
    · exact neg_injective.ne hab
  · fin_cases k <;> fin_cases l
    · exact absurd rfl hkl
    · exact h1
    · exact h1.symm
    · exact absurd rfl hkl

/-- The integral of `v du` along the image of the path. -/
theorem integral_action_inv (a b : ℝ) : ∫ t in (0 : ℝ)..1, (-branch a b) t *
    formAlong curve.du (sphereInv ∘ path a b) t =
      π * Complex.I * (b - a) - 3 * (b ^ 2 - a ^ 2) := by
  rw [← integral_action]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h1 : formAlong curve.du (path (-a) (-b)) t = _ := du_path (-a) (-b) t
  simp only [sphereInv_comp_path, h1, du_path, Pi.neg_apply]
  push_cast
  ring

/-- The integral of the form `0`. -/
theorem iteratedIntegral_zero {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ}
    (γ : Fin n → ℝ → X) : iteratedIntegral n γ (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iteratedIntegral, ih, integralAlong]

/-- The series are trivial, as the forms are zero. -/
theorem chainSeries_eq_one {ι : Type*} [Fintype ι] (w : ι → ℂ) (γ : ι → ℝ → OnePoint ℂ) :
    chainSeries curve w γ = 1 := by
  have h : (PowerSeries.mk fun χ => if χ = 0 then 0 else
      ∑ h ∈ Finset.range (χ + 2), ((χ + 2 - 2 * h).factorial : ℂ)⁻¹ *
        ∑ e : Fin (χ + 2 - 2 * h) → ι, (∏ i, w (e i)) *
          iteratedIntegral (χ + 2 - 2 * h) (γ ∘ e) (curve.form h (χ + 2 - 2 * h))) = 0 := by
    ext χ
    rw [PowerSeries.coeff_mk, map_zero, ite_eq_left_iff]
    intro hχ
    refine Finset.sum_eq_zero fun h _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun e _ => ?_)
    rw [funext (form_eq_zero (S := curve) rfl (by omega)), iteratedIntegral_zero, mul_zero]
  rw [chainSeries, h, PowerSeries.subst_zero_eq_C_constantCoeff]
  simp

end FurtherNotions.TrefoilCurve

end
