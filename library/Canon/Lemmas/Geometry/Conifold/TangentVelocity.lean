/-
The tangent vectors of the resolved conifold are the velocities of its curves.
-/
import Canon.Lemmas.Geometry.Conifold.Basic

/-!
# Velocities of curves in the resolved conifold

The solutions of the linearised equations at a point of the resolved conifold are exactly the
velocities of the differentiable curves of the resolved conifold through the point.  A curve with
a given velocity is obtained by moving the unit vector along the sphere and projecting the two
moved columns on its line.

## Main results

* `ConifoldTransition.lineProjection_mul_self`: the projection of a unit vector is idempotent.
* `ConifoldTransition.mem_resolvedConifoldTangent_iff_exists_curve`: tangent vectors are
  velocities.
-/

open scoped Matrix Topology
open Real Filter

noncomputable section

namespace ConifoldTransition

/-- For a unit vector the projection on its line is idempotent. -/
theorem lineProjection_mul_self {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    lineProjection n * lineProjection n = lineProjection n := by
  have h : (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2 = 1 := by
    simp only [dotProduct, Fin.sum_univ_three] at hn
    have := congrArg (fun r : ℝ => (r : ℂ)) hn
    push_cast at this
    linear_combination this
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [lineProjection]
  · linear_combination h / 4 - (n 1 : ℂ) ^ 2 / 4 * Complex.I_sq
  · ring
  · ring
  · linear_combination h / 4 - (n 1 : ℂ) ^ 2 / 4 * Complex.I_sq

/-- The tangent vectors at a point of the resolved conifold are the velocities of the curves of
the resolved conifold through it. -/
theorem mem_resolvedConifoldTangent_iff_exists_curve
    {x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hx : x ∈ resolvedConifold)
    (v : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    v ∈ resolvedConifoldTangent x ↔
      ∃ c : ℝ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ),
        c 0 = x ∧ (∀ᶠ t in 𝓝 0, c t ∈ resolvedConifold) ∧ HasDerivAt c v 0 := by
  refine ⟨fun hv => ?_, fun ⟨c, hc0, hmem, hc⟩ => ?_⟩
  swap
  · have h := fderiv_mem_resolvedConifoldTangent hc.differentiableAt hmem 1
    rw [hc0, fderiv_apply_one_eq_deriv, hc.deriv] at h
    exact h
  obtain ⟨n, W⟩ := x
  obtain ⟨u, V⟩ := v
  obtain ⟨-, hnu, hV⟩ := hv
  obtain ⟨hn, hW⟩ := hx
  -- the unit vector moves along a great circle, up to the parametrisation
  let s : ℝ → ℝ := fun t => 1 + t * t * (u ⬝ᵥ u)
  let m : ℝ → Fin 3 → ℝ := fun t k => (√(s t))⁻¹ * (n k + t * u k)
  have hs : ∀ t, 0 < s t := fun t => by
    simp [s, dotProduct, Fin.sum_univ_three]
    nlinarith [mul_self_nonneg (t * u 0), mul_self_nonneg (t * u 1), mul_self_nonneg (t * u 2)]
  have hm : ∀ t, m t ⬝ᵥ m t = 1 := fun t => by
    have hsq : (√(s t))⁻¹ * (√(s t))⁻¹ * s t = 1 := by
      have h0 := sqrt_ne_zero'.2 (hs t)
      field_simp
      rw [sq_sqrt (hs t).le]
    simp only [dotProduct, Fin.sum_univ_three, m, s] at hn hnu hsq ⊢
    linear_combination hsq + (√(1 + t * t * (u 0 * u 0 + u 1 * u 1 + u 2 * u 2)))⁻¹ ^ 2 *
      (hn + 2 * t * hnu)
  have hs' : HasDerivAt s 0 0 := by
    simpa [s] using (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id 0)).mul_const (u ⬝ᵥ u)).const_add 1
  have hm' : ∀ k, HasDerivAt (fun t => m t k) (u k) 0 := fun k => by
    have h1 := (hs'.sqrt (hs 0).ne').inv (sqrt_ne_zero'.2 (hs 0))
    have h2 := ((hasDerivAt_id (0 : ℝ)).mul_const (u k)).const_add (n k)
    exact (h1.mul h2).congr_deriv (by simp [s])
  have hm0 : m 0 = n := funext fun k => by simp [m, s]
  let C : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t =>
    lineProjection (m t) * Matrix.of fun i j => W i j + (t : ℂ) * V i j
  refine ⟨fun t => (m t, fun i j => C t i j), ?_, Eventually.of_forall fun t => ⟨hm t, ?_⟩, ?_⟩
  · refine Prod.ext hm0 (funext fun i => funext fun j => ?_)
    simp only [C, hm0, Complex.ofReal_zero, zero_mul, add_zero]
    exact congrFun (congrFun hW i) j
  · show lineProjection (m t) * C t = C t
    rw [← Matrix.mul_assoc, lineProjection_mul_self (hm t)]
  · refine (hasDerivAt_pi.2 hm').prodMk
      (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_)
    have hP : ∀ k, HasDerivAt (fun t => lineProjection (m t) i k)
        (lineProjectionDeriv u i k) 0 := by
      intro k
      have c := fun l => (hm' l).ofReal_comp
      fin_cases i <;> fin_cases k <;> simp [lineProjection, lineProjectionDeriv]
      exacts [((c 2).const_add 1).const_mul _, ((c 0).sub ((c 1).mul_const _)).const_mul _,
        ((c 0).add ((c 1).mul_const _)).const_mul _,
        (((c 2).const_sub 1).const_mul _).congr_deriv (mul_neg _ _)]
    have hA : ∀ k, HasDerivAt (fun t : ℝ => W k j + (t : ℂ) * V k j) (V k j) 0 := fun k => by
      simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (V k j)).const_add (W k j)
    have h := ((hP 0).fun_mul (hA 0)).fun_add ((hP 1).fun_mul (hA 1))
    have he := congrFun (congrFun hV i) j
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply] at he
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · simp only [hm0, Complex.ofReal_zero, zero_mul, add_zero]
      linear_combination he
    · simp [C, Matrix.mul_apply, Fin.sum_univ_two]

end ConifoldTransition
