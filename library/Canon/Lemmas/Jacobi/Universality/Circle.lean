/-
Distances of parameters on the circle and the consequences of the uniform bounds of a curve.
-/
import Canon.Lemmas.Jacobi.Universality.Setup
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Parameters on the circle

The distance on the circle is a pseudometric of which the scale is a Lipschitz function; a curve
with the uniform bounds is Lipschitz, and its velocity is Lipschitz with constant the inverse of
the scale.
-/

open scoped ContDiff

noncomputable section

namespace Jacobi.Universality

variable {P : Finset ℝ} {r η C : ℝ} {γ : ℝ → Space}

theorem circleDist_nonneg (u v : ℝ) : 0 ≤ circleDist u v :=
  norm_nonneg _

theorem circleDist_self (u : ℝ) : circleDist u u = 0 := by
  simp [circleDist]

theorem circleDist_comm (u v : ℝ) : circleDist u v = circleDist v u := by
  rw [circleDist, circleDist, AddCircle.coe_sub, AddCircle.coe_sub, norm_sub_rev]

theorem circleDist_triangle (u v w : ℝ) :
    circleDist u w ≤ circleDist u v + circleDist v w := by
  simp only [circleDist, AddCircle.coe_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem circleDist_le_abs (u v : ℝ) : circleDist u v ≤ |u - v| :=
  QuotientAddGroup.norm_mk_le_norm

theorem circleDist_le_pi (u v : ℝ) : circleDist u v ≤ Real.pi := by
  have h := AddCircle.norm_le_half_period (2 * Real.pi) (by positivity)
    (x := ((u - v : ℝ) : AddCircle (2 * Real.pi)))
  rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h
  unfold circleDist
  linarith

/-- The distance is attained by a representative of the difference. -/
theorem exists_eq_circleDist (u v : ℝ) :
    ∃ m : ℤ, circleDist u v = |u - v - m * (2 * Real.pi)| :=
  ⟨round ((2 * Real.pi)⁻¹ * (u - v)), AddCircle.norm_eq _⟩

/-- The distance does not see whole turns. -/
theorem circleDist_add_turns (u v : ℝ) (m : ℤ) :
    circleDist (u + m * (2 * Real.pi)) v = circleDist u v := by
  unfold circleDist
  rw [show u + m * (2 * Real.pi) - v = (u - v) + m • (2 * Real.pi) by rw [zsmul_eq_mul]; ring,
    AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero, add_zero]

/-- The distance from a fixed parameter is continuous. -/
theorem continuous_circleDist (c : ℝ) : Continuous fun v => circleDist v c :=
  continuous_norm.comp ((AddCircle.continuous_mk' _).comp (continuous_id.sub continuous_const))

/-- A periodic function does not tell two parameters apart by whole turns. -/
theorem periodic_apply_add_turns {A : Type*} {f : ℝ → A}
    (hf : Function.Periodic f (2 * Real.pi)) (u : ℝ) (m : ℤ) :
    f (u + m * (2 * Real.pi)) = f u :=
  hf.int_mul m u

theorem scaleAt_le_add_circleDist (P : Finset ℝ) (r u v : ℝ) :
    scaleAt P r u ≤ scaleAt P r v + circleDist u v := by
  have h : P.fold min Real.pi (circleDist u) ≤
      P.fold min Real.pi (circleDist v) + circleDist u v := by
    classical
    induction P using Finset.induction_on with
    | empty => simpa using circleDist_nonneg u v
    | insert x s hx ih =>
      rw [Finset.fold_insert hx, Finset.fold_insert hx]
      rcases le_total (circleDist v x) (s.fold min Real.pi (circleDist v)) with h | h
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans (by linarith [circleDist_triangle u v x])
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans ih
  unfold scaleAt
  linarith

theorem r_le_scaleAt (P : Finset ℝ) (r t : ℝ) : r ≤ scaleAt P r t := by
  have h : 0 ≤ P.fold min Real.pi (circleDist t) :=
    (Finset.le_fold_min (c := (0 : ℝ))).2
      ⟨Real.pi_pos.le, fun x _ => circleDist_nonneg t x⟩
  unfold scaleAt
  linarith

theorem scaleAt_le (P : Finset ℝ) (r t : ℝ) : scaleAt P r t ≤ r + Real.pi := by
  have h : P.fold min Real.pi (circleDist t) ≤ Real.pi :=
    (Finset.fold_min_le (c := Real.pi)).2 (Or.inl le_rfl)
  unfold scaleAt
  linarith

theorem scaleAt_le_of_mem {x : ℝ} (hx : x ∈ P) (r t : ℝ) :
    scaleAt P r t ≤ r + circleDist t x := by
  have h : P.fold min Real.pi (circleDist t) ≤ circleDist t x :=
    (Finset.fold_min_le (c := circleDist t x)).2 (Or.inr ⟨x, hx, le_rfl⟩)
  unfold scaleAt
  linarith

namespace CurveBounds

variable (h : CurveBounds γ P r η C)

include h

theorem scaleAt_pos (t : ℝ) : 0 < scaleAt P r t :=
  h.r_pos.trans_le (r_le_scaleAt P r t)

theorem nonneg : 0 ≤ C :=
  zero_le_one.trans h.one_le

/-- The curve is Lipschitz for the distance on the circle. -/
theorem norm_sub_le (u v : ℝ) : ‖γ u - γ v‖ ≤ C * circleDist u v := by
  obtain ⟨m, hm⟩ := exists_eq_circleDist u v
  have hd : Differentiable ℝ γ := h.smooth.differentiable (by simp)
  have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := γ) (fun x _ => hd x)
    (fun x _ => h.speed x) (Set.mem_univ (v + m * (2 * Real.pi))) (Set.mem_univ u)
  rw [periodic_apply_add_turns h.periodic v m, Real.norm_eq_abs] at hmv
  refine hmv.trans (le_of_eq ?_)
  rw [hm]
  ring_nf

theorem periodic_deriv : Function.Periodic (deriv γ) (2 * Real.pi) := fun x => by
  rw [← deriv_comp_add_const, funext h.periodic]

/-- On an interval of small length compared with the scale of one end the second derivative is
bounded by the inverse of this scale. -/
theorem norm_deriv_deriv_le {v x : ℝ} (hx : 2 * |x - v| ≤ scaleAt P r v) :
    ‖deriv (deriv γ) x‖ ≤ 2 * C / scaleAt P r v := by
  have hρ := h.scaleAt_pos v
  have h1 : scaleAt P r v ≤ 2 * scaleAt P r x := by
    have h2 := scaleAt_le_add_circleDist P r v x
    have h3 := circleDist_le_abs v x
    rw [abs_sub_comm] at h3
    linarith
  rw [le_div_iff₀ hρ]
  calc ‖deriv (deriv γ) x‖ * scaleAt P r v
      ≤ ‖deriv (deriv γ) x‖ * (2 * scaleAt P r x) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = 2 * (‖deriv (deriv γ) x‖ * scaleAt P r x) := by ring
    _ ≤ 2 * C := by linarith [h.curvature x]

/-- The velocity is Lipschitz with constant the inverse of the scale. -/
theorem norm_deriv_sub_le {u v : ℝ} (huv : 2 * circleDist u v ≤ scaleAt P r v) :
    ‖deriv γ u - deriv γ v‖ ≤ 2 * C / scaleAt P r v * circleDist u v := by
  obtain ⟨m, hm⟩ := exists_eq_circleDist u v
  set u' : ℝ := u - m * (2 * Real.pi) with hu'
  have he : deriv γ u = deriv γ u' := by
    rw [← periodic_apply_add_turns h.periodic_deriv u' m]
    exact congrArg _ (by ring)
  have hlen : |u' - v| = circleDist u v := by
    rw [hm, hu']
    ring_nf
  have hd : Differentiable ℝ (deriv γ) :=
    (contDiff_infty_iff_deriv.1 h.smooth).2.differentiable (by simp)
  have hmem : ∀ x ∈ Set.uIcc v u', ‖deriv (deriv γ) x‖ ≤ 2 * C / scaleAt P r v := fun x hx =>
    h.norm_deriv_deriv_le (le_trans (by linarith [Set.abs_sub_left_of_mem_uIcc hx]) huv)
  have hmv := (convex_uIcc v u').norm_image_sub_le_of_norm_deriv_le (f := deriv γ)
    (fun x _ => hd x) hmem Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, hlen] at hmv
  rwa [he]

end CurveBounds

end Jacobi.Universality
