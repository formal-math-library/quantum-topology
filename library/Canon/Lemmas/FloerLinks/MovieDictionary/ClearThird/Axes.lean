/-
Oblique coordinates of the plane.
-/
import Canon.Diagram.Plane
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

/-!
# Oblique coordinates of the plane

Three pairwise independent vectors of the plane are, in suitable oblique coordinates, multiples of
one on the first axis and two of slope about `1`.

## Main definitions

* `FloerLinks.ClearThird.Axes`: linear coordinates of the plane.

## Main results

* `FloerLinks.ClearThird.exists_axes`: coordinates for three vectors.
-/

noncomputable section

open Diagram (planeDet)

namespace FloerLinks.ClearThird

/-- Linear coordinates of the plane with the vectors of the axes. -/
structure Axes where
  /-- The first coordinate. -/
  along : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ
  /-- The second coordinate. -/
  across : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ
  /-- The vector of the first axis. -/
  e₁ : EuclideanSpace ℝ (Fin 2)
  /-- The vector of the second axis. -/
  e₂ : EuclideanSpace ℝ (Fin 2)
  along_e₂ : along e₂ = 0
  across_e₂ : across e₂ = 1
  eq_add : ∀ u, u = along u • e₁ + across u • e₂

namespace Axes

variable (A : Axes)

/-- The coordinates in the unit `η`. -/
def scale {η : ℝ} (hη : η ≠ 0) : Axes where
  along := η⁻¹ • A.along
  across := η⁻¹ • A.across
  e₁ := η • A.e₁
  e₂ := η • A.e₂
  along_e₂ := by simp [A.along_e₂]
  across_e₂ := by simp [A.across_e₂, hη]
  eq_add u := by
    show u = (η⁻¹ * A.along u) • η • A.e₁ + (η⁻¹ * A.across u) • η • A.e₂
    rw [smul_smul, smul_smul, mul_right_comm, inv_mul_cancel₀ hη, one_mul, mul_right_comm,
      inv_mul_cancel₀ hη, one_mul]
    exact A.eq_add u

/-- Vectors with equal coordinates are equal. -/
theorem ext_apply {u v : EuclideanSpace ℝ (Fin 2)} (h₁ : A.along u = A.along v)
    (h₂ : A.across u = A.across v) : u = v := by
  rw [A.eq_add u, A.eq_add v, h₁, h₂]

/-- The length of a vector is bounded by its coordinates. -/
theorem norm_le (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ≤ |A.along u| * ‖A.e₁‖ + |A.across u| * ‖A.e₂‖ := by
  nth_rw 1 [A.eq_add u]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

/-- The determinant in the coordinates. -/
theorem planeDet_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet u v = (A.along u * A.across v - A.across u * A.along v) * planeDet A.e₁ A.e₂ := by
  have h : ∀ (u : EuclideanSpace ℝ (Fin 2)) i, u i = A.along u * A.e₁ i + A.across u * A.e₂ i :=
    fun u i => by
      nth_rw 1 [A.eq_add u]
      rfl
  simp only [planeDet]
  rw [h u 0, h u 1, h v 0, h v 1]
  ring

/-- Vectors of different slopes are independent. -/
theorem planeDet_ne_zero {u v : EuclideanSpace ℝ (Fin 2)}
    (h : A.along u * A.across v ≠ A.across u * A.along v) : planeDet u v ≠ 0 := by
  rw [A.planeDet_eq]
  refine mul_ne_zero (sub_ne_zero.2 h) fun h0 => ?_
  have h1 := A.planeDet_eq !₂[1, 0] !₂[0, 1]
  rw [h0, mul_zero] at h1
  simp [planeDet] at h1

end Axes

/-- **Oblique coordinates.**  Three pairwise independent vectors lie in suitable coordinates on the
first axis and on two lines of slopes near `1`. -/
theorem exists_axes {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} (h₁ : planeDet (v 0) (v 1) ≠ 0)
    (h₂ : planeDet (v 0) (v 2) ≠ 0) (h₁₂ : planeDet (v 1) (v 2) ≠ 0) :
    ∃ (A : Axes) (σ : Fin 3 → ℝ), σ 0 = 0 ∧ |σ 1 - 1| ≤ 1 / 4 ∧ |σ 2 - 1| ≤ 1 / 4 ∧ σ 1 ≠ σ 2 ∧
      ∀ b, A.along (v b) ≠ 0 ∧ A.across (v b) = σ b * A.along (v b) := by
  set x := v 0 0 with hx
  set y := v 0 1 with hy
  have hD : 0 < x ^ 2 + y ^ 2 := by
    by_contra h
    have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact h₁ (by simp [planeDet, ← hx, ← hy, hx0, hy0])
  set D := x ^ 2 + y ^ 2 with hDdef
  -- the orthogonal coordinates of a vector with respect to `v 0`
  let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (x / D) • EuclideanSpace.proj 0 + (y / D) • EuclideanSpace.proj 1
  let q : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (x / D) • EuclideanSpace.proj 1 - (y / D) • EuclideanSpace.proj 0
  have hp : ∀ u, p u = (x * u 0 + y * u 1) / D := fun u => by
    show x / D * u 0 + y / D * u 1 = _
    ring
  have hq : ∀ u, q u = planeDet (v 0) u / D := fun u => by
    show x / D * u 1 - y / D * u 0 = (x * u 1 - y * u 0) / D
    ring
  obtain ⟨δ, hδ, hδ₁, hδ₂⟩ : ∃ δ > 0, |p (v 1) / q (v 1)| * δ ≤ 1 / 8 ∧
      |p (v 2) / q (v 2)| * δ ≤ 1 / 8 := by
    set s := |p (v 1) / q (v 1)|
    set t := |p (v 2) / q (v 2)|
    have hs : 0 ≤ s := abs_nonneg _
    have ht : 0 ≤ t := abs_nonneg _
    refine ⟨(8 * (s + t + 1))⁻¹, by positivity, ?_, ?_⟩ <;>
    · rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
  let A : Axes :=
    { along := p + δ⁻¹ • q
      across := δ⁻¹ • q
      e₁ := v 0
      e₂ := !₂[-x - δ * y, -y + δ * x]
      along_e₂ := by
        show p _ + δ⁻¹ * q _ = 0
        simp only [hp, hq, planeDet, ← hx, ← hy, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp
        ring
      across_e₂ := by
        show δ⁻¹ * q _ = 1
        simp only [hq, planeDet, ← hx, ← hy, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp
        ring
      eq_add := fun u => by
        show u = (p u + δ⁻¹ * q u) • v 0 + (δ⁻¹ * q u) • !₂[-x - δ * y, -y + δ * x]
        ext i
        simp only [hp, hq, planeDet, ← hx, ← hy, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        fin_cases i <;> simp [← hx, ← hy] <;> field_simp <;> ring }
  have hσ : ∀ u, q u ≠ 0 → |p u / q u| * δ ≤ 1 / 8 → A.along u ≠ 0 ∧
      |(1 + p u / q u * δ)⁻¹ - 1| ≤ 1 / 4 ∧
        A.across u = (1 + p u / q u * δ)⁻¹ * A.along u := fun u hu hc => by
    have h1 : |p u / q u * δ| ≤ 1 / 8 := by rwa [abs_mul, abs_of_pos hδ]
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    have h4 : 0 < 1 + p u / q u * δ := sub_lt_iff_lt_add'.1 (lt_of_lt_of_le (by norm_num) h2)
    have h5 : A.along u = (1 + p u / q u * δ) * A.across u := by
      show p u + δ⁻¹ * q u = (1 + p u / q u * δ) * (δ⁻¹ * q u)
      field_simp
      exact add_comm _ _
    have h6 : A.across u ≠ 0 := mul_ne_zero (inv_ne_zero hδ.ne') hu
    refine ⟨h5 ▸ mul_ne_zero h4.ne' h6, ?_, ?_⟩
    · rw [inv_eq_one_div, div_sub_one h4.ne', abs_div, abs_of_pos h4, div_le_iff₀ h4, abs_le]
      constructor <;> linarith
    · rw [h5, ← mul_assoc, inv_mul_cancel₀ h4.ne', one_mul]
  obtain ⟨a₁, b₁, c₁⟩ := hσ (v 1) (by rw [hq]; exact div_ne_zero h₁ hD.ne') hδ₁
  obtain ⟨a₂, b₂, c₂⟩ := hσ (v 2) (by rw [hq]; exact div_ne_zero h₂ hD.ne') hδ₂
  refine ⟨A, ![0, (1 + p (v 1) / q (v 1) * δ)⁻¹, (1 + p (v 2) / q (v 2) * δ)⁻¹], rfl, b₁, b₂,
    fun h => ?_, fun b => ?_⟩
  · simp only [Matrix.cons_val_one, Matrix.cons_val] at h
    refine h₁₂ ?_
    rw [A.planeDet_eq, c₁, c₂, h]
    ring
  · have h0 : planeDet (v 0) (v 0) = 0 := by simp [planeDet, mul_comm]
    have hq0 : q (v 0) = 0 := by rw [hq, h0, zero_div]
    have hp0 : p (v 0) = 1 := by
      rw [hp, ← hx, ← hy, ← sq, ← sq]
      exact div_self hD.ne'
    fin_cases b
    · constructor
      · show p (v 0) + δ⁻¹ * q (v 0) ≠ 0
        rw [hq0, hp0]
        norm_num
      · show δ⁻¹ * q (v 0) = 0 * _
        rw [hq0, mul_zero, zero_mul]
    · exact ⟨a₁, c₁⟩
    · exact ⟨a₂, c₂⟩

end FloerLinks.ClearThird

end
