/-
Constant eigenvectors of the extended Hessian at the radial connections.
-/
import Canon.Lemmas.FurtherNotions.PoincareGrade.RadialTerm

/-!
# Constant eigenvectors at `s (i, j, k)`

The matrix of order zero at `s (i, j, k)` has the eigenvector `(0, i, j, k)` with the eigenvalue
`4 s - 2` and the eigenvectors `(q, r ⁅i, q⁆, r ⁅j, q⁆, r ⁅k, q⁆)`, `q` an imaginary quaternion,
with the eigenvalue `s - 1 + √((s - 1)² + 8 s²)`.  For `0 ≤ s ≤ 1` its other eigenvalues on
imaginary vectors are less than `-17 / 10`.

## Main results

* `FurtherNotions.PoincareGrade.mem_span_modes`: the eigenvectors with eigenvalue above `-17 / 10`.
-/

open Module InstantonFloer.Closed FarTopology.InstantonClosed GaugeAnalysis.SphereGrade
open scoped Quaternion RealInnerProductSpace
open SingularInstanton (imUnit)

noncomputable section

namespace FurtherNotions.PoincareGrade

/-- The four eigenvectors: three for `q = i, j, k`, and `(0, i, j, k)`. -/
def modes (s : ℝ) : Fin 4 → PairSpace :=
  ![WithLp.toLp 2 ![imUnit 0, 0, (-2 * radialCoeff s) • imUnit 2, (2 * radialCoeff s) • imUnit 1],
    WithLp.toLp 2 ![imUnit 1, (2 * radialCoeff s) • imUnit 2, 0, (-2 * radialCoeff s) • imUnit 0],
    WithLp.toLp 2 ![imUnit 2, (-2 * radialCoeff s) • imUnit 1, (2 * radialCoeff s) • imUnit 0, 0],
    WithLp.toLp 2 ![0, imUnit 0, imUnit 1, imUnit 2]]

/-- Their eigenvalues. -/
def modeValue (s : ℝ) : Fin 4 → ℝ := ![radialValue s, radialValue s, radialValue s, 4 * s - 2]

/-- The other eigenvalue on pairs of the first form is below `-17 / 10`. -/
theorem lt_radialValue_add (s : ℝ) : 17 / 10 < radialValue s + 2 - 2 * s := by
  have h : s + 7 / 10 < √((s - 1) ^ 2 + 8 * s ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith [sq_nonneg (s - 17 / 80)])
  rw [radialValue]
  linarith

/-- **They are eigenvectors.** -/
theorem radialTerm_modes (s : ℝ) (b : Fin 4) :
    radialTerm s (modes s b) = modeValue s b • modes s b := by
  have hd : 0 < radialValue s + 2 - 2 * s := by linarith [lt_radialValue_add s]
  have h1 : radialCoeff s * (radialValue s + 2 - 2 * s) = s := div_mul_cancel₀ s hd.ne'
  have h2 : 8 * s * radialCoeff s = radialValue s := by
    rw [radialCoeff, mul_div_assoc', div_eq_iff hd.ne', radialValue_mul]
    ring
  obtain ⟨p1, p2, p3⟩ := radialTerm_apply s (modes s b)
  have p0 := radialTerm_apply_zero s (modes s b)
  ext k : 1
  fin_cases b <;> fin_cases k <;>
    simp [modes, modeValue, Ring.lie_def] at p0 p1 p2 p3 ⊢ <;>
    simp only [p0, p1, p2, p3] <;> ext <;>
    simp [imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK] <;> linarith

/-- They are linearly independent. -/
theorem linearIndependent_modes (s : ℝ) : LinearIndependent ℝ (modes s) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h := fun k => congrArg (fun v : PairSpace => v k) hg
  have h0 := h 0
  have h3 := h 3
  simp [Fin.sum_univ_four, modes] at h0 h3
  have a0 := congrArg QuaternionAlgebra.imI h0
  have a1 := congrArg QuaternionAlgebra.imJ h0
  have a2 := congrArg QuaternionAlgebra.imK h0
  have a3 := congrArg QuaternionAlgebra.imK h3
  simp [imUnit_imI, imUnit_imJ, imUnit_imK] at a0 a1 a2 a3
  intro b
  fin_cases b <;> assumption

/-- **The eigenvectors with eigenvalue above `-17 / 10`.** -/
theorem mem_span_modes {s ν : ℝ} (h0 : 0 ≤ s) (hν : -(17 / 10) < ν) {p : PairSpace}
    (hp : p ∈ imaginaryValues) (h : radialTerm s p = ν • p) :
    p ∈ Submodule.span ℝ (modes s '' {b | modeValue s b = ν}) := by
  have hd := lt_radialValue_add s
  have hr : radialCoeff s * (radialValue s + 2 - 2 * s) = s :=
    div_mul_cancel₀ s (by linarith : radialValue s + 2 - 2 * s ≠ 0)
  obtain ⟨p1, p2, p3⟩ := radialTerm_apply s p
  have p0 := radialTerm_apply_zero s p
  rw [h] at p0 p1 p2 p3
  have key : ∀ x y z : ℝ, 2 * s * (z - y) = ν * x → ν * y = -2 * y - 2 * s * z - 2 * s * x →
      ν * z = -2 * z - 2 * s * y + 2 * s * x →
      y = -2 * radialCoeff s * x ∧ z = 2 * radialCoeff s * x ∧ (x = 0 ∨ radialValue s = ν) := by
    intro x y z e1 e2 e3
    have hz : z = -y := by
      have h2 : (ν + 2 + 2 * s) * (y + z) = 0 := by linear_combination e2 + e3
      linarith [(mul_eq_zero.1 h2).resolve_left (by linarith)]
    subst hz
    have hx : (ν - radialValue s) * x = 0 := by
      have h2 : (ν + (radialValue s + 2 - 2 * s)) * ((ν - radialValue s) * x) = 0 := by
        linear_combination (-x) * radialValue_mul s - (ν + 2 - 2 * s) * e1 - 4 * s * e2
      exact (mul_eq_zero.1 h2).resolve_left (by linarith)
    rcases mul_eq_zero.1 hx with h2 | h2
    · have h3 : (radialValue s + 2 - 2 * s) * (y + 2 * radialCoeff s * x) = 0 := by
        linear_combination e2 - y * h2 + 2 * x * hr
      have h4 := (mul_eq_zero.1 h3).resolve_left (by linarith)
      exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
    · have h3 : (ν + 2) * y = 0 := by
        rw [h2] at e1 e2
        linear_combination e2 - (1 / 2) * e1
      have h4 := (mul_eq_zero.1 h3).resolve_left (by linarith)
      exact ⟨by rw [h4, h2, mul_zero], by rw [h4, h2, mul_zero, neg_zero], Or.inl h2⟩
  have hi := fun k => hp k
  have x0 := congrArg QuaternionAlgebra.imI p0
  have x1 := congrArg QuaternionAlgebra.imJ p0
  have x2 := congrArg QuaternionAlgebra.imK p0
  have m00 := congrArg QuaternionAlgebra.imI p1
  have m01 := congrArg QuaternionAlgebra.imJ p1
  have m02 := congrArg QuaternionAlgebra.imK p1
  have m10 := congrArg QuaternionAlgebra.imI p2
  have m11 := congrArg QuaternionAlgebra.imJ p2
  have m12 := congrArg QuaternionAlgebra.imK p2
  have m20 := congrArg QuaternionAlgebra.imI p3
  have m21 := congrArg QuaternionAlgebra.imJ p3
  have m22 := congrArg QuaternionAlgebra.imK p3
  simp [Ring.lie_def, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK]
    at x0 x1 x2 m00 m01 m02 m10 m11 m12 m20 m21 m22
  obtain ⟨a1, a2, a3⟩ := key (p 0).imI (p 2).imK (p 3).imJ (by linarith) (by linarith) (by linarith)
  obtain ⟨b1, b2, b3⟩ := key (p 0).imJ (p 3).imI (p 1).imK (by linarith) (by linarith) (by linarith)
  obtain ⟨c1, c2, c3⟩ := key (p 0).imK (p 1).imJ (p 2).imI (by linarith) (by linarith) (by linarith)
  have hdiag : ∀ x y : ℝ, (ν + 2 + 2 * s) * (x - y) = 0 → x = y := fun x y h =>
    sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (by linarith))
  have d1 : (p 2).imJ = (p 1).imI := hdiag _ _ (by linear_combination m11 - m00)
  have d2 : (p 3).imK = (p 1).imI := hdiag _ _ (by linear_combination m22 - m00)
  have d3 : (ν - (4 * s - 2)) * (p 1).imI = 0 := by
    rw [d1, d2] at m00
    linear_combination m00
  have hsum : p = ∑ b, (![(p 0).imI, (p 0).imJ, (p 0).imK, (p 1).imI] : Fin 4 → ℝ) b •
      modes s b := by
    ext k : 1
    fin_cases k <;> ext <;>
      simp [modes, Fin.sum_univ_four, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK, hi] <;>
      linarith
  rw [hsum]
  refine Submodule.sum_mem _ fun b _ => ?_
  have hb : (![(p 0).imI, (p 0).imJ, (p 0).imK, (p 1).imI] : Fin 4 → ℝ) b = 0 ∨
      modeValue s b = ν := by
    fin_cases b
    · exact a3
    · exact b3
    · exact c3
    · refine (mul_eq_zero.1 d3).symm.imp id fun h => ?_
      simp only [modeValue]
      change 4 * s - 2 = ν
      linarith
  rcases hb with hb | hb
  · rw [hb, zero_smul]
    exact zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hb, rfl⟩)

end FurtherNotions.PoincareGrade
