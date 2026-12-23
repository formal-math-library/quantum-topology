/-
Two values of the Chern–Simons functional.
-/
import Canon.Gauge.ChernSimons
import Canon.Lemmas.Gauge.ChernSimons.Rotation
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Manifold.Orientation.Euclidean

/-!
# Two values of the Chern–Simons functional

* `Gauge.exists_connection_unitaryGroup_one_chernSimons_eq_half`: over `ℝ³` there is a
  `U(1)`-connection, of the form `χ (dx₀ + x₂ dx₁) i` with `∫ χ ^ 2 = 4 π²`, whose Chern–Simons
  functional is `1 / 2`.
* `Gauge.chernSimons_flatTorusLinear_so3`: on the flat torus `ℝ³ / ℤ³` the connection
  `t (X₀ dx₀ + X₁ dx₁ + X₂ dx₂)`, where `Xᵢ` is the image of the `i`-th basis vector under
  `Gauge.so3Linear`, has the Chern–Simons functional `-4 t ^ 3 / π²`.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open MeasureTheory Manifold

namespace Gauge

/-- Over `ℝ³` there is a `U(1)`-connection whose Chern–Simons functional is `1 / 2`: the
connection `χ (dx₀ + x₂ dx₁) i` for a smooth function `χ` with compact support and
`∫ χ ^ 2 = 4 π²`. -/
theorem exists_connection_unitaryGroup_one_chernSimons_eq_half :
    ∃ A : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Matrix.unitaryGroup (Fin 1) ℂ),
      chernSimons (Manifold.Orientation.euclidean 3) A = 1 / 2 := by
  obtain ⟨χ, hχ, hc, hint⟩ := exists_contDiff_integral_sq_eq
    (c := 4 * Real.pi ^ 2) (by positivity)
  have hX : (Matrix.of ![![Complex.I]] : Matrix (Fin 1) (Fin 1) ℂ) ∈
      lieAlgebra (Matrix.unitaryGroup (Fin 1) ℂ) := by
    rw [mem_lieAlgebra_unitaryGroup_iff]
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp
  have h1 := (integral_csFormOf_traceCLM_of_le_unitaryGroup le_rfl
    (Manifold.Orientation.euclidean 3) (2 / 3) (Connection.smulAbelian hX χ hχ)).trans
      (congrArg Complex.ofReal (integral_csForm_smulAbelian hX χ hχ hc (2 / 3)))
  rw [reTrace_I_mul_I, hint] at h1
  refine ⟨Connection.smulAbelian hX χ hχ, ?_⟩
  unfold chernSimons
  refine (congrArg (fun t : ℂ => 1 / (8 * (Real.pi : ℂ) ^ 2) * t) h1).trans ?_
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  norm_num

/-- On the flat three-torus the connection `t (X₀ dx₀ + X₁ dx₁ + X₂ dx₂)` with constant
coefficients, where `Xᵢ` is the image of the `i`-th basis vector under `Gauge.so3Linear`, has
the Chern–Simons functional `-4 t ^ 3 / π²`.  The group `G` is any group of matrices whose Lie
algebra contains the coefficients, for instance the rotation group. -/
theorem chernSimons_flatTorusLinear_so3 {G : Submonoid (Matrix (Fin 3) (Fin 3) ℂ)} (t : ℝ)
    (hΛ : ∀ v, (t • so3Linear) v ∈ lieAlgebra G) :
    chernSimons (FlatTorus.orientation 3) (Connection.flatTorusLinear (t • so3Linear) hΛ) =
      ((-(4 * t ^ 3 / Real.pi ^ 2) : ℝ) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold chernSimons
  rw [show chernSimons.form (Connection.flatTorusLinear (t • so3Linear) hΛ) =
    (Connection.flatTorusLinear (t • so3Linear) hΛ).csFormOf (traceCLM 3) (2 / 3) from rfl,
    integral_csFormOf_flatTorus_so3]
  push_cast
  field_simp
  ring

end Gauge
