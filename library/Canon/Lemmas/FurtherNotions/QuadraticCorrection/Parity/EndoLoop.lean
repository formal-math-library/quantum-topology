/-
Loops of positive endomorphisms that fix an axis, and change of frames over discs.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.PositiveEndoLoop
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Lemmas.Topology.PoleDegree

/-!
# Changes of frames over two discs

A loop of positive endomorphisms of `ℝ × ℂ` compares two loops of frames that both extend over a
disc.  If the comparison in these frames fixes the axis and multiplies the plane by a function, the
loop is null-homotopic exactly when this function turns an even number of times.

## Main results

* `FurtherNotions.QuadraticCorrection.winds_unitDirection`: turns and the degree of the direction.
* `FurtherNotions.QuadraticCorrection.nullhomotopic_iff_even_degree`.
-/

open Set Metric Module Function Manifold3.KKT PoleDegree
open scoped Real

noncomputable section

namespace FurtherNotions.QuadraticCorrection

private abbrev V₃ : Type := ℝ × ℂ

/-- A function without zeros on the circle turns as often as its direction. -/
theorem winds_unitDirection (β : C(Circle, ℂ)) (hβ : ∀ z, β z ≠ 0) :
    Winds (fun θ => β (Circle.exp θ)) (Circle.degree (Circle.unitDirection β hβ)) := by
  obtain ⟨F, hF⟩ := Circle.exists_lift (Circle.unitDirection β hβ)
  have hn : ∀ z, (0 : ℝ) < ‖β z‖ := fun z => norm_pos_iff.2 (hβ z)
  refine ⟨fun θ => (Real.log ‖β (Circle.exp θ)‖ : ℂ) + F θ * Complex.I, ?_, fun θ => ?_, ?_⟩
  · have h1 : Continuous fun θ : ℝ => ‖β (Circle.exp θ)‖ := by fun_prop
    exact (Complex.continuous_ofReal.comp (h1.log fun θ => (hn _).ne')).add (by fun_prop)
  · rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (hn _), ← Circle.coe_exp, hF,
      Circle.coe_unitDirection, mul_div_cancel₀]
    exact Complex.ofReal_ne_zero.2 (hn _).ne'
  · have h1 := Circle.lift_add_two_pi F.continuous hF 0
    rw [zero_add] at h1
    simp only [Circle.exp_two_pi, Circle.exp_zero, h1]
    push_cast
    ring

/-- The determinant of an endomorphism that fixes the axis and multiplies the plane. -/
theorem det_eq_of_apply {A : V₃ →L[ℝ] V₃} {β : ℂ} (h1 : A (1, 0) = (1, 0))
    (h2 : ∀ ζ, (A (0, ζ)).2 = β * ζ) : A.det = ‖β‖ ^ 2 := by
  show LinearMap.det (A : V₃ →ₗ[ℝ] V₃) = _
  rw [Manifold3.det_eq_det_matrix, Matrix.det_fin_three, Complex.sq_norm, Complex.normSq_apply]
  simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
    Manifold3.realComplexBasis_two, Manifold3.realComplexBasis_repr_zero,
    Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two, h1, h2]

/-- A loop of endomorphisms that fix the axis and multiply the plane by a function is homotopic to
the turns by the direction of the function. -/
theorem homotopic_turnMap {U : C(Circle, posEndo)} {β : C(Circle, ℂ)} (hβ : ∀ z, β z ≠ 0)
    (h1 : ∀ z, (U z : V₃ →L[ℝ] V₃) (1, 0) = (1, 0))
    (h2 : ∀ z ζ, ((U z : V₃ →L[ℝ] V₃) (0, ζ)).2 = β z * ζ) :
    U.Homotopic (turnMap (Circle.unitDirection β hβ)) := by
  let V := turnMap (Circle.unitDirection β hβ)
  have hV : ∀ z v, (V z : V₃ →L[ℝ] V₃) v = (v.1, β z / ‖β z‖ * v.2) := fun z v => rfl
  let A : unitInterval × Circle → V₃ →L[ℝ] V₃ := fun p =>
    (1 - (p.1 : ℝ)) • (U p.2 : V₃ →L[ℝ] V₃) + (p.1 : ℝ) • (V p.2 : V₃ →L[ℝ] V₃)
  have hA1 : ∀ p, A p (1, 0) = (1, 0) := fun p => by
    simp [A, h1, hV]
  have hA2 : ∀ p ζ, (A p (0, ζ)).2 =
      (((1 - (p.1 : ℝ)) + (p.1 : ℝ) / ‖β p.2‖ : ℝ) : ℂ) * β p.2 * ζ := fun p ζ => by
    simp only [A, add_apply, smul_apply, Prod.snd_add, Prod.smul_snd, h2, hV, Complex.real_smul]
    push_cast
    ring
  have hA : ∀ p, A p ∈ posEndo := fun p => by
    have h3 : 0 < ‖β p.2‖ := norm_pos_iff.2 (hβ _)
    have h4 : 0 < (1 - (p.1 : ℝ)) + (p.1 : ℝ) / ‖β p.2‖ := by
      rcases p.1.2.1.eq_or_lt with h | h
      · rw [← h]
        norm_num
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 p.1.2.2) (div_pos h h3)
    rw [mem_posEndo, det_eq_of_apply (hA1 p) (hA2 p), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg h4.le]
    positivity
  have hc : Continuous A := by
    have h3 : ∀ B : C(Circle, posEndo), Continuous fun p : unitInterval × Circle =>
        (B p.2 : V₃ →L[ℝ] V₃) := fun B =>
      continuous_subtype_val.comp (B.continuous.comp continuous_snd)
    have h5 : Continuous fun p : unitInterval × Circle => (p.1 : ℝ) := by fun_prop
    exact ((continuous_const.sub h5).smul (h3 U)).add (h5.smul (h3 V))
  exact ⟨⟨⟨fun p => ⟨A p, hA p⟩, hc.subtype_mk _⟩,
    fun z => Subtype.ext (ContinuousLinearMap.ext fun v => by simp [A]),
    fun z => Subtype.ext (ContinuousLinearMap.ext fun v => by simp [A, V])⟩⟩

/-- **Changes of frames over two discs.**  If `g` compares two null-homotopic loops of frames and
the comparison in these frames fixes the axis and multiplies the plane by a function, then `g` is
null-homotopic exactly when the function turns an even number of times. -/
theorem nullhomotopic_iff_even_degree {g B B' U : C(Circle, posEndo)} (hB : B.Nullhomotopic)
    (hB' : B'.Nullhomotopic) (h : g * B' = B * U) {β : C(Circle, ℂ)} (hβ : ∀ z, β z ≠ 0)
    (h1 : ∀ z, (U z : V₃ →L[ℝ] V₃) (1, 0) = (1, 0))
    (h2 : ∀ z ζ, ((U z : V₃ →L[ℝ] V₃) (0, ζ)).2 = β z * ζ) :
    g.Nullhomotopic ↔ Even (Circle.degree (Circle.unitDirection β hβ)) := by
  have e1 := homotopic_mul (ContinuousMap.Homotopic.refl g) (homotopic_one_of_nullhomotopic hB')
  have e2 := homotopic_mul (homotopic_one_of_nullhomotopic hB) (homotopic_turnMap hβ h1 h2)
  rw [loop_mul_one, h] at e1
  rw [loop_one_mul] at e2
  rw [← nullhomotopic_congr e1, nullhomotopic_congr e2, nullhomotopic_turnMap_iff]

end FurtherNotions.QuadraticCorrection

end
