/-
The core of the solid torus over a ball which shows the picture of a crossing.
-/
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusTube
import Canon.Lemmas.Topology.CircleDegree

/-!
# The core of the tube over the ball

## Main result

* `FurtherProofs.SkeinTriangle.IsTripleCover.exists_core`: the core of the open solid torus over
  the ball goes an odd number of times round the second direction of the three-torus.
-/

open Kirby (ProjectivePlane)
open scoped Manifold ContDiff ComplexConjugate
open Function Manifold

noncomputable section

namespace FurtherProofs.SkeinTriangle

private theorem exp_pi : Circle.exp Real.pi = -1 :=
  Circle.ext (by simp [Complex.exp_pi_mul_I])

/-- A map of the circle which avoids a point has degree zero. -/
private theorem degree_eq_zero {f : C(Circle, Circle)} (h : ∀ z, f z ≠ -1) :
    Circle.degree f = 0 := by
  refine Circle.degree_eq_of_lift (F := fun t => Complex.arg (f (Circle.exp t)))
    (continuous_iff_continuousAt.2 fun t => ?_) (fun t => Circle.exp_arg _) (t := 0) (by simp)
  refine ContinuousAt.comp (f := fun t : ℝ => (f (Circle.exp t) : ℂ)) (Complex.continuousAt_arg
    (Complex.mem_slitPlane_iff_arg.2 ⟨fun h1 => h (Circle.exp t) ?_, Circle.coe_ne_zero _⟩))
    (by fun_prop)
  rw [← Circle.exp_arg (f (Circle.exp t)), h1, exp_pi]

/-- A map of the circle which commutes with conjugation and has opposite values at the two real
points has odd degree. -/
private theorem odd_degree {f : C(Circle, Circle)} (hf : ∀ z, f z⁻¹ = (f z)⁻¹)
    (h : f (-1) = -f 1) : Odd (Circle.degree f) := by
  obtain ⟨F, hF⟩ := Circle.exists_lift f
  obtain ⟨k, hk⟩ := Circle.exists_int_of_exp_eq (F := fun t => F (-t)) (G := fun t => -F t)
    (by fun_prop) (by fun_prop) fun t => by
      rw [hF, Circle.exp_neg, hf, Circle.exp_neg, hF]
  have h1 := hk 0
  have h2 := hk Real.pi
  have h3 := Circle.lift_add_two_pi F.continuous hF (-Real.pi)
  simp only [neg_zero] at h1
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h3
  have h4 : F Real.pi = F 0 + Circle.degree f * Real.pi := by linarith
  rw [← exp_pi, ← hF, h4, Circle.exp_add, ← Circle.exp_zero, ← hF, ← mul_neg_one,
    mul_right_inj] at h
  refine Int.not_even_iff_odd.1 fun ⟨r, hr⟩ => ?_
  rw [hr, show ((r + r : ℤ) : ℝ) * Real.pi = r * (2 * Real.pi) by push_cast; ring,
    Circle.exp_int_mul_two_pi] at h
  have h5 := congrArg (fun z : Circle => (z : ℂ).re) h
  norm_num at h5

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {τ : Fin 3 → ℝ}
  {c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞} {Θ : ProjectivePlane → ℝ × ProjectivePlane}
  {β : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {B : EuclideanSpace ℝ (Fin 3) → CircleSphere}
  {σ : Circle × ℂ → FlatTorus 3}

/-- **The core** goes an odd number of times round the second direction. -/
theorem IsTripleCover.exists_core (hΘ : IsTripleCover h τ c Θ β) (hc : IsClock τ c)
    (hh : IsSaddleRadius h) (h₁ : τ 2 + 1 ≤ τ 1) (hB : IsTorusBall B) (hσ : Continuous σ)
    (hσB : ∀ x, torusFold (σ x) = B (β x)) (hσ' : ∀ a w, σ (a⁻¹, conj w) = torusTurn (σ (a, w))) :
    ∃ (l : ℝ → EuclideanSpace ℝ (Fin 3)) (m : ℤ), Continuous l ∧ Odd m ∧
      (∀ t, FlatTorus.proj (l t) = σ (Circle.exp t, 0)) ∧
        ∀ t, l (t + 2 * Real.pi) = l t + EuclideanSpace.single 1 (m : ℝ) := by
  let f (i : Fin 3) : C(Circle, Circle) := ⟨fun z => FlatTorus.toPiCircle (σ (z, 0)) i,
    (contMDiff_toPiCircle_apply i).continuous.comp (hσ.comp (by fun_prop))⟩
  have h0 (z : Circle) : (f 0 z, pillow (f 1 z) (f 2 z)) = B (β (z, 0)) := hσB (z, 0)
  have hf0 : Circle.degree (f 0) = 0 := degree_eq_zero fun z => by
    rw [show f 0 z = (B (β (z, 0))).1 from congrArg Prod.fst (h0 z)]
    exact hB.fst_ne _
  have hf2 : Circle.degree (f 2) = 0 := degree_eq_zero fun z hz => by
    have h2 := hB.pos (β (z, 0))
    rw [← h0, pillow_apply_one_pos_iff, hz] at h2
    norm_num at h2
  have h2 (a : Circle) (ha : a⁻¹ = a) :
      β (a, 0) ∈ SingularCube.longArcs ∧ ∃ b > 0, β (a, 0) 0 = b * (a : ℂ).re := by
    obtain ⟨b, hb, h2⟩ := hΘ.exists_apply_eq hc h₁ a 0
    exact ⟨(hΘ.rest_mem_longArcs_iff hc h₁ hh _).2 (Prod.ext ha (map_zero _)), b 0, hb 0,
      congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h2⟩
  have h3 : f 1 1 = 1 := by
    obtain ⟨h3, b, hb, h4⟩ := h2 1 inv_one
    have h5 := (congrArg Prod.snd (h0 1)).trans ((hB.eq_corner_zero_iff _).2 ⟨h3, by simpa [h4]⟩)
    rcases pillow_eq_iff.1 h5 with h6 | h6
    · exact h6.1
    · exact h6.1.trans inv_one
  have h4 : f 1 (-1) = -1 := by
    obtain ⟨h3, b, hb, h4⟩ := h2 (-1) inv_neg_one
    have h5 := (congrArg Prod.snd (h0 (-1))).trans
      ((hB.eq_corner_one_iff _).2 ⟨h3, by simpa [h4]⟩)
    rcases pillow_eq_iff.1 h5 with h6 | h6
    · exact h6.1
    · exact h6.1.trans inv_neg_one
  have hf1 : Odd (Circle.degree (f 1)) := odd_degree (fun z => by
    have h5 := hσ' z 0
    rw [map_zero] at h5
    exact (congrArg (FlatTorus.toPiCircle · 1) h5).trans (congrFun (toPiCircle_torusTurn _) 1))
      (by rw [h3, h4])
  choose F hF using fun i => Circle.exists_lift (f i)
  refine ⟨fun t => WithLp.toLp 2 fun i => F i t / (2 * Real.pi), Circle.degree (f 1), by fun_prop,
    hf1, fun t => FlatTorus.bijective_toPiCircle.1 ?_, fun t => ?_⟩
  · rw [FlatTorus.toPiCircle_proj]
    funext i
    exact (congrArg Circle.exp (mul_div_cancel₀ (F i t) (by positivity))).trans (hF i t)
  · ext i
    have h5 : F i (t + 2 * Real.pi) / (2 * Real.pi) =
        F i t / (2 * Real.pi) + Circle.degree (f i) := by
      rw [Circle.lift_add_two_pi (F i).continuous (hF i) t]
      field_simp
    refine h5.trans ?_
    fin_cases i
    · simp [hf0]
    · simp
    · simp [hf2]

end FurtherProofs.SkeinTriangle
