/-
Values that forget loops over discs forget the loops of a plane arc in the ball.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.FlatArc
import Canon.Lemmas.Lasagna.DiffeoIsotopy.LinearMaps

/-!
# Loops of a plane arc in the ball

A rotation of space carries the plane of the arc to the horizontal plane and keeps the unit ball,
so values that forget loops over discs forget the loops of every plane arc in the ball.

## Main results

* `FloerLinks.SphereLoops.exists_turn`: the motion that turns a plane horizontal.
* `FloerLinks.SphereLoops.hasBallLoops_of_discLoops`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Knot Set CategoryTheory Lasagna

noncomputable section

namespace FloerLinks.SphereLoops

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- A reflection keeps lengths. -/
theorem norm_vecMirror {u : E₃} (hu : u ≠ 0) (x : E₃) : ‖vecMirror u x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have h : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
  rw [vecMirror_apply, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, real_inner_comm x u]
  field_simp
  ring

/-- A plane through the origin is turned horizontal by a motion from the identity that ends at a
linear isometry. -/
theorem exists_turn {v : E₃} (hv : v ≠ 0) :
    ∃ (G : SpaceMotion ℝ) (T : E₃ →L[ℝ] E₃), (∀ x, G.toFun 0 x = x) ∧
      (∀ x, G.toFun 1 x = T x) ∧ (∀ x, ‖T x‖ = ‖x‖) ∧ ∀ x, ⟪x, v⟫ = 0 → T x 2 = 0 := by
  obtain ⟨s, hs, hsv⟩ : ∃ s : ℝ, s ≠ 0 ∧ 0 ≤ s * v 2 :=
    (le_total 0 (v 2)).elim (fun h => ⟨1, one_ne_zero, by linarith⟩)
      fun h => ⟨-1, by norm_num, by linarith⟩
  set q : E₃ := ‖s • v‖⁻¹ • (s • v) with hq_def
  have hq : ‖q‖ = 1 := norm_smul_inv_norm (smul_ne_zero hs hv)
  have hqv : ∀ x : E₃, ⟪x, v⟫ = 0 → ⟪x, q⟫ = 0 := fun x hx => by
    simp [hq_def, real_inner_smul_right, hx]
  have hq2 : 0 ≤ q 2 := by
    rw [hq_def]
    simp only [PiLp.smul_apply, smul_eq_mul]
    positivity
  have hoff : IsOffRay q axisVec := fun r hr e => by
    have h2 := congrArg (fun y : E₃ => y 2) e
    simp [axisVec] at h2
    nlinarith
  let u : ℝ → E₃ := fun t => axisVec + (1 - Real.smoothTransition t) • (q - axisVec)
  have hu : ∀ t, IsOffRay q (u t) := fun t => hoff.segment hq
    ⟨by linarith [Real.smoothTransition.le_one t], by linarith [Real.smoothTransition.nonneg t]⟩
  have huc : ContDiff ℝ ∞ u :=
    contDiff_const.add ((contDiff_const.sub Real.smoothTransition.contDiff).smul contDiff_const)
  let G : SpaceMotion ℝ := SpaceMotion.linear (fun t => axisSwing q (u t))
    (contDiff_axisSwing huc hu) fun t =>
      Function.LeftInverse.injective (axisSwingInv_axisSwing hq (hu t))
  have hq0 : q ≠ 0 := fun e => by simp [e] at hq
  have hu0 : u 0 = q := by simp [u, Real.smoothTransition.zero]
  have hu1 : u 1 = axisVec := by simp [u, Real.smoothTransition.one]
  have ha : ‖axisVec‖ = 1 := by simp [axisVec]
  have hne : q + axisVec ≠ 0 := by simpa [ha] using hoff.add_ne_zero
  have hnorm : ∀ x, ‖axisSwing q axisVec x‖ = ‖x‖ := fun x => by
    simp [axisSwing, ha, norm_vecMirror hne, norm_vecMirror hq0]
  refine ⟨G, axisSwing q axisVec, fun x => ?_, fun x => ?_, hnorm, fun x hx => ?_⟩
  · show axisSwing q (u 0) x = x
    have h2 : vecMirror ((2 : ℝ) • q) = vecMirror q := by
      ext1 y
      rw [vecMirror_apply, vecMirror_apply, norm_smul, real_inner_smul_left, smul_smul, hq]
      norm_num
      ring_nf
    simp [hu0, axisSwing, hq, ← two_smul ℝ q, h2, vecMirror_vecMirror hq0]
  · show axisSwing q (u 1) x = _
    rw [hu1]
  · let T : E₃ →ₗᵢ[ℝ] E₃ := ⟨(axisSwing q axisVec).toLinearMap, hnorm⟩
    have h : ⟪T x, T q⟫ = ⟪x, q⟫ := T.inner_map_map x q
    rw [hqv x hx, show T q = axisVec from axisSwing_self hq hoff] at h
    have h' : ⟪axisSwing q axisVec x, axisVec⟫ = 0 := h
    simpa [axisVec, EuclideanSpace.inner_single_right] using h'

variable {n : ℕ} {C : Type*} [Category C] (Ψ : Link.IsotopyFunctor (𝓡 3) E₃ n C)

/-- **Values that forget loops over discs forget the loops of a plane arc in the ball.** -/
theorem hasBallLoops_of_discLoops (hΨ : HasDiscLoops Ψ) : HasBallLoops Ψ := by
  rintro L i a b h ⟨v, hv, hplane⟩ f hf hin
  obtain ⟨G, T, h₀, h₁, hnorm, hflat⟩ := exists_turn hv
  let R : E₃ →ₗᵢ[ℝ] E₃ := ⟨T.toLinearMap, hnorm⟩
  have hL : ∀ j θ, G.move L 1 j θ = T (L j θ) := fun j θ => h₁ _
  have hd : ∀ θ, deriv (G.move L 1 i) θ = T (deriv (L i) θ) := fun θ => by
    rw [show (G.move L 1 i : ℝ → E₃) = fun θ => T (L i θ) from funext (hL i)]
    exact (T.hasFDerivAt.comp_hasDerivAt θ
      ((L.contDiff i).differentiable (by simp) θ).hasDerivAt).deriv
  have hinner : ∀ x y, ⟪T x, T y⟫ = ⟪x, y⟫ := R.inner_map_map
  refine map_eq_id_of_movedLoop Ψ G h₀ f (map_eq_id_of_horizontal Ψ hΨ (i := i) (a := a) (b := b)
    ⟨h.lt, h.lt_period, fun θ hθ => ?_, fun j θ hθ => ?_, ?_, ?_⟩ (fun θ hθ => ?_) _
    (fun t j θ hθ => ?_) fun t θ hθ => ?_)
  · rw [hL, hnorm]
    exact h.inside θ hθ
  · rw [hL, hnorm]
    exact h.outside j θ hθ
  · rw [hd, hL, hinner]
    exact h.enters
  · rw [hd, hL, hinner]
    exact h.leaves
  · rw [hL]
    exact hflat _ (hplane θ hθ)
  · show G.toFun 1 (f.toFun t j θ) = G.toFun 1 (L j θ)
    rw [hf t j θ hθ]
  · show ‖G.toFun 1 (f.toFun t i θ)‖ < 1
    rw [h₁, hnorm]
    exact hin t θ hθ

end FloerLinks.SphereLoops

end
