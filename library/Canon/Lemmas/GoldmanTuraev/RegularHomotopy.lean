/-
Regular homotopies of closed curves in a planar surface.
-/
import Canon.Lemmas.BorderedFloer.RegularHomotopy.Oscillation
import Canon.Lemmas.GoldmanTuraev.Geometry.PlaneCurves
import Canon.Lemmas.GoldmanTuraev.Geometry.Representatives
import Canon.Lemmas.GoldmanTuraev.SmoothHomotopy

/-!
# Regular homotopies in a planar surface

Two immersed closed curves in the interior of a planar surface that are freely homotopic and have
one rotation number are regularly homotopic: the curves of a smooth free homotopy become immersed by
a small, fast oscillation.  So every free class of the surface has, up to regular homotopy, exactly
one immersed curve of rotation number `0`.

## Main results

* `GoldmanTuraev.exists_regularHomotopy`: the regular homotopy.
* `GoldmanTuraev.exists_regularHomotopy_of_hasRotationNumberZero`: the case of rotation number `0`.
-/

open scoped Manifold ContDiff Real
open BorderedFloer.RegularHomotopy Function Set

noncomputable section

namespace GoldmanTuraev

variable {n : ℕ} {P : PlanarSurface n}

/-- The coordinates of the plane. -/
def planeProd : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

/-- The rotation number of an immersed closed curve is its turning. -/
theorem exists_hasTurning_planeCurve {α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯}
    (hα : ∀ u, planeVel α u ≠ 0) :
    ∃ m : ℤ, HasTurning (fun t => planeProd (planeCurve α (2 * π * t))) m ∧
      rotationNumber (planeVel α) 0 (2 * π) = m := by
  have hd (t : ℝ) : HasDerivAt (fun t => planeProd (planeCurve α (2 * π * t)))
      (planeProd ((2 * π) • planeVel α (2 * π * t))) t :=
    planeProd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_planeCurve α (2 * π * t)).scomp t
      (by simpa using (hasDerivAt_id t).const_mul (2 * π)))
  obtain ⟨m, θ, hθ, hv, hp⟩ := exists_hasTurning_of_periodic
    (γ := fun t => planeProd (planeCurve α (2 * π * t)))
    (planeProd.contDiff.comp ((contDiff_planeCurve α).comp (contDiff_const.mul contDiff_id)))
    (fun t => by
      rw [(hd t).deriv, ne_eq, EmbeddingLike.map_eq_zero_iff]
      exact smul_ne_zero Real.two_pi_pos.ne' (hα _))
    fun t => by
      rw [(hd _).deriv, (hd _).deriv, planeVel, planeVel, mul_add, mul_one, Circle.exp_add_two_pi]
  refine ⟨m, ⟨θ, hθ, hv, hp⟩, ?_⟩
  rw [rotationNumber_eq (φ := fun u => θ (u / (2 * π))) Real.two_pi_pos.le (fun t _ => hα t)
    ⟨(hθ.continuous.comp (continuous_id.div_const _)).continuousOn, fun u _ => ?_⟩]
  · have h1 := hp 0
    rw [zero_add] at h1
    rw [div_self Real.two_pi_pos.ne', zero_div, h1]
    field_simp
    ring
  · obtain ⟨a, ha, e⟩ := hv (u / (2 * π))
    rw [(hd _).deriv, mul_div_cancel₀ _ Real.two_pi_pos.ne'] at e
    have e' : (2 * π) • planeVel α u = a • (!₂[Real.cos (θ (u / (2 * π))),
        Real.sin (θ (u / (2 * π)))] : EuclideanSpace ℝ (Fin 2)) :=
      planeProd.injective (e.trans (by simp [planeProd, rotate]))
    refine (eq_norm_smul_of_pos (r := (2 * π)⁻¹ * a)
      (mul_pos (inv_pos.2 Real.two_pi_pos) ha) ?_).1
    rw [mul_smul, ← e', inv_smul_smul₀ Real.two_pi_pos.ne']

/-- The velocities of a smooth family of curves are continuous. -/
theorem continuous_deriv_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ → ℝ → E} (hK : ContDiff ℝ ∞ (uncurry K)) :
    Continuous fun x : ℝ × ℝ => deriv (K x.1) x.2 := by
  have h (x : ℝ × ℝ) : deriv (K x.1) x.2 = fderiv ℝ (uncurry K) x (0, 1) := by
    have h1 : HasDerivAt (fun t : ℝ => (x.1, t)) (0, 1) x.2 :=
      (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
    exact ((hK.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt x.2 h1).deriv
  simp only [h]
  exact (hK.continuous_fderiv (by simp)).clm_apply continuous_const

/-- **Regular homotopy in a planar surface.**  Freely homotopic immersed closed curves with one
rotation number are joined by a smooth family of immersed curves. -/
theorem exists_regularHomotopy {α β : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯}
    (hα : ∀ z, Goldman.circleVelocity α z ≠ 0) (hβ : ∀ z, Goldman.circleVelocity β z ≠ 0)
    (hc : interiorClass ⟨α, α.contMDiff.continuous⟩ = interiorClass ⟨β, β.contMDiff.continuous⟩)
    (hr : rotationNumber (fun u => Goldman.circleVelocity α (Circle.exp u)) 0 (2 * π) =
      rotationNumber (fun u => Goldman.circleVelocity β (Circle.exp u)) 0 (2 * π)) :
    ∃ F : ℝ → C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2) ∞ (fun p : ℝ × Circle => F p.1 p.2) ∧
        (∀ u z, Goldman.circleVelocity (F u) z ≠ 0) ∧ F 0 = α ∧ F 1 = β := by
  obtain ⟨H, hH, h0, h1⟩ := exists_contMDiff_homotopy α β hc
  obtain ⟨m, ⟨θ₀, hθ₀, hv₀, hp₀⟩, hm⟩ := exists_hasTurning_planeCurve fun u => hα (Circle.exp u)
  obtain ⟨m', ⟨θ₁, hθ₁, hv₁, hp₁⟩, hm'⟩ := exists_hasTurning_planeCurve fun u => hβ (Circle.exp u)
  obtain rfl : m = m' := by exact_mod_cast hm.symm.trans (hr.trans hm')
  -- the smooth homotopy in coordinates
  let K : ℝ → ℝ → ℝ × ℝ := fun u t => planeProd (H (u, Circle.exp (2 * π * t)))
  have hK : ContDiff ℝ ∞ (uncurry K) := by
    refine planeProd.contDiff.comp (contMDiff_iff_contDiff.1 (contMDiff_subtype_val.comp
      (hH.comp (contDiff_fst.contMDiff.prodMk (contMDiff_circleExp.comp ?_)))))
    exact (contDiff_const.mul contDiff_snd).contMDiff
  have hK0 : K 0 = fun t => planeProd (planeCurve α (2 * π * t)) :=
    funext fun t => by simp only [K, h0 0 le_rfl, planeCurve]
  have hK1 : K 1 = fun t => planeProd (planeCurve β (2 * π * t)) :=
    funext fun t => by simp only [K, h1 1 le_rfl, planeCurve]
  have hKp (u t : ℝ) : K u (t + 1) = K u t := by
    simp only [K, mul_add, mul_one, Circle.exp_add_two_pi]
  -- the room around it
  let S : Set (ℝ × ℝ) := uncurry K '' Icc 0 1 ×ˢ Icc 0 1
  have hS : S ⊆ planeProd.symm ⁻¹' P.openPart := by
    rintro - ⟨x, -, rfl⟩
    simp [K, uncurry]
  obtain ⟨δ, hδ, hSδ⟩ := ((isCompact_Icc.prod isCompact_Icc).image
    hK.continuous).exists_thickening_subset_open
      (P.openPart.isOpen.preimage planeProd.symm.continuous) hS
  obtain ⟨c, G, hcl, -, -, hGs, hG, hGp, hGd, hGi, hG0, hG1⟩ := exists_immersed_family (p := 0)
    hK.continuous (continuous_deriv_snd hK)
    (fun u => hK.comp (contDiff_const.prodMk contDiff_id)) (fun u t => by rw [hKp, add_zero])
    hθ₀ (hK0 ▸ hv₀) hp₀ hθ₁ (hK1 ▸ hv₁) hp₁ hδ
  have hmem (u t : ℝ) : planeProd.symm (G u t) ∈ P.openPart := by
    refine hSδ (Metric.mem_thickening_iff.2 ⟨K (c u) t, ⟨(c u, Int.fract t),
      ⟨hcl u, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩, dist_comm (K (c u) t) (G u t) ▸
        hGd u t⟩)
    show K (c u) (t - ⌊t⌋) = K (c u) t
    simpa using Function.Periodic.sub_int_mul_eq (f := K (c u)) (hKp (c u)) (n := ⌊t⌋) (x := t)
  have hsm (u : ℝ) : ContDiff ℝ ∞ fun t => planeProd.symm (G u t) :=
    planeProd.symm.contDiff.comp (hGs u)
  have hper (u : ℝ) : Periodic (fun t => planeProd.symm (G u t)) 1 := fun t => by
    simp only [hGp, add_zero]
  let F (u : ℝ) : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯ :=
    interiorCurve _ (hsm u) (hper u) (hmem u)
  have hF (u t : ℝ) : (F u (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 2)) =
      planeProd.symm (G u t) := coe_interiorCurve t
  refine ⟨F, Manifold.contMDiff_opens_iff.2 fun p => ?_, fun u z => ?_, ?_, ?_⟩
  · have e : (fun q : ℝ × Circle => (F q.1 q.2 : EuclideanSpace ℝ (Fin 2))) = fun q =>
        planeProd.symm (G q.1 ((2 * π)⁻¹ * Manifold.circleSection p.2 q.2)) := funext fun q => by
      rw [← hF, mul_inv_cancel_left₀ Real.two_pi_pos.ne', Manifold.circleExp_circleSection]
    rw [e]
    have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => planeProd.symm (G x.1 ((2 * π)⁻¹ * x.2)) :=
      planeProd.symm.contDiff.comp ((hG hK).comp
        (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
    exact (h2.contMDiff _).comp p (contMDiffAt_fst.prodMk_space
      ((Manifold.contMDiffAt_circleSection p.2).comp p contMDiffAt_snd))
  · obtain ⟨t, rfl⟩ := Circle.exists_exp_two_pi_mul z
    rw [circleVelocity_interiorCurve]
    refine smul_ne_zero (inv_ne_zero Real.two_pi_pos.ne') ?_
    have h2 : HasDerivAt (fun t => planeProd.symm (G u t)) (planeProd.symm (deriv (G u) t)) t :=
      planeProd.symm.hasFDerivAt.comp_hasDerivAt t
        ((hGs u).differentiable (by simp) t).hasDerivAt
    rw [h2.deriv, ne_eq, EmbeddingLike.map_eq_zero_iff]
    exact hGi u t
  · refine DFunLike.ext _ _ fun z => Subtype.ext ?_
    obtain ⟨t, rfl⟩ := Circle.exists_exp_two_pi_mul z
    rw [hF, hG0, hK0, ContinuousLinearEquiv.symm_apply_apply, planeCurve]
  · refine DFunLike.ext _ _ fun z => Subtype.ext ?_
    obtain ⟨t, rfl⟩ := Circle.exists_exp_two_pi_mul z
    rw [hF, hG1, hK1, ContinuousLinearEquiv.symm_apply_apply, planeCurve]

/-- **The framed lift of a free class is unique.**  Two immersed curves of rotation number `0` in
one free class are regularly homotopic. -/
theorem exists_regularHomotopy_of_hasRotationNumberZero
    {α β : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯} (hα : HasRotationNumberZero α)
    (hβ : HasRotationNumberZero β)
    (hc : interiorClass ⟨α, α.contMDiff.continuous⟩ =
      interiorClass ⟨β, β.contMDiff.continuous⟩) :
    ∃ F : ℝ → C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2) ∞ (fun p : ℝ × Circle => F p.1 p.2) ∧
        (∀ u z, Goldman.circleVelocity (F u) z ≠ 0) ∧ F 0 = α ∧ F 1 = β :=
  exists_regularHomotopy hα.1 hβ.1 hc (hα.2.trans hβ.2.symm)

end GoldmanTuraev
