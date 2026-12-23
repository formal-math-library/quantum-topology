/-
The twist of a slab along one fibre, and the slanted framings.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.SlantFrame
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.TwistProfile

/-!
# The twist of a slab

In a slab about the torus of the product of the 2-sphere and the circle, the points near the fibre
over `(0, -1, 0)` are moved along the fibres, by a function which changes by some periods. This is a
diffeomorphism of the slab, and it carries slanted framings to slanted framings.

## Main definitions

* `FurtherProofs.KuperbergFramed.ProjectiveSpace.twist`.

## Main results

* `contMDiffAt_twist`: the twist is smooth in the slab.
* `mfderiv_twist`: it carries a slanted framing to a framing which slants more.
* `preservesAt_twist`: it preserves the orientation.
-/

open scoped Manifold ContDiff Topology
open Set Filter Kuperberg Kuperberg.SphereCircle Module

noncomputable section

namespace FurtherProofs.KuperbergFramed.ProjectiveSpace

variable {G : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin 3)} {p : Space}

/-- The map which moves the points near the fibre over `(0, -1, 0)` along the fibres. -/
def twist (G : ℝ → ℝ) (p : Space) : Space :=
  if (p.1 : EuclideanSpace ℝ (Fin 3)) 1 < 0 then
    (p.1, p.2 * Circle.exp (G ((p.1 : EuclideanSpace ℝ (Fin 3)) 0) / logRate)) else p

@[simp] theorem twist_fst (G : ℝ → ℝ) (p : Space) : (twist G p).1 = p.1 := by
  rw [twist]
  split_ifs <;> rfl

@[simp] theorem height_twist (G : ℝ → ℝ) (p : Space) : height (twist G p) = height p := by
  rw [height, height, twist_fst]

/-- The inverse of the twist. -/
theorem twist_neg_twist (G : ℝ → ℝ) (p : Space) : twist (-G) (twist G p) = p := by
  by_cases h : (p.1 : EuclideanSpace ℝ (Fin 3)) 1 < 0
  · rw [twist, if_pos (by rwa [twist_fst]), twist_fst, twist, if_pos h]
    refine Prod.ext rfl ?_
    simp only [Pi.neg_apply, neg_div, Circle.exp_neg]
    exact mul_inv_cancel_right _ _
  · rw [twist, if_neg (by rwa [twist_fst]), twist, if_neg h]

/-- Where the function is a multiple of the period the twist is the identity. -/
theorem twist_of_exp_eq_one
    (h : Circle.exp (G ((p.1 : EuclideanSpace ℝ (Fin 3)) 0) / logRate) = 1) : twist G p = p := by
  rw [twist, h, mul_one]
  split_ifs <;> rfl

/-! ### The twist in the coordinates of punctured space -/

/-- The twist in the coordinates of punctured space. -/
def stretch (G : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Real.exp (G (‖u‖⁻¹ * u 0)) • u

theorem stretch_ne_zero (hu : u ≠ 0) : stretch G u ≠ 0 := smul_ne_zero (Real.exp_pos _).ne' hu

theorem norm_stretch (u : EuclideanSpace ℝ (Fin 3)) :
    ‖stretch G u‖ = Real.exp (G (‖u‖⁻¹ * u 0)) * ‖u‖ := by
  rw [stretch, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem twist_proj (hu : u ≠ 0) (h1 : u 1 < 0) : twist G (proj u) = proj (stretch G u) := by
  have h2 : ((proj u).1 : EuclideanSpace ℝ (Fin 3)) = ‖u‖⁻¹ • u := coe_direction hu
  have h3 : 0 < ‖u‖ := norm_pos_iff.2 hu
  rw [twist, if_pos (by
    rw [h2]
    exact mul_neg_of_pos_of_neg (inv_pos.2 h3) h1)]
  refine Prod.ext (Subtype.ext ?_) ?_
  · show ((proj u).1 : EuclideanSpace ℝ (Fin 3)) = direction (stretch G u)
    rw [h2, coe_direction (stretch_ne_zero hu), norm_stretch, stretch, smul_smul, mul_inv_rev,
      mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]
  · show (proj u).2 * _ = Circle.exp (Real.log ‖stretch G u‖ / logRate)
    rw [h2, norm_stretch, Real.log_mul (Real.exp_pos _).ne' h3.ne', Real.log_exp, add_div,
      Circle.exp_add, mul_comm]
    rfl

theorem contDiffAt_stretch (hG : ContDiff ℝ ∞ G) (hu : u ≠ 0) : ContDiffAt ℝ ∞ (stretch G) u := by
  refine (Real.contDiff_exp.contDiffAt.comp u (hG.contDiffAt.comp u ?_)).smul contDiffAt_id
  exact ((contDiffAt_norm ℝ hu).inv (norm_ne_zero_iff.2 hu)).mul
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt

/-- The differential of the twist in the coordinates of punctured space is a shear. -/
theorem fderiv_stretch (hG : Differentiable ℝ G) (hu : u ≠ 0)
    {s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hs : (s : EuclideanSpace ℝ (Fin 3)) = ‖u‖⁻¹ • u) (w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (stretch G) u (‖u‖ • w) =
      ‖stretch G u‖ • slant (deriv G ((s : EuclideanSpace ℝ (Fin 3)) 0)) s w := by
  have h0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => (√(‖v‖ ^ 2))⁻¹ * v 0) _ u :=
    HasFDerivAt.fun_mul (HasDerivAt.comp_hasFDerivAt (f := fun v : EuclideanSpace ℝ (Fin 3) =>
      ‖v‖ ^ 2) u (h₂ := fun r : ℝ => (√r)⁻¹) (((hasDerivAt_id _).sqrt (pow_pos h0 2).ne').fun_inv
        (Real.sqrt_pos.2 (pow_pos h0 2)).ne') (hasStrictFDerivAt_norm_sq u).hasFDerivAt)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  simp only [Real.sqrt_sq (norm_nonneg _)] at h1
  have h2 : HasFDerivAt (stretch G) _ u :=
    (((hG _).hasDerivAt.comp_hasFDerivAt u h1).exp).fun_smul (hasFDerivAt_id u)
  have h3 : (s : EuclideanSpace ℝ (Fin 3)) 0 = ‖u‖⁻¹ * u 0 := by rw [hs]; rfl
  rw [h2.fderiv, slant_apply, norm_stretch, slopeForm_apply, h3, hs, inner_smul_left]
  simp
  match_scalars
  · ring
  · field_simp
    ring

/-! ### Smoothness -/

/-- Away from the fibre over `(0, -1, 0)` the twist is the identity in the slab. -/
theorem eventually_twist_eq (hG : ∀ t, 1 / 7 ≤ |t| → Circle.exp (G t / logRate) = 1)
    (hp : |height p| < 1 / 6) (h1 : 0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 1) :
    twist G =ᶠ[𝓝 p] id := by
  have hc : ∀ i : Fin 3, Continuous fun q : Space => (q.1 : EuclideanSpace ℝ (Fin 3)) i := fun i =>
    (EuclideanSpace.proj i).continuous.comp (continuous_subtype_val.comp continuous_fst)
  rcases h1.lt_or_eq with h2 | h2
  · filter_upwards [(hc 1).continuousAt.eventually (lt_mem_nhds h2)] with q hq
    exact if_neg hq.not_gt
  · have h3 : 1 / 7 < |(p.1 : EuclideanSpace ℝ (Fin 3)) 0| := by
      have h4 := sum_sq_of_norm (mem_sphere_zero_iff_norm.1 p.1.2)
      have h5 : ((p.1 : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 < (1 / 6) ^ 2 := sq_lt_sq' (abs_lt.1 hp).1
        (abs_lt.1 hp).2
      rw [← h2] at h4
      refine lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_
      rw [sq_abs]
      linarith
    filter_upwards [(hc 0).abs.continuousAt.eventually (lt_mem_nhds h3)] with q hq
    exact twist_of_exp_eq_one (hG _ hq.le)

/-- The twist is smooth in the slab. -/
theorem contMDiffAt_twist (hG : ContDiff ℝ ∞ G)
    (hG1 : ∀ t, 1 / 7 ≤ |t| → Circle.exp (G t / logRate) = 1) (hp : |height p| < 1 / 6) :
    ContMDiffAt model model ∞ (twist G) p := by
  rcases le_or_gt 0 ((p.1 : EuclideanSpace ℝ (Fin 3)) 1) with h | h
  · exact contMDiffAt_id.congr_of_eventuallyEq (eventually_twist_eq hG1 hp h)
  · have hu := lift_ne_zero p
    have hb : branch (lift p) p = lift p := by
      have := (eventually_branch_proj hu).self_of_nhds
      rwa [proj_lift] at this
    have hbs : ContMDiffAt model (𝓡 3) ∞ (branch (lift p)) p := by
      have := contMDiffAt_branch (u := lift p)
      rwa [proj_lift] at this
    have h1 : lift p 1 < 0 := mul_neg_of_pos_of_neg (radius_pos p) h
    have h2 : ContMDiffAt model model ∞ (fun q => proj (stretch G (branch (lift p) q))) p := by
      refine ContMDiffAt.comp (I' := 𝓡 3) (g := proj) (f := fun q => stretch G (branch (lift p) q))
        p ?_ (ContMDiffAt.comp (I' := 𝓡 3) (g := stretch G) (f := branch (lift p)) p ?_ hbs)
      · exact contMDiffAt_proj (stretch_ne_zero (by rwa [hb]))
      · exact (contDiffAt_stretch hG (by rwa [hb])).contMDiffAt
    refine h2.congr_of_eventuallyEq ?_
    have h3 : ContinuousAt (fun q => branch (lift p) q 1) p :=
      (EuclideanSpace.proj (1 : Fin 3)).continuous.continuousAt.comp hbs.continuousAt
    filter_upwards [h3.eventually
      (gt_mem_nhds (show branch (lift p) p 1 < 0 by rwa [hb]))] with q hq
    have h4 : branch (lift p) q ≠ 0 := fun h0 => by simp [h0] at hq
    rw [← twist_proj h4 hq, proj_branch hu]

/-! ### The twist and the slanted framings -/

/-- The directions of a slanted frame after the twist. -/
theorem slant_direct (h : IsTwist G) {f : ℝ → ℝ} (hp : |height p| < 1 / 6)
    (h1 : (p.1 : EuclideanSpace ℝ (Fin 3)) 1 < 0) (v : EuclideanSpace ℝ (Fin 3)) :
    slant (deriv G ((p.1 : EuclideanSpace ℝ (Fin 3)) 0)) p.1 (direct f p v) =
      direct (fun t => f t + deriv G t) (twist G p) v := by
  have e : ∀ g : ℝ → ℝ, ∀ q : Space, direct g q v = slant (amount g q) q.1
      (turnTo (radial q) (norm_radial q) (radial_one_lt q) v) := fun _ _ => rfl
  rw [e, slant_slant, e, amount, amount]
  simp only [twist_fst]
  rcases le_or_gt (1 / 6) |(p.1 : EuclideanSpace ℝ (Fin 3)) 0| with h2 | h2
  · rw [twist_of_exp_eq_one (h.exp_eq_one _ (by linarith)), h.deriv_eq_zero (by linarith), add_zero,
      zero_add]
  · have h3 : (p.1 : EuclideanSpace ℝ (Fin 3)) 1 ≤ -(97 / 100) := by
      have h4 := sum_sq_of_norm (mem_sphere_zero_iff_norm.1 p.1.2)
      have h5 : ((p.1 : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 < (1 / 6) ^ 2 :=
        sq_lt_sq' (abs_lt.1 hp).1 (abs_lt.1 hp).2
      have h6 : ((p.1 : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 < (1 / 6) ^ 2 :=
        sq_lt_sq' (abs_lt.1 h2).1 (abs_lt.1 h2).2
      nlinarith
    have h4 : radial (twist G p) = radial p := by
      rw [radial_of_le (by rw [twist_fst]; linarith), radial_of_le (by linarith), twist_fst]
    rw [cap_of_le (by norm_num) h3, one_mul, one_mul, add_comm (deriv G _)]
    congr 1
    ext i
    rw [turnTo_apply, turnTo_apply, h4]

/-- **The twist carries slanted framings to slanted framings.** -/
theorem mfderiv_twist (h : IsTwist G) {f : ℝ → ℝ} (hp : |height p| < 1 / 6)
    (v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv model model (twist G) p (frameOf (direct f) p v) =
      frameOf (direct fun t => f t + deriv G t) (twist G p) v := by
  rcases le_or_gt 0 ((p.1 : EuclideanSpace ℝ (Fin 3)) 1) with h1 | h1
  · have h2 := eventually_twist_eq h.exp_eq_one hp h1
    have h3 : ∀ q, q = p →
        (frameOf (direct fun t => f t + deriv G t) q v : EuclideanSpace ℝ (Fin 3)) =
          frameOf (direct f) p v := by
      rintro _ rfl
      rw [frameOf, frameOf, direct_of_ge (by linarith), direct_of_ge (by linarith)]
    refine Eq.trans ?_ (h3 _ h2.self_of_nhds).symm
    rw [h2.mfderiv_eq, mfderiv_id]
    rfl
  · obtain ⟨u, hu, rfl⟩ : ∃ u, u ≠ 0 ∧ proj u = p := ⟨lift p, lift_ne_zero p, proj_lift p⟩
    have hs : ((proj u).1 : EuclideanSpace ℝ (Fin 3)) = ‖u‖⁻¹ • u := coe_direction hu
    have hu1 : u 1 < 0 := by
      rw [hs] at h1
      exact neg_of_mul_neg_right h1 (inv_nonneg.2 (norm_nonneg u))
    have h2 : twist G ∘ proj =ᶠ[𝓝 u] proj ∘ stretch G := by
      have hc : Continuous fun u : EuclideanSpace ℝ (Fin 3) => u 1 :=
        (EuclideanSpace.proj (1 : Fin 3)).continuous
      filter_upwards [isOpen_compl_singleton.mem_nhds hu, hc.continuousAt.eventually
        (gt_mem_nhds hu1)] with w hw hw1 using twist_proj hw hw1
    have h3 : MDifferentiableAt model model (twist G) (proj u) :=
      (contMDiffAt_twist h.contDiff h.exp_eq_one hp).mdifferentiableAt (by simp)
    have h4 := mfderiv_comp u h3 (mdifferentiableAt_proj hu)
    have h5 := mfderiv_comp u (mdifferentiableAt_proj (stretch_ne_zero (G := G) hu))
      ((contDiffAt_stretch h.contDiff hu).contMDiffAt.mdifferentiableAt (by simp))
    rw [h2.mfderiv_eq, h5] at h4
    have h6 : ∀ q, q = proj (stretch G u) →
        (frameOf (direct fun t => f t + deriv G t) q v : EuclideanSpace ℝ (Fin 3)) =
          mfderiv (𝓡 3) model proj (stretch G u) (‖stretch G u‖ •
            direct (fun t => f t + deriv G t) q v) := by
      rintro _ rfl
      exact frameOf_proj (stretch_ne_zero hu) v
    refine Eq.trans ?_ (h6 _ (twist_proj hu hu1)).symm
    rw [frameOf_proj hu, ← slant_direct h hp h1,
      ← fderiv_stretch (h.contDiff.differentiable (by simp)) hu hs, ← mfderiv_eq_fderiv]
    exact (DFunLike.congr_fun h4 _).symm

/-- The twist preserves the orientation. -/
theorem preservesAt_twist (h : IsTwist G) (hp : |height p| < 1 / 6) :
    orientation.PreservesAt orientation (twist G) p := by
  have h1 := isFraming_direct (f := fun _ => 0) continuous_const
  have h2 := isFraming_direct (f := fun t => 0 + deriv G t)
    (continuous_const.add (h.contDiff.continuous_deriv (by simp)))
  refine ⟨(frameOf (direct fun _ => 0) p).symm.trans
    (frameOf (direct fun t => 0 + deriv G t) (twist G p)), fun v => ?_, ?_⟩
  · rw [LinearEquiv.trans_apply, ← mfderiv_twist h hp, LinearEquiv.apply_symm_apply]
  · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
    rw [← h1.2 p, ← h2.2 (twist G p)]
    refine (Manifold.Orientation.map_trans_apply _ _ _).trans (congrArg _ ?_)
    refine (Manifold.Orientation.map_trans_apply _ _ _).symm.trans ?_
    rw [LinearEquiv.self_trans_symm, _root_.Orientation.map_refl]
    rfl

end FurtherProofs.KuperbergFramed.ProjectiveSpace

end
