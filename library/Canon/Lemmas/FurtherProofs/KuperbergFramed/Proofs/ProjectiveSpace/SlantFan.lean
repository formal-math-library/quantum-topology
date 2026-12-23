/-
The fans of the slanted framings of the product of the 2-sphere and the circle.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.SlantFrame

/-!
# The fans of the slanted framings

The fans of the two solid tori of the product of the 2-sphere and the circle are fans for the
slanted framings as well: where the combing is changed, its second coordinate is negative, and that
of the lines of the fans is not.

## Main results

* `FurtherProofs.KuperbergFramed.ProjectiveSpace.isFan_direct`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Kuperberg Kuperberg.SphereCircle
open Kuperberg.IsPresentedFraming (IsFan fanVelocity planeVelocity)

noncomputable section

namespace FurtherProofs.KuperbergFramed.ProjectiveSpace

/-- Points of the boundary plane are limits of points of the open half space. -/
theorem neBot_halfSpace {σ : ℝ} (hσ : σ ≠ 0) {x : EuclideanSpace ℝ (Fin 3)} (hx : x 2 = 0) :
    (𝓝[{v | 0 < σ * v 2}] x).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have h1 : Tendsto (fun t : ℝ => x + t • EuclideanSpace.single (2 : Fin 3) σ) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous fun t : ℝ =>
        x + t • (EuclideanSpace.single 2 σ : EuclideanSpace ℝ (Fin 3)) := by fun_prop
    exact (this.tendsto' 0 x (by simp)).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h2 : 0 < σ * σ * t := mul_pos (mul_self_pos.2 hσ) ht
  simpa [hx, mul_comm, mul_assoc, mul_left_comm] using h2

/-- A vector whose first coordinate is its length is a multiple of the first basis vector. -/
theorem eq_single_of_norm_le {σ : ℝ} (hσ : σ ^ 2 = 1) {w : EuclideanSpace ℝ (Fin 3)}
    (h : ‖w‖ ≤ σ * w 0) : w = ‖w‖ • EuclideanSpace.single 0 σ := by
  have h1 := EuclideanSpace.norm_sq_eq w
  rw [Fin.sum_univ_three] at h1
  simp only [Real.norm_eq_abs, sq_abs] at h1
  have h2 : ‖w‖ ^ 2 ≤ w 0 ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg w) h 2
    rwa [mul_pow, hσ, one_mul] at this
  have h3 : w 1 = 0 := by nlinarith [sq_nonneg (w 2)]
  have h4 : w 2 = 0 := by nlinarith [sq_nonneg (w 1)]
  have h5 : ‖w‖ = σ * w 0 := by
    refine le_antisymm h ?_
    have h6 : σ * w 0 ≤ |σ * w 0| := le_abs_self _
    refine h6.trans (le_of_eq ?_)
    rw [← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, mul_pow, hσ, h1, h3, h4]
    ring
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.smul_apply, PiLp.single_apply, if_pos, smul_eq_mul, h5]
    linear_combination -(w 0) * hσ
  · simp [h3]
  · simp [h4]

variable {f : ℝ → ℝ} {σ a : ℝ}

/-- The unit vector along the line of the fan through the image of a point, in the coordinates of
punctured space. -/
def lineDir (σ a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  turn (fan σ a v) (lineUnit σ a v)

theorem lineDir_eq (v : EuclideanSpace ℝ (Fin 3)) :
    lineDir σ a v =
      (‖liftFan σ a v - centre σ‖ ^ 2)⁻¹ • fanLine (centre σ) (liftFan σ a v) := by
  rw [lineDir, lineUnit, LinearEquiv.apply_symm_apply]

theorem norm_lineDir (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8))
    (v : EuclideanSpace ℝ (Fin 3)) : ‖lineDir σ a v‖ = 1 := by
  have hd : 0 < ‖liftFan σ a v - centre σ‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (liftFan_ne_centre hσ ha v))) 2
  rw [lineDir_eq, norm_smul, norm_fanLine, norm_inv, Real.norm_eq_abs, abs_of_pos hd,
    inv_mul_cancel₀ hd.ne']

theorem lineDir_ne_zero (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8))
    (v : EuclideanSpace ℝ (Fin 3)) : lineDir σ a v ≠ 0 := by
  rw [← norm_pos_iff, norm_lineDir hσ ha]
  exact one_pos

/-- At a point of the surface the directions of the surface are orthogonal to the vertical one in
the slanted frame. -/
theorem inner_direct_symm {p : Space} (hp : height p = 0) {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w 2 = 0) : inner ℝ ((direct f p).symm (EuclideanSpace.single 2 1))
      ((direct f p).symm w) = 0 := by
  have hp' : (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 := hp
  have h1 : ∀ v, (direct f p).symm v = (turnTo (radial p) (norm_radial p) (radial_one_lt p)).symm
      (slant (-amount f p) p.1 v) := fun v => by
    rw [← slant_symm_apply]
    rfl
  have h2 : slopeForm p.1 (EuclideanSpace.single 2 1) = 0 := by
    rw [slopeForm_apply, EuclideanSpace.inner_single_right, hp']
    simp
  rw [h1, h1, inner_turnTo_symm, slant_apply, h2, zero_mul, zero_smul, add_zero,
    EuclideanSpace.inner_single_left, slant_apply]
  simp [hw, hp']

/-- The velocity of the fan in a slanted frame. -/
theorem exists_fanVelocity_direct (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8))
    {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < σ * v 2) :
    ∃ k : ℝ, 0 < k ∧ fanVelocity (I := model) (frameOf (direct f)) (fan σ a) v =
      k • (direct f (fan σ a v)).symm (lineDir σ a v) := by
  obtain ⟨k, hk, hF, -⟩ := fanVelocity_fan hσ ha hv
  refine ⟨k, hk, ?_⟩
  have h : fanVelocity (I := model) (frameOf (direct f)) (fan σ a) v =
      (direct f (fan σ a v)).symm
        (turn (fan σ a v) (fanVelocity (I := model) frame (fan σ a) v)) := rfl
  rw [h, hF, map_smul, map_smul]
  rfl

/-- Where the combing is changed the line of a fan does not have its direction. -/
theorem lt_norm_direct_symm (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8))
    {v : EuclideanSpace ℝ (Fin 3)} (h : σ * lineUnit σ a v 0 < ‖lineUnit σ a v‖) :
    σ * (direct f (fan σ a v)).symm (lineDir σ a v) 0 <
      ‖(direct f (fan σ a v)).symm (lineDir σ a v)‖ := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rcases le_total (-(19 / 20)) (((fan σ a v).1 : EuclideanSpace ℝ (Fin 3)) 1) with h1 | h1
  · rwa [direct_of_ge h1, lineDir, LinearEquiv.symm_apply_apply]
  by_contra hc
  set w := (direct f (fan σ a v)).symm (lineDir σ a v) with hw
  have h2 := congrArg (direct f (fan σ a v)) (eq_single_of_norm_le hσ2 (not_lt.1 hc))
  have h3 : (EuclideanSpace.single (0 : Fin 3) σ : EuclideanSpace ℝ (Fin 3)) =
      σ • EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp
  rw [hw, LinearEquiv.apply_symm_apply, ← hw, map_smul, h3, map_smul, direct_single_zero] at h2
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun h0 =>
    lineDir_ne_zero hσ ha v ((LinearEquiv.map_eq_zero_iff _).1 h0)
  have h4 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => σ * x 1) h2
  simp only [PiLp.smul_apply, smul_eq_mul, lineDir_eq] at h4
  obtain ⟨-, -, m3⟩ := liftFan_mem hσ ha v
  have h5 : liftFan σ a v 1 < 0 := by
    have h6 := liftFan_ne_zero hσ ha v
    have h7 : ((fan σ a v).1 : EuclideanSpace ℝ (Fin 3)) 1 =
        ‖liftFan σ a v‖⁻¹ * liftFan σ a v 1 := by
      rw [fan, proj, coe_direction h6]
      rfl
    rw [h7] at h1
    by_contra h8
    have := mul_nonneg (inv_nonneg.2 (norm_nonneg (liftFan σ a v))) (not_lt.1 h8)
    linarith
  have h6 : 0 ≤ σ * fanLine (centre σ) (liftFan σ a v) 1 := by
    have h7 : σ * fanLine (centre σ) (liftFan σ a v) 1 =
        2 * (σ * liftFan σ a v 2) * (fanH - liftFan σ a v 1) := by
      simp [fanLine, centre]
      ring
    rw [h7]
    exact mul_nonneg (by linarith) (by linarith [show 0 < fanH by norm_num [fanH]])
  have h7 := radial_one_neg h1
  have h8 : 0 ≤ σ * ((‖liftFan σ a v - centre σ‖ ^ 2)⁻¹ *
      fanLine (centre σ) (liftFan σ a v) 1) := by
    rw [mul_left_comm]
    positivity
  rw [h4] at h8
  have h9 : σ * (‖w‖ * (σ * radial (fan σ a v) 1)) = ‖w‖ * radial (fan σ a v) 1 := by
    linear_combination (‖w‖ * radial (fan σ a v) 1) * hσ2
  rw [h9] at h8
  exact absurd (mul_neg_of_pos_of_neg hw0 h7) (not_lt.2 h8)

/-- The direction of the fan in a slanted frame tends at every point of the plane to the direction
of its line. -/
theorem tendsto_fanVelocity_direct (hf : Continuous f) (hσ : σ = 1 ∨ σ = -1)
    (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8)) (x : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun v => ‖fanVelocity (I := model) (frameOf (direct f)) (fan σ a) v‖⁻¹ •
      fanVelocity (I := model) (frameOf (direct f)) (fan σ a) v) (𝓝[{v | 0 < σ * v 2}] x)
      (𝓝 (‖(direct f (fan σ a x)).symm (lineDir σ a x)‖⁻¹ •
        (direct f (fan σ a x)).symm (lineDir σ a x))) := by
  have hl : Continuous fun v => lineDir σ a v :=
    Continuous.comp (g := fun q : Space × EuclideanSpace ℝ (Fin 3) => turn q.1 q.2)
      (f := fun v => (fan σ a v, lineUnit σ a v)) continuous_turn
      ((continuous_fan hσ ha).prodMk (continuous_lineUnit hσ ha))
  have hc : Continuous fun v => (direct f (fan σ a v)).symm (lineDir σ a v) :=
    Continuous.comp (g := fun q : Space × EuclideanSpace ℝ (Fin 3) => (direct f q.1).symm q.2)
      (f := fun v => (fan σ a v, lineDir σ a v)) (continuous_direct_symm hf)
      ((continuous_fan hσ ha).prodMk hl)
  have hc0 : ∀ v, ‖(direct f (fan σ a v)).symm (lineDir σ a v)‖ ≠ 0 := fun v h0 =>
    lineDir_ne_zero hσ ha v ((LinearEquiv.map_eq_zero_iff _).1 (norm_eq_zero.1 h0))
  have hn : Continuous fun v => ‖(direct f (fan σ a v)).symm (lineDir σ a v)‖⁻¹ •
      (direct f (fan σ a v)).symm (lineDir σ a v) := (hc.norm.inv₀ hc0).smul hc
  refine ((hn.tendsto x).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  obtain ⟨k, hk, he⟩ := exists_fanVelocity_direct (f := f) hσ ha (v := v) hv
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hk, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hk.ne', mul_one]

/-- **The fans of the slanted framings.** The map `Kuperberg.SphereCircle.fan` is a fan for a
slanted framing if it is a fan for the first one. -/
theorem isFan_direct (hf : Continuous f) (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8))
    {B S : Set Space} (hBS : ∀ p ∈ B ∩ S, height p = 0) {g : ℕ} {γ : Fin g → Circle → Space}
    (hγ : ∀ j, -(19 / 20) < ((γ j 1).1 : EuclideanSpace ℝ (Fin 3)) 1)
    {e : EuclideanSpace ℝ (Fin 3) → Space} (h : IsFan (I := model) frame B S γ σ e (fan σ a)) :
    IsFan (I := model) (frameOf (direct f)) B S γ σ e (fan σ a) := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hlim := tendsto_fanVelocity_direct hf hσ ha
  refine ⟨h1, h2, h3, h4, h5, h6, fun v hv => ?_, fun x hx hxγ => ?_, fun j => ?_⟩
  · obtain ⟨k, hk, he⟩ := exists_fanVelocity_direct (f := f) hσ ha hv
    obtain ⟨k', hk', he', hn'⟩ := fanVelocity_fan hσ ha hv
    have h10 := h7 v hv
    rw [he', PiLp.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hk', smul_eq_mul,
      mul_left_comm, mul_lt_mul_iff_right₀ hk'] at h10
    rw [he, PiLp.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hk, smul_eq_mul,
      mul_left_comm, mul_lt_mul_iff_right₀ hk]
    exact lt_norm_direct_symm hσ ha h10
  · obtain ⟨ν, hν, hν0, hnormal, hdisc⟩ := h8 x hx hxγ
    have := neBot_halfSpace hσ0 hx
    obtain rfl := tendsto_nhds_unique hν (tendsto_fanVelocity hσ ha x)
    set w := (direct f (fan σ a x)).symm (lineDir σ a x) with hw
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun h0 =>
      lineDir_ne_zero hσ ha x ((LinearEquiv.map_eq_zero_iff _).1 h0)
    have hn : ‖lineUnit σ a x‖ = 1 := by
      have h10 := norm_turn_symm (fan σ a x) (lineDir σ a x)
      rwa [norm_lineDir hσ ha, lineDir, LinearEquiv.symm_apply_apply] at h10
    refine ⟨‖w‖⁻¹ • w, hlim x, ?_, fun c hc hmem hc0 => ?_, fun hS => ?_⟩
    · rw [PiLp.smul_apply, smul_eq_mul, mul_left_comm, inv_mul_lt_iff₀ hw0, mul_one]
      exact lt_norm_direct_symm hσ ha (by rwa [hn])
    · have h10 : height (fan σ a x) = 0 := hc0 ▸ hBS _ (hmem 0)
      have h11 : lineDir σ a x = EuclideanSpace.single 2 1 := by
        have h12 : liftFan σ a x 2 = 0 := by
          have h13 := liftFan_ne_zero hσ ha x
          rw [fan, height_proj h13] at h10
          exact (mul_eq_zero.1 h10).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 h13))
        have hd : ‖liftFan σ a x - centre σ‖ ^ 2 ≠ 0 :=
          pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (liftFan_ne_centre hσ ha x)))
        rw [lineDir_eq, fanLine, show (liftFan σ a x - centre σ) 2 = 0 by simp [h12, centre],
          mul_zero, zero_smul, sub_zero, smul_smul, inv_mul_cancel₀ hd, one_smul]
      have h12 := hnormal c hc hmem hc0
      rw [← inner_turn (fan σ a x)] at h12
      change inner ℝ (lineDir σ a x) _ = 0 at h12
      rw [h11, EuclideanSpace.inner_single_left, map_one, one_mul] at h12
      rw [inner_smul_left, hw, h11]
      exact mul_eq_zero_of_right _ (inner_direct_symm h10 h12)
    · obtain ⟨hC, hT⟩ := hdisc hS
      refine ⟨hC, fun z r hz => hT z (r * ‖w‖⁻¹) ?_⟩
      rw [smul_smul] at hz
      have h10 : (direct f (fan σ a x)).symm
          (turn (fan σ a x) (planeVelocity (I := model) frame (fan σ a) x z)) =
          (direct f (fan σ a x)).symm ((r * ‖w‖⁻¹) • lineDir σ a x) := by
        rw [map_smul]
        exact hz
      have h11 := (direct f (fan σ a x)).symm.injective h10
      rw [lineDir, ← map_smul] at h11
      exact (turn (fan σ a x)).injective h11
  · obtain ⟨k, hk, hk', hk'', hk3⟩ := h9 j
    refine ⟨k, hk, hk', hk'', fun x hx hxp => ?_⟩
    have h10 : ∀ᶠ v in 𝓝[{v | 0 < σ * v 2}] x,
        -(19 / 20) < ((fan σ a v).1 : EuclideanSpace ℝ (Fin 3)) 1 := by
      have h11 : Continuous fun v => ((fan σ a v).1 : EuclideanSpace ℝ (Fin 3)) 1 :=
        (EuclideanSpace.proj (1 : Fin 3)).continuous.comp
          (continuous_subtype_val.comp (continuous_fst.comp (continuous_fan hσ ha)))
      refine (h11.continuousAt.eventually (lt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
      simp only [hxp]
      exact hγ j
    filter_upwards [hk3 x hx hxp, h10] with v hv hv'
    have h11 : frameOf (direct f) (fan σ a v) = frame (fan σ a v) :=
      frameOf_eq (direct_of_ge hv'.le)
    have h12 : fanVelocity (I := model) (frameOf (direct f)) (fan σ a) v =
        fanVelocity (I := model) frame (fan σ a) v :=
      congrArg (fun A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace model (fan σ a v) =>
        A.symm (mfderiv (𝓡 3) model (fan σ a) v (EuclideanSpace.single 2 1))) h11
    have h13 : frameGradient (frameOf (direct f)) (k ^ 2) (fan σ a v) =
        frameGradient frame (k ^ 2) (fan σ a v) := funext fun i =>
      congrArg (fun A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace model (fan σ a v) =>
        mfderiv model 𝓘(ℝ, ℝ) (k ^ 2) (fan σ a v) (A (EuclideanSpace.single i 1))) h11
    rw [h12, h13]
    exact hv

end FurtherProofs.KuperbergFramed.ProjectiveSpace

end
