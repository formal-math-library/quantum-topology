/-
Maps of a body to the rotations which are one on its surface.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.CutBallAngle
import Canon.Lemmas.FurtherProofs.KuperbergFramed.RotorLift
import Canon.Lemmas.FurtherProofs.KuperbergFramed.TwistQuaternion

/-!
# Rotations of a body that are trivial on its surface

The loops on the surface of a body that is cut into a ball by discs represent all loops of the body.
So a map of the body to the rotations which is one on the surface comes from a map to the unit
quaternions which is one there, too.

## Main results

* `FurtherProofs.KuperbergFramed.exists_lift_over_ball`: the unit quaternions over the ball.
* `FurtherProofs.KuperbergFramed.exists_lift_of_isBallCut`: the unit quaternions on the body.
-/

open Set Metric Manifold3.KKT BorderedFloer.Gluing
open scoped Quaternion

namespace FurtherProofs.KuperbergFramed

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X ι : Type*} [TopologicalSpace X] [T2Space X] [Finite ι] {U S : Set X}
  {c : ι → Set X} {γ : ι → Circle → X} {G : E3 → X} {d : ι × Bool → E2 → E3} {R : X → EndThree}

omit [T2Space X] [Finite ι] in
/-- A map of a cut ball to the rotations comes over the ball from unit quaternions. -/
theorem exists_lift_over_ball (h : IsBallCut U S c G d) (hR : ContinuousOn R U)
    (hR1 : ∀ p ∈ U, ∃ q : ℍ[ℝ], Quaternion.normSq q = 1 ∧ R p = rotor q) :
    ∃ Q : E3 → ℍ[ℝ], Continuous Q ∧
      ∀ x ∈ closedBall 0 1, Quaternion.normSq (Q x) = 1 ∧ R (G x) = rotor (Q x) := by
  let ρ : E3 → E3 := fun x => (max 1 ‖x‖)⁻¹ • x
  have hpos (x : E3) : 0 < max 1 ‖x‖ := lt_max_of_lt_left one_pos
  have hρ : Continuous ρ := by fun_prop (disch := exact fun x => (hpos x).ne')
  have hρ1 (x) : ρ x ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hpos x).le,
      inv_mul_le_one₀ (hpos x)]
    exact le_max_right _ _
  have hGρ (x) : G (ρ x) ∈ U := h.image_eq ▸ mem_image_of_mem G (hρ1 x)
  obtain ⟨Q, hQ, hQ1⟩ := exists_lift_rotor (R := fun x => R (G (ρ x)))
    (hR.comp_continuous (h.continuousOn_map.comp_continuous hρ hρ1) hGρ) fun x => hR1 _ (hGρ x)
  refine ⟨Q, hQ, fun x hx => ?_⟩
  have e : ρ x = x := by simp [ρ, max_eq_left (mem_closedBall_zero_iff.1 hx)]
  simpa only [e] using hQ1 x

/-- A lift over the ball may be taken to be one over the surface, if the rotations are one there. -/
theorem exists_lift_over_surface (h : IsBallCut U S (fun i => range (γ i)) G d)
    (hR : ContinuousOn R U)
    (hR1 : ∀ p ∈ U, ∃ q : ℍ[ℝ], Quaternion.normSq q = 1 ∧ R p = rotor q)
    (hRS : ∀ p ∈ S, R p = 1) :
    ∃ Q : E3 → ℍ[ℝ], Continuous Q ∧ (∀ x ∈ closedBall 0 1, Quaternion.normSq (Q x) = 1 ∧
      R (G x) = rotor (Q x)) ∧ ∀ x ∈ closedBall 0 1, G x ∈ S → Q x = 1 := by
  obtain ⟨Q, hQ, hQ1⟩ := exists_lift_over_ball h hR hR1
  set P : Set E3 := {x ∈ closedBall (0 : E3) 1 | G x ∈ S}
  set S₀ : Set X := S \ ⋃ i, range (γ i)
  have hone {x} (hx : x ∈ P) : Q x = 1 ∨ Q x = -1 :=
    eq_one_or_of_rotor_eq_one (hQ1 x hx.1).1 ((hQ1 x hx.1).2.symm.trans (hRS _ hx.2))
  have hlift {p} (hp : p ∈ S₀) : ∃ x ∈ P, G x = p := by
    obtain ⟨x, hx, rfl⟩ := h.image_eq.ge (h.subset hp.1)
    exact ⟨x, ⟨hx, hp.1⟩, rfl⟩
  have hre : Continuous fun x => (Q x).re := Quaternion.continuous_re.comp hQ
  -- the sign is constant off the curves
  obtain ⟨θ, hθc, hθ⟩ := exists_continuousOn_of_fibres (isCompact_over_surface h)
    (h.continuousOn_map.mono fun x hx => hx.1) hre.continuousOn (S := S₀) (fun p hp => hlift hp)
    fun x hx y hy hxS e => by
      rw [(h.unique_of_notMem_curve hx.1 hy.1 hx.2 hxS.2 e.symm).1]
  have hconn := FarFloer.LensSpace.isConnected_sdiff_curves h
  obtain ⟨m, hm⟩ := exists_int_of_isPreconnected hconn.isPreconnected hθc fun p hp => by
    obtain ⟨x, hx, rfl⟩ := hlift hp
    rw [hθ x hx hp]
    rcases hone hx with h1 | h1
    exacts [⟨1, by simp [h1]⟩, ⟨-1, by simp [h1]⟩]
  -- and on the whole surface
  have hP : ∀ x ∈ P, (Q x).re = m := by
    refine EqOn.of_subset_closure (s := {x ∈ P | G x ∈ S₀}) (fun x hx => ?_)
      hre.continuousOn continuousOn_const (fun x hx => hx.1) fun x hx => ?_
    · rw [← hm _ hx.2, hθ x hx.1 hx.2]
    by_cases hx0 : G x ∈ S₀
    · exact subset_closure ⟨hx, hx0⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (not_not.1 fun h0 => hx0 ⟨hx.2, h0⟩)
      obtain ⟨b, z, hz, rfl⟩ := h.exists_eq_disc_of_mem_curve hx.1 hj
      refine closure_mono (fun y hy => ?_) (h.rim_subset_closure (j, b) ⟨z, hz, rfl⟩)
      have hy1 := sphere_subset_closedBall hy.1
      have hyF := (h.mem_iff hy1).2 ⟨hy.1, fun p hp =>
        hy.2 (mem_iUnion.2 ⟨p, image_mono ball_subset_closedBall hp⟩)⟩
      refine ⟨⟨hy1, hyF⟩, hyF, fun hyc => ?_⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 hyc
      obtain ⟨b', w, hw, rfl⟩ := h.exists_eq_disc_of_mem_curve hy1 hk
      exact hy.2 (mem_iUnion.2 ⟨_, mem_image_of_mem _ (sphere_subset_closedBall hw)⟩)
  obtain ⟨p, hp⟩ := hconn.nonempty
  obtain ⟨x₀, hx₀, -⟩ := hlift hp
  rcases hone hx₀ with h0 | h0
  · refine ⟨Q, hQ, hQ1, fun x hx hxS => (hone ⟨hx, hxS⟩).resolve_right fun h1 => ?_⟩
    have h2 := (hP x ⟨hx, hxS⟩).trans (hP x₀ hx₀).symm
    norm_num [h0, h1] at h2
  · refine ⟨fun x => -Q x, hQ.neg, fun x hx => ?_, fun x hx hxS => ?_⟩
    · exact ⟨by rw [Quaternion.normSq_neg, (hQ1 x hx).1], by rw [rotor_neg, (hQ1 x hx).2]⟩
    · have h2 := (hP x ⟨hx, hxS⟩).trans (hP x₀ hx₀).symm
      rcases hone ⟨hx, hxS⟩ with h1 | h1
      · norm_num [h0, h1] at h2
      · exact neg_eq_iff_eq_neg.2 h1

/-- **A map of a body to the rotations that is one on the surface** comes from unit quaternions that
are one on the surface. -/
theorem exists_lift_of_isBallCut (h : IsBallCut U S (fun i => range (γ i)) G d)
    (hR : ContinuousOn R U)
    (hR1 : ∀ p ∈ U, ∃ q : ℍ[ℝ], Quaternion.normSq q = 1 ∧ R p = rotor q)
    (hRS : ∀ p ∈ S, R p = 1) :
    ∃ q : X → ℍ[ℝ], ContinuousOn q U ∧
      (∀ p ∈ U, Quaternion.normSq (q p) = 1 ∧ R p = rotor (q p)) ∧ ∀ p ∈ S, q p = 1 := by
  obtain ⟨Q, hQ, hQ1, hQS⟩ := exists_lift_over_surface h hR hR1 hRS
  -- the values on two discs that are identified are the same
  have hd (i) : ∀ z ∈ closedBall (0 : E2) 1, Q (d (i, true) z) = Q (d (i, false) z) := by
    have hq (z) (hz : z ∈ closedBall (0 : E2) 1) : ‖Q (d (i, false) z)‖ = 1 ∧
        (Q (d (i, true) z) = Q (d (i, false) z) ∨ Q (d (i, true) z) = -Q (d (i, false) z)) := by
      obtain ⟨h₁, e₁⟩ := hQ1 _ (h.disc_mem_closedBall (i, true) hz)
      obtain ⟨h₂, e₂⟩ := hQ1 _ (h.disc_mem_closedBall (i, false) hz)
      refine ⟨mem_sphere_zero_iff_norm.1 (normSq_eq_one_iff.1 h₂),
        eq_or_eq_neg_of_rotor_eq h₁ h₂ (by rw [← e₁, ← e₂, h.apply_disc i z hz])⟩
    obtain ⟨m, hm⟩ := exists_int_of_isPreconnected (convex_closedBall (0 : E2) 1).isPreconnected
      (f := fun z => inner ℝ (Q (d (i, true) z)) (Q (d (i, false) z)))
      ((hQ.comp_continuousOn (h.continuousOn_disc _)).inner
        (hQ.comp_continuousOn (h.continuousOn_disc _))) fun z hz => by
        obtain ⟨h₁, h₂ | h₂⟩ := hq z hz
        · exact ⟨1, by rw [h₂, real_inner_self_eq_norm_sq, h₁]; norm_num⟩
        · exact ⟨-1, by rw [h₂, inner_neg_left, real_inner_self_eq_norm_sq, h₁]; norm_num⟩
    have hz₀ : EuclideanSpace.single 0 1 ∈ sphere (0 : E2) 1 := by simp
    have hrim (b) : Q (d (i, b) (EuclideanSpace.single 0 1)) = 1 :=
      hQS _ (h.disc_mem_closedBall _ (sphere_subset_closedBall hz₀)) (h.apply_rim_mem _ hz₀).1
    have hm1 : (1 : ℝ) = m := by
      rw [← hm _ (sphere_subset_closedBall hz₀), hrim, hrim, real_inner_self_eq_norm_sq]
      simp
    intro z hz
    obtain ⟨h₁, h₂ | h₂⟩ := hq z hz
    · exact h₂
    · have h₃ := hm z hz
      rw [h₂, inner_neg_left, real_inner_self_eq_norm_sq, h₁, ← hm1] at h₃
      norm_num at h₃
  obtain ⟨q, hq, hq'⟩ := exists_continuousOn_of_fibres (isCompact_closedBall _ _)
    h.continuousOn_map (S := U) hQ.continuousOn h.image_eq.ge fun x hx y hy _ e => by
      obtain rfl | ⟨i, b, z, hz, rfl, rfl⟩ := h.eq_or_of_apply_eq hx hy e
      · rfl
      · cases b
        exacts [(hd i z hz).symm, hd i z hz]
  refine ⟨q, hq, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := h.image_eq.ge hp
    rw [hq' x hx hp]
    exact hQ1 x hx
  · obtain ⟨x, hx, rfl⟩ := h.image_eq.ge (h.subset hp)
    rw [hq' x hx (h.subset hp)]
    exact hQS x hx hp

end FurtherProofs.KuperbergFramed
