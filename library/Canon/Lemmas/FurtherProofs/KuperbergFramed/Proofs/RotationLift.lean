/-
Maps of a cut ball to the rotations of three-space.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NormalTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PhasePath
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.SurfaceLift

/-!
# Maps of a cut ball to the rotations

A body that is cut into a ball by discs is the ball with pairs of discs identified.  Over the ball a
map to the rotations comes from unit quaternions; on two discs which are identified these agree up
to a sign.  Where the sign is wrong it is repaired by full turns about the first axis.

## Main results

* `FurtherProofs.KuperbergFramed.exists_rotor_of_isBallCut`: the turns and the unit quaternions.
-/

open Set Metric Manifold3.KKT BorderedFloer.Gluing
open scoped Quaternion Real

namespace FurtherProofs.KuperbergFramed

/-- The turns about the first axis are a group. -/
theorem axisTurn_add (a b : ℝ) : axisTurn (a + b) (EuclideanSpace.single 0 1) =
    axisTurn a (EuclideanSpace.single 0 1) * axisTurn b (EuclideanSpace.single 0 1) := by
  ext <;> simp [axisTurn, Real.cos_add, Real.sin_add]
  ring

/-- Turning back. -/
theorem axisTurn_mul_axisTurn_neg (a : ℝ) : axisTurn a (EuclideanSpace.single 0 1) *
    axisTurn (-a) (EuclideanSpace.single 0 1) = 1 := by
  rw [← axisTurn_add, add_neg_cancel]
  ext <;> simp [axisTurn]

/-- **A map of a cut ball to the rotations** is the product of turns about the first axis, by a
function that is continuous up to integers, and of a map to the unit quaternions. -/
theorem exists_rotor_of_isBallCut {X ι : Type*} [TopologicalSpace X] [T2Space X] [Finite ι]
    {U S : Set X} {c : ι → Set X} {G : EuclideanSpace ℝ (Fin 3) → X}
    {d : ι × Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (h : IsBallCut U S c G d)
    {R : X → EndThree} (hR : ContinuousOn R U)
    (hR1 : ∀ p ∈ U, ∃ q : ℍ[ℝ], Quaternion.normSq q = 1 ∧ R p = rotor q) :
    ∃ (r : X → ℝ) (q : X → ℍ[ℝ]), ContinuousOn (fun p => Circle.exp (2 * π * r p)) U ∧
      ContinuousOn q U ∧ ∀ p ∈ U, Quaternion.normSq (q p) = 1 ∧
        R p = rotor (axisTurn (π * r p) (EuclideanSpace.single 0 1) * q p) := by
  classical
  have := Fintype.ofFinite ι
  -- the lift over the ball
  obtain ⟨Q, hQ, hQ1⟩ := exists_lift_over_ball h hR hR1
  -- the signs at the discs
  have hs (i) : ∃ m : ℤ, ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (m = 1 ∨ m = -1) ∧ Q (d (i, true) z) = (m : ℝ) • Q (d (i, false) z) := by
    have hq (z) (hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
        ‖Q (d (i, false) z)‖ = 1 ∧
          (Q (d (i, true) z) = Q (d (i, false) z) ∨ Q (d (i, true) z) = -Q (d (i, false) z)) := by
      obtain ⟨h₁, e₁⟩ := hQ1 _ (h.disc_mem_closedBall (i, true) hz)
      obtain ⟨h₂, e₂⟩ := hQ1 _ (h.disc_mem_closedBall (i, false) hz)
      refine ⟨?_, eq_or_eq_neg_of_rotor_eq h₁ h₂ (by rw [← e₁, ← e₂, h.apply_disc i z hz])⟩
      rwa [Quaternion.normSq_eq_norm_mul_self, ← sq,
        pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h₂
    obtain ⟨m, hm⟩ := exists_int_of_isPreconnected
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected
      (f := fun z => inner ℝ (Q (d (i, true) z)) (Q (d (i, false) z)))
      ((hQ.comp_continuousOn (h.continuousOn_disc _)).inner
        (hQ.comp_continuousOn (h.continuousOn_disc _))) fun z hz => by
        obtain ⟨h₁, h₂ | h₂⟩ := hq z hz
        · exact ⟨1, by rw [h₂, real_inner_self_eq_norm_sq, h₁]; norm_num⟩
        · exact ⟨-1, by rw [h₂, inner_neg_left, real_inner_self_eq_norm_sq, h₁]; norm_num⟩
    refine ⟨m, fun z hz => ?_⟩
    have h₀ := hm z hz
    obtain ⟨h₁, h₂ | h₂⟩ := hq z hz
    · rw [h₂, real_inner_self_eq_norm_sq, h₁, one_pow] at h₀
      rw [h₂, ← h₀, one_smul]
      exact ⟨.inl (mod_cast h₀.symm), rfl⟩
    · rw [h₂, inner_neg_left, real_inner_self_eq_norm_sq, h₁, one_pow] at h₀
      rw [h₂, ← h₀, neg_smul, one_smul]
      exact ⟨.inr (mod_cast h₀.symm), rfl⟩
  choose m hm using hs
  -- a function with given values at the discs
  obtain ⟨T, hT⟩ : ∃ T : C(EuclideanSpace ℝ (Fin 3), ℝ), ∀ i,
      ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        T (d (i, true) z) = (1 - m i) / 2 ∧ T (d (i, false) z) = 0 := by
    have hD (p) : IsClosed (d p '' closedBall 0 1) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (h.continuousOn_disc p)).isClosed
    have hu (i) : ∃ u : C(EuclideanSpace ℝ (Fin 3), ℝ), ∀ p,
        ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          u (d p z) = if p = (i, true) then 1 else 0 := by
      obtain ⟨u, hu0, hu1, -⟩ := exists_continuous_zero_one_of_isClosed
        (isClosed_iUnion_of_finite fun p : {p : ι × Bool // p ≠ (i, true)} => hD p) (hD (i, true))
        (disjoint_left.2 fun x hx hx' => by
          obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hx
          obtain ⟨w, hw, e⟩ := hx'
          exact p.2 (h.disc_injective hz hw e.symm).1)
      refine ⟨u, fun p z hz => ?_⟩
      split_ifs with hp
      · exact hu1 ⟨z, hz, by rw [hp]⟩
      · exact hu0 (mem_iUnion.2 ⟨⟨p, hp⟩, z, hz, rfl⟩)
    choose u hu using hu
    refine ⟨∑ i, ((1 - m i) / 2 : ℝ) • u i, fun i z hz => ?_⟩
    constructor <;> simp [hu _ _ z hz]
  -- the two functions on the body
  have hA : Continuous fun a => axisTurn a (EuclideanSpace.single 0 1) :=
    (Quaternion.continuous_coe.comp Real.continuous_cos).add
      (continuous_imag.comp (Real.continuous_sin.smul continuous_const))
  set ψ : EuclideanSpace ℝ (Fin 3) → Circle × ℍ[ℝ] := fun x => (Circle.exp (2 * π * T x),
    axisTurn (-(π * T x)) (EuclideanSpace.single 0 1) * Q x)
  have hψ (i) (z) (hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
      ψ (d (i, true) z) = ψ (d (i, false) z) := by
    have h₀ : imag 0 = 0 := by ext <;> simp
    obtain ⟨h₁ | h₁, h₂⟩ := hm i z hz <;> simp [ψ, hT i z hz, h₁, h₂, axisTurn, h₀]
  obtain ⟨φ, hφ, hφ'⟩ := exists_continuousOn_of_fibres (isCompact_closedBall _ _)
    h.continuousOn_map (S := U) (ψ := ψ) (by fun_prop) h.image_eq.ge fun x hx y hy _ e => by
      obtain rfl | ⟨i, b, z, hz, rfl, rfl⟩ := h.eq_or_of_apply_eq hx hy e
      · rfl
      · cases b
        exacts [(hψ i z hz).symm, hψ i z hz]
  have hx (p) : ∃ x, p ∈ U → x ∈ closedBall 0 1 ∧ G x = p := by
    by_cases hp : p ∈ U
    · obtain ⟨x, hx, e⟩ := h.image_eq.ge hp
      exact ⟨x, fun _ => ⟨hx, e⟩⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose x hx using hx
  have hφx (p) (hp : p ∈ U) : φ p = ψ (x p) := by
    obtain ⟨h₁, h₂⟩ := hx p hp
    simpa [h₂] using hφ' (x p) h₁ (h₂.symm ▸ hp)
  refine ⟨fun p => T (x p), fun p => (φ p).2, hφ.fst.congr fun p hp => ?_, hφ.snd, fun p hp => ?_⟩
  · exact congrArg Prod.fst (hφx p hp).symm
  · obtain ⟨h₁, h₂⟩ := hx p hp
    obtain ⟨h₃, h₄⟩ := hQ1 (x p) h₁
    beta_reduce
    rw [hφx p hp, ← mul_assoc, axisTurn_mul_axisTurn_neg, one_mul, ← h₄, h₂, map_mul, h₃]
    simp [Quaternion.normSq_def', axisTurn]

end FurtherProofs.KuperbergFramed
