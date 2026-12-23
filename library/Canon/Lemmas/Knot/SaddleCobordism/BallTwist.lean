/-
A diffeomorphism of Euclidean 3-space that turns the spheres inside the unit ball.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Model

/-!
# A twist of the unit ball

The diffeomorphism `Knot.ballTwist` of `ℝ³` fixes every point of norm at least `1` and turns the
spheres of smaller radius about the second axis, each of them by a positive angle.  It carries the
model link `Knot.tetraLinkTwo` to another link, which is the same outside the unit ball.

## Main definitions and results

* `Knot.ballTwist`: the diffeomorphism.
* `Knot.carrier_mapDiffeo_ballTwist_inter`, `Knot.carrier_mapDiffeo_ballTwist_diff`: the moved link
  inside and outside the closed unit ball.
* `Knot.carrier_mapDiffeo_ballTwist_ne`: it is not the model link.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The angle by which `Knot.ballTwist` turns the sphere through the point `p`: it is positive
inside the open unit ball and `0` outside. -/
def twistAngle (p : EuclideanSpace ℝ (Fin 3)) : ℝ := Real.smoothTransition (1 - ‖p‖ ^ 2)

/-- The map of `ℝ³` that turns the point `p` about the second axis by `c` times the angle
`Knot.twistAngle p`. -/
def ballTurn (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (c * twistAngle p) * p 0 + Real.sin (c * twistAngle p) * p 2, p 1,
    Real.cos (c * twistAngle p) * p 2 - Real.sin (c * twistAngle p) * p 0]

/-- The map `Knot.ballTurn c` keeps the distance from the origin. -/
theorem norm_ballTurn (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ‖ballTurn c p‖ = ‖p‖ := by
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, ballTurn]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (p 0 ^ 2 + p 2 ^ 2) * Real.cos_sq_add_sin_sq (c * twistAngle p)

/-- Turning back. -/
theorem ballTurn_neg_ballTurn (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    ballTurn (-c) (ballTurn c p) = p := by
  have ha : twistAngle (ballTurn c p) = twistAngle p := by
    rw [twistAngle, norm_ballTurn, twistAngle]
  have h1 := Real.cos_sq_add_sin_sq (c * twistAngle p)
  rw [ballTurn, ha, neg_mul, Real.cos_neg, Real.sin_neg]
  ext k
  fin_cases k
  · show Real.cos (c * twistAngle p) * (Real.cos (c * twistAngle p) * p 0 +
        Real.sin (c * twistAngle p) * p 2) + -Real.sin (c * twistAngle p) *
        (Real.cos (c * twistAngle p) * p 2 - Real.sin (c * twistAngle p) * p 0) = p 0
    linear_combination p 0 * h1
  · rfl
  · show Real.cos (c * twistAngle p) * (Real.cos (c * twistAngle p) * p 2 -
        Real.sin (c * twistAngle p) * p 0) - -Real.sin (c * twistAngle p) *
        (Real.cos (c * twistAngle p) * p 0 + Real.sin (c * twistAngle p) * p 2) = p 2
    linear_combination p 2 * h1

/-- The map `Knot.ballTurn c` is smooth. -/
theorem contDiff_ballTurn (c : ℝ) : ContDiff ℝ ∞ (ballTurn c) := by
  have ha : ContDiff ℝ ∞ twistAngle :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hc : ContDiff ℝ ∞ fun p => Real.cos (c * twistAngle p) :=
    Real.contDiff_cos.comp (contDiff_const.mul ha)
  have hs : ContDiff ℝ ∞ fun p => Real.sin (c * twistAngle p) :=
    Real.contDiff_sin.comp (contDiff_const.mul ha)
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact (hc.mul (hp 0)).add (hs.mul (hp 2))
  · exact hp 1
  · exact (hc.mul (hp 2)).sub (hs.mul (hp 0))

/-- The diffeomorphism of `ℝ³` that turns every sphere of radius less than `1` about the second
axis by a positive angle. -/
def ballTwist : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toFun := ballTurn 1
  invFun := ballTurn (-1)
  left_inv := ballTurn_neg_ballTurn 1
  right_inv := fun p => by
    have h := ballTurn_neg_ballTurn (-1) p
    rwa [neg_neg] at h
  contMDiff_toFun := (contDiff_ballTurn 1).contMDiff
  contMDiff_invFun := (contDiff_ballTurn (-1)).contMDiff

/-- The twist keeps the distance from the origin. -/
theorem norm_ballTwist (p : EuclideanSpace ℝ (Fin 3)) : ‖ballTwist p‖ = ‖p‖ := norm_ballTurn 1 p

/-- The twist fixes the points of norm at least `1`. -/
theorem ballTwist_of_one_le_norm {p : EuclideanSpace ℝ (Fin 3)} (hp : 1 ≤ ‖p‖) :
    ballTwist p = p := by
  have h0 : twistAngle p = 0 :=
    Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg p])
  show ballTurn 1 p = p
  rw [ballTurn, h0]
  ext k
  fin_cases k <;> simp

/-- The twist carries the closed unit ball to itself. -/
theorem image_ballTwist_closedBall :
    ballTwist '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 = closedBall 0 1 := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_closedBall_zero_iff] at hp ⊢
    rwa [norm_ballTwist]
  · intro hq
    refine ⟨ballTwist.symm q, ?_, ballTwist.apply_symm_apply q⟩
    rw [mem_closedBall_zero_iff] at hq ⊢
    rwa [← norm_ballTwist, ballTwist.apply_symm_apply]

/-- Inside the closed unit ball the moved link is the image of the model link there. -/
theorem carrier_mapDiffeo_ballTwist_inter {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    (L.mapDiffeo ballTwist).carrier ∩ closedBall 0 1 =
      ballTwist '' (L.carrier ∩ closedBall 0 1) := by
  conv_lhs => rw [← image_ballTwist_closedBall]
  rw [Link.carrier_mapDiffeo]
  exact (image_inter ballTwist.injective).symm

/-- Outside the closed unit ball the twist does not move a link. -/
theorem carrier_mapDiffeo_ballTwist_diff {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    (L.mapDiffeo ballTwist).carrier \ closedBall 0 1 = L.carrier \ closedBall 0 1 := by
  have h : ballTwist '' (L.carrier \ closedBall 0 1) = L.carrier \ closedBall 0 1 := by
    refine (image_congr fun p hp => ballTwist_of_one_le_norm ?_).trans (image_id' _)
    have := hp.2
    rw [mem_closedBall_zero_iff, not_le] at this
    exact this.le
  conv_lhs => rw [← image_ballTwist_closedBall]
  rw [Link.carrier_mapDiffeo]
  exact (image_sdiff ballTwist.injective _ _).symm.trans h

/-- The moved link is isotopic to the model link inside the ball. -/
theorem isBallIsotopic_image_ballTwist (S : Set (EuclideanSpace ℝ (Fin 3))) :
    IsBallIsotopic S (ballTwist '' (ballSqueeze '' S)) :=
  ⟨ballSqueeze.trans ballTwist.toHomeomorph, fun p hp => by
    show ballTwist (ballSqueeze p) = p
    rw [ballSqueeze_of_one_le_norm hp, ballTwist_of_one_le_norm hp],
    (image_comp ballTwist ballSqueeze S)⟩

/-- A multiple of a point of the edges `v₀v₁`, `v₂v₃` whose second coordinate is `0` has the third
coordinate `0`. -/
theorem coord_two_eq_zero_of_mem_tetraEdgePair {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ tetraEdgePair) {c : ℝ} (h : c * y 1 = 0) : c * y 2 = 0 := by
  have h2 : y 2 = y 1 ∨ y 2 = -y 1 := by
    rw [tetraEdgePair, segment_eq_image, segment_eq_image] at hy
    rcases hy with ⟨θ, -, rfl⟩ | ⟨θ, -, rfl⟩
    · left
      simp [tetraVertex]
    · right
      simp [tetraVertex]
      ring
  rcases h2 with e | e <;> rw [e]
  · exact h
  · rw [mul_neg, h, neg_zero]

/-- **The twist moves the model link.** -/
theorem carrier_mapDiffeo_ballTwist_ne :
    (tetraLinkTwo.mapDiffeo ballTwist).carrier ≠ tetraLinkTwo.carrier := by
  intro hK
  set m : EuclideanSpace ℝ (Fin 3) := (2 : ℝ)⁻¹ • (tetraVertex 0 + tetraVertex 1) with hm
  have hmE : m ∈ tetraEdgePair := by
    refine Or.inl ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [hm, smul_add]
  have h3 : (0 : ℝ) < (√3)⁻¹ := by positivity
  have m0 : m 0 = (√3)⁻¹ := by
    simp [hm, tetraVertex]
    ring
  have m1 : m 1 = 0 := by simp [hm, tetraVertex]
  have m2 : m 2 = 0 := by simp [hm, tetraVertex]
  have hq : ballTwist (ballSqueeze m) ∈ ballSqueeze '' tetraEdgePair := by
    rw [← carrier_tetraLinkTwo_inter, ← hK, carrier_mapDiffeo_ballTwist_inter,
      carrier_tetraLinkTwo_inter]
    exact mem_image_of_mem _ (mem_image_of_mem _ hmE)
  have hn : ‖m‖ ^ 2 = (√3)⁻¹ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, m0, m1, m2]
    simp
  have hn' : ‖m‖ = (√3)⁻¹ := (pow_left_inj₀ (norm_nonneg _) h3.le two_ne_zero).1 hn
  have hn1 : ‖m‖ < 1 := by
    rw [hn', inv_lt_one₀ (by positivity), Real.lt_sqrt (by norm_num)]
    norm_num
  have hc : 0 < ballProfile ‖m‖ * ‖m‖⁻¹ := by
    rw [hn'] at hn1 ⊢
    exact mul_pos (ballProfile_pos h3) (inv_pos.2 h3)
  have hθ : 0 < twistAngle (ballSqueeze m) := by
    have h1 := (ballProfile_mem_Ico (norm_nonneg m) hn1)
    refine Real.smoothTransition.pos_of_pos ?_
    rw [norm_ballSqueeze]
    nlinarith [h1.1, h1.2]
  have hθ1 : twistAngle (ballSqueeze m) ≤ 1 := Real.smoothTransition.le_one _
  have hs : 0 < Real.sin (1 * twistAngle (ballSqueeze m)) := by
    rw [one_mul]
    exact Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.two_le_pi])
  obtain ⟨y, hy, e⟩ := hq
  have e1 : (ballProfile ‖y‖ * ‖y‖⁻¹) * y 1 = (ballProfile ‖m‖ * ‖m‖⁻¹) * m 1 :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) e
  have e2 : (ballProfile ‖y‖ * ‖y‖⁻¹) * y 2 =
      Real.cos (1 * twistAngle (ballSqueeze m)) * ((ballProfile ‖m‖ * ‖m‖⁻¹) * m 2) -
        Real.sin (1 * twistAngle (ballSqueeze m)) * ((ballProfile ‖m‖ * ‖m‖⁻¹) * m 0) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) e
  rw [m1, mul_zero] at e1
  rw [coord_two_eq_zero_of_mem_tetraEdgePair hy e1, m2, m0, mul_zero, mul_zero, zero_sub] at e2
  linarith [mul_pos hs (mul_pos hc h3)]

end Knot
