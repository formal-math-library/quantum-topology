/-
Homeomorphisms of the plumbing model as isotopies of the ball.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FloerApplications.HaydenSundberg.TopologicalIsotopy
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.Place
import Canon.Lemmas.Topology.ProductEnd

/-!
# From the plumbing model to the ball

A homeomorphism of the plumbing model with compact support at positive times becomes one of the ball
that is the identity on the sphere, so it moves the subsets of the ball by an isotopy.

## Main results

* `topologicallyIsotopicRelBoundary_ballPoint`: the isotopy.
-/

open Set Function Topology Metric Module

noncomputable section

namespace FurtherProofs.HaydenSundberg.Plumbing

/-- The norm of a point of the ball is given by its time. -/
theorem norm_ballPoint {p : ℂ × ℝ × ℝ} (hp : 0 ≤ p.2.2) : ‖ballPoint p‖ = (1 + p.2.2)⁻¹ := by
  rw [ballPoint, norm_smul, norm_inv, Real.norm_of_nonneg (by linarith),
    mem_sphere_zero_iff_norm.1 (Knot.stereoInv _).2, mul_one]

/-- Different points of the model at times from `0` on are different points of the ball. -/
theorem injOn_ballPoint : InjOn ballPoint {p | 0 ≤ p.2.2} := fun p hp q hq h => by
  have hp' : (0 : ℝ) ≤ p.2.2 := hp
  have ht : p.2.2 = q.2.2 := by
    have := congrArg norm h
    rw [norm_ballPoint hp, norm_ballPoint hq, inv_inj] at this
    linarith
  rw [ballPoint, ballPoint, ← ht] at h
  have h' := place.symm.injective (Knot.stereoInv_injective (Subtype.ext
    (smul_right_injective _ (inv_ne_zero (by linarith : (1 + p.2.2) ≠ 0)) h)))
  exact Prod.ext (Prod.ext_iff.1 h').1 (Prod.ext (Prod.ext_iff.1 h').2 ht)

/-- The point of the ball depends continuously on the point of the model. -/
theorem continuousOn_ballPoint : ContinuousOn ballPoint {p | 0 ≤ p.2.2} := by
  have h1 : ContinuousOn (fun p : ℂ × ℝ × ℝ => (1 + p.2.2)⁻¹) {p | 0 ≤ p.2.2} :=
    ContinuousOn.inv₀ (by fun_prop) fun p (hp : 0 ≤ p.2.2) => by linarith
  have h2 : Continuous fun p : ℂ × ℝ × ℝ => place.symm (p.1, p.2.1) :=
    place.symm.continuous.comp (by fun_prop)
  exact h1.smul (continuous_subtype_val.comp
    (Knot.isOpenEmbedding_stereoInv.continuous.comp h2)).continuousOn

/-- **The isotopy of the ball.**  A homeomorphism with compact support at positive times moves
subsets of the ball by an isotopy that fixes the sphere. -/
theorem topologicallyIsotopicRelBoundary_ballPoint {H : ℂ × ℝ × ℝ ≃ₜ ℂ × ℝ × ℝ}
    {K : Set (ℂ × ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ p ∈ K, 0 < p.2.2) (hH : ∀ p ∉ K, H p = p)
    {A : Set (ℂ × ℝ × ℝ)} (hA : ∀ p ∈ A, 0 ≤ p.2.2) :
    Knot.TopologicallyIsotopicRelBoundary (ballPoint '' A) (ballPoint '' (H '' A)) := by
  -- the positive times as an open set of the ball
  let W : Set (ℂ × ℝ × ℝ) := {p | 0 < p.2.2}
  have hW : IsOpen W := isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  have hsub : W ⊆ {p | 0 ≤ p.2.2} := fun p (hp : 0 < p.2.2) => hp.le
  have hball : ∀ p : ℂ × ℝ × ℝ, 0 ≤ p.2.2 →
      ballPoint p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun p hp => by
    rw [mem_closedBall_zero_iff, norm_ballPoint hp]
    exact inv_le_one_of_one_le₀ (by linarith)
  let g : ↥W → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun p => ⟨ballPoint p, hball p (hsub p.2)⟩
  have hg : IsOpenEmbedding g := by
    refine .of_continuous_injective_isOpenMap
      ((continuousOn_ballPoint.mono hsub).domRestrict.subtype_mk _)
      (fun p q h => Subtype.ext (injOn_ballPoint (hsub p.2) (hsub q.2) (congrArg Subtype.val h)))
      fun U hU => ?_
    have hU' : Subtype.val '' U ⊆ {p : ℂ × ℝ × ℝ | 0 ≤ p.2.2} :=
      (Subtype.coe_image_subset W U).trans hsub
    have h := Brouwer.isOpen_image_of_injOn_of_finrank_eq (F := EuclideanSpace ℝ (Fin 4))
      (by simp [Complex.finrank_real_complex]) (hW.isOpenMap_subtype_val U hU)
      (continuousOn_ballPoint.mono hU') (injOn_ballPoint.mono hU')
    convert h.preimage continuous_subtype_val
    ext x
    simp [g, Subtype.ext_iff]
  -- the homeomorphism there
  have hHK : ∀ p, p ∉ W → H p = p := fun p hp => hH p fun h => hp (hpos p h)
  have hHW : ∀ p, p ∈ W ↔ H p ∈ W := fun p => by
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · by_contra h
      exact h ((H.injective (hHK _ h)).symm ▸ hp)
    · by_contra h
      exact h (hHK p h ▸ hp)
  obtain ⟨φ, hφ, hfix⟩ := ProductEnd.exists_conjugate hg (H.subtype hHW)
    (S := Subtype.val ⁻¹' K) (IsInducing.subtypeVal.isCompact_preimage' hK fun p hp =>
      ⟨⟨p, hpos p hp⟩, rfl⟩) fun p hp => Subtype.ext (hH p hp)
  have hHA : ∀ p ∈ A, 0 ≤ (H p).2.2 := fun p hp => by
    by_cases hpW : p ∈ W
    · exact hsub ((hHW p).1 hpW)
    · exact (hHK p hpW).symm ▸ hA p hp
  have hsphere : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 → φ x = x := fun x hx => hfix x (by
    rintro ⟨p, rfl⟩
    have h := (norm_ballPoint (hsub p.2)).symm.trans hx
    have hp : (0 : ℝ) < (p : ℂ × ℝ × ℝ).2.2 := p.2
    rw [inv_eq_one] at h
    linarith)
  have hφA : ∀ (p : ℂ × ℝ × ℝ) (hp : p ∈ A),
      (φ ⟨ballPoint p, hball p (hA p hp)⟩ : EuclideanSpace ℝ (Fin 4)) = ballPoint (H p) :=
    fun p hp => by
      by_cases hpW : p ∈ W
      · exact congrArg Subtype.val (hφ ⟨p, hpW⟩)
      · have h0 : p.2.2 = 0 := le_antisymm (not_lt.1 hpW) (hA p hp)
        rw [hHK p hpW, hsphere _ (by rw [norm_ballPoint (hA p hp), h0, add_zero, inv_one])]
  refine FarFloer.HaydenSundberg.topologicallyIsotopicRelBoundary_iff_exists_homeomorph.2
    ⟨image_subset_iff.2 fun p hp => hball p (hA p hp), ?_, φ, hsphere, ?_⟩
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact hball _ (hHA p hp)
  · ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨x, ⟨p, hp, hpx⟩, rfl⟩
      obtain rfl : ⟨ballPoint p, hball p (hA p hp)⟩ = x := Subtype.ext hpx
      exact ⟨H p, ⟨p, hp, rfl⟩, (hφA p hp).symm⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨⟨ballPoint p, hball p (hA p hp)⟩, ⟨p, hp, rfl⟩, hφA p hp⟩

end FurtherProofs.HaydenSundberg.Plumbing
