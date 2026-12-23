/-
Marked points for the regions of a connected sum with a torus.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.ModelSum
import Canon.Lemmas.FloerAnalysis.Stab.ModelMarked
import Canon.Lemmas.FloerAnalysis.Stab.ModelPieces

/-!
# The regions of a connected sum

Points of a surface that meet every region of a closed set off a disc give, off that disc and with
one point of the neck, points that meet every region on the connected sum with a torus, formed in
the disc, where the two circles of the torus are added to the closed set.

## Main results

* `FurtherTheory.FloerNaturality.Placement.exists_marked_sum`: the points.
-/

open Set Topology Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.StabilisationExample
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {z : OpenPartialHomeomorph S ℂ}
  {ε : ℝ} {e₁ : OpenPartialHomeomorph S S'} {e₂ : OpenPartialHomeomorph AngleTorus S'}

/-- **Marked points on a connected sum.** -/
theorem exists_marked_sum (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hz : closedBall (0 : ℂ) 1 ⊆ z.target) (hε : ε ∈ Ioc (0 : ℝ) (1 / 16))
    (h : IsPlumbing z torusCoordinate ε e₁ e₂) {A B : Set S} (hA : IsClosed A)
    (hAz : Disjoint (z.symm '' closedBall 0 1) A) (hBf : B.Finite) (hBA : Disjoint B A)
    (hB : ∀ x ∉ A, ∃ b ∈ B, b ∈ connectedComponentIn Aᶜ x) :
    ∃ B' : Set S', B'.Finite ∧ Disjoint B' (e₁ '' A ∪ e₂ '' (range newLower ∪ range newUpper)) ∧
      Disjoint B' (e₂ '' (torusCoordinate.symm '' ball 0 (1 / 2))ᶜ) ∧
      (∀ x ∉ z.symm '' ball 0 1, e₁ x ∈ B' ↔ x ∈ B) ∧
      ∀ p ∉ e₁ '' A ∪ e₂ '' (range newLower ∪ range newUpper), ∃ q ∈ B',
        q ∈ connectedComponentIn (e₁ '' A ∪ e₂ '' (range newLower ∪ range newUpper))ᶜ p := by
  set c := neckCoordinates hzm hz hε
  have hc : (c.coord 0).target = ball 0 4 := neckCoordinates_target hzm hz hε
  have hε0 := hε.1
  have hε16 := hε.2
  obtain ⟨F, -, -, hF₁, hF₂⟩ := exists_modelSum hzm hz hε h
  set N := range newLower ∪ range newUpper with hN
  set T := range Stab.torusLower ∪ range Stab.torusUpper
  have hNT : torusShift '' N = T := by
    rw [hN, image_union, image_torusShift_newLower, image_torusShift_newUpper]
  have hTs : T ⊆ (Stab.newMap c).source := Stab.torusCircles_subset_source c hc
  have hsrc : ∀ x ∉ z.symm '' ball 0 1, x ∈ e₁.source := fun x hx => h.1 ▸ fun hm =>
    hx (image_mono (closedBall_subset_ball (by linarith)) hm)
  have hAs : Disjoint (c.coord 0).source A := disjoint_left.2 fun x hx hxA => by
    obtain ⟨hxs, hxn⟩ := (mem_neckCoordinates_source hzm hz hε x).1 hx
    exact disjoint_left.1 hAz ⟨z x, mem_closedBall_zero_iff.2 (by linarith), z.left_inv hxs⟩ hxA
  have hdisT : Disjoint (Stab.torusCoordinates.coord 0).source T :=
    disjoint_union_right.2 Stab.disjoint_torusCoord_source
  have hFA : F '' (Stab.oldMap c '' A ∪ Stab.newMap c '' T) = e₁ '' A ∪ e₂ '' N := by
    rw [image_union, ← hNT, image_image, image_image, image_image]
    refine congrArg₂ _ (image_congr fun x hx => hF₁ x (hsrc x fun hm =>
      disjoint_left.1 hAz (image_mono ball_subset_closedBall hm) hx)) (image_congr fun y hy =>
        hF₂ y (hTs (hNT ▸ mem_image_of_mem _ hy)))
  -- the point of the neck
  obtain ⟨⟨hos, hcs⟩, hval⟩ := Stab.neck_coord c hc
  set x₀ := (c.coord 0).symm (3 / 4)
  obtain ⟨hx₀s, -⟩ := (mem_neckCoordinates_source hzm hz hε x₀).1 hcs
  have hzx₀ : z x₀ = 3 * ε := by
    have h1 := (neckCoordinates_apply hzm hz hε x₀).symm.trans hval
    rw [div_eq_iff (Complex.ofReal_ne_zero.2 (by linarith))] at h1
    rw [h1]
    push_cast
    ring
  have hnx₀ : ‖z x₀‖ = 3 * ε := by
    rw [hzx₀, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    norm_num
  have hold : (Stab.oldMap c).source = e₁.source := (oldMap_neck_source hzm hz hε).trans h.1.symm
  have hneck : F (Stab.neckPoint c) = e₁ x₀ := hF₁ x₀ (hold ▸ hos)
  have hbs : ∀ b ∉ (c.coord 0).source, b ∈ e₁.source := fun b hb => by
    rw [← hold, Stab.oldMap_source]
    exact Stab.notMem_small_disc c hb
  refine ⟨F '' Stab.modelMarked c B, (((hBf.sdiff).image _).insert _).image _, ?_, ?_,
    fun x hx => ⟨?_, fun hxB => ?_⟩, fun p hp => ?_⟩
  · rw [← hFA]
    exact disjoint_image_of_injective F.injective (Stab.disjoint_modelMarked c hc hAs hBA hdisT)
  · refine disjoint_left.2 ?_
    have key : ∀ x ∈ e₁.source, (x ∈ z.source → 2 * ε < ‖z x‖) →
        e₁ x ∉ e₂ '' (torusCoordinate.symm '' ball 0 (1 / 2))ᶜ := by
      rintro x hx hx2 ⟨y, hy, hye⟩
      have hys : y ∈ e₂.source := h.2.1 ▸ fun hm =>
        hy (image_mono (closedBall_subset_ball (by linarith)) hm)
      obtain ⟨hxs, hyw, -, hxy⟩ := (h.2.2.2.2.2 x hx y hys).1 hye.symm
      refine hy ⟨torusCoordinate y, mem_ball_zero_iff.2 ?_, torusCoordinate.left_inv hyw⟩
      have h1 := congrArg norm hxy
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le] at h1
      by_contra hn
      rw [not_lt] at hn
      nlinarith [hx2 hxs, norm_nonneg (z x)]
    rintro _ ⟨q, rfl | ⟨b, hb, rfl⟩, rfl⟩
    · rw [hneck]
      exact key x₀ (hold ▸ hos) fun _ => by linarith
    · rw [hF₁ b (hbs b hb.2)]
      refine key b (hbs b hb.2) fun hbz => ?_
      by_contra hn
      exact hb.2 ((mem_neckCoordinates_source hzm hz hε b).2 ⟨hbz, by linarith⟩)
  · rintro ⟨q, rfl | ⟨b, hb, rfl⟩, hq⟩
    · rw [hneck] at hq
      refine absurd ⟨z x₀, mem_ball_zero_iff.2 (by linarith), z.left_inv hx₀s⟩
        (e₁.injOn (hold ▸ hos) (hsrc x hx) hq ▸ hx)
    · rw [hF₁ b (hbs b hb.2)] at hq
      exact e₁.injOn (hbs b hb.2) (hsrc x hx) hq ▸ hb.1
  · refine ⟨_, mem_insert_of_mem _ (mem_image_of_mem _ ⟨hxB, fun hm => hx ?_⟩), hF₁ x (hsrc x hx)⟩
    obtain ⟨hxs, hxn⟩ := (mem_neckCoordinates_source hzm hz hε x).1 hm
    exact ⟨z x, mem_ball_zero_iff.2 (by linarith), z.left_inv hxs⟩
  · obtain ⟨p, rfl⟩ := F.surjective p
    rw [← hFA, F.injective.mem_set_image] at hp
    obtain ⟨q, hq, hqp⟩ := Stab.exists_modelMarked_mem_component c hc hA hAs
      (Stab.isClosed_torusCircles.1.union Stab.isClosed_torusCircles.2) hdisT
      Stab.isPreconnected_compl_torusCircles hB hp
    refine ⟨F q, mem_image_of_mem F hq, ?_⟩
    rw [← hFA, ← image_compl_eq F.bijective, ← F.image_connectedComponentIn hp]
    exact mem_image_of_mem F hqp

end FurtherTheory.FloerNaturality.Placement

end
