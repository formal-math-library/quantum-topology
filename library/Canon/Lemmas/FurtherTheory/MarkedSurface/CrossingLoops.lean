/-
Two loops of the punctured plane that cross.
-/
import Canon.Lemmas.MarkedSurface.BandGraph.EssentialLoopCurve
import Canon.Lemmas.MarkedSurface.BandGraph.PlaneCircles

/-!
# Crossing loops of the punctured plane

In the plane with the punctures `0`, `3/4` and `3/2` the unit circles around `0` and around `3/2`
have two punctures inside each and one in common. They cross, and no homeomorphism that keeps the
punctures moves them apart.

## Main results

* `FurtherTheory.CrossingLoops.inter_sphere_nonempty`: the circles cannot be moved apart.
* `FurtherTheory.CrossingLoops.exists_loops`: the two loops.
-/

open Set Metric MarkedSurface
open scoped Manifold

noncomputable section

namespace FurtherTheory.CrossingLoops

/-- Two representatives of one loop are exchanged by a homeomorphism fixing the marked points. -/
theorem exists_homeomorph {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] {M : Finset S} {ℓ : EssentialLoop I M} {L L' : Set S}
    (h : ℓ.IsRepresentative L) (h' : ℓ.IsRepresentative L') :
    ∃ φ : S ≃ₜ S, (∀ x ∈ M, φ x = x) ∧ φ '' L = L' := by
  obtain ⟨φ, -, -, hφ, hLL'⟩ := h.ambientIsotopic h'
  exact ⟨φ 1, hφ 1, hLL'⟩

/-- The punctures. -/
def marks : Finset ℂ := {0, 3 / 4, 3 / 2}

variable {φ : ℂ ≃ₜ ℂ}

/-- A connected set that does not meet the image of a circle and has a point inside it lies
inside. -/
theorem subset_image_ball {c : ℂ} {X : Set ℂ} (hX : IsPreconnected X)
    (hdisj : Disjoint X (φ '' sphere c 1)) (h : (X ∩ φ '' ball c 1).Nonempty) :
    X ⊆ φ '' ball c 1 := by
  refine IsPreconnected.subset_left_of_subset_union (v := φ '' (closedBall c 1)ᶜ)
    (φ.isOpenMap _ isOpen_ball) (φ.isOpenMap _ isClosed_closedBall.isOpen_compl) ?_ ?_ h hX
  · exact (disjoint_compl_right.mono_left ball_subset_closedBall).image φ.injective.injOn
      (subset_univ _) (subset_univ _)
  · intro x hx
    obtain ⟨y, rfl⟩ := φ.surjective x
    rcases lt_trichotomy (dist y c) 1 with hy | hy | hy
    · exact Or.inl ⟨y, hy, rfl⟩
    · exact absurd ⟨y, hy, rfl⟩ (Set.disjoint_left.1 hdisj hx)
    · exact Or.inr ⟨y, fun hc => hc.not_gt hy, rfl⟩

/-- The circle around `3/2`, moved with the punctures fixed, runs into the disc around `0`, which
holds one puncture that the circle surrounds and one that it does not. -/
theorem inter_ball_nonempty (hφ : ∀ x ∈ marks, φ x = x) :
    (φ '' sphere (3 / 2) 1 ∩ ball 0 1).Nonempty := by
  by_contra h
  have hsub := subset_image_ball (X := ball 0 1) (φ := φ) (c := 3 / 2)
    (convex_ball _ _).isPreconnected
    (Set.disjoint_left.2 fun x hx hx' => h ⟨x, hx', hx⟩)
    ⟨3 / 4, by norm_num [mem_ball_zero_iff], 3 / 4, by norm_num [mem_ball, dist_eq_norm],
      hφ _ (by simp [marks])⟩
  obtain ⟨y, hy, h0⟩ := hsub (mem_ball_self one_pos)
  obtain rfl : y = 0 := φ.injective (h0.trans (hφ 0 (by simp [marks])).symm)
  norm_num [mem_ball, dist_eq_norm] at hy

/-- The two circles cannot be moved apart. -/
theorem inter_sphere_nonempty (hφ : ∀ x ∈ marks, φ x = x) :
    (φ '' sphere (3 / 2) 1 ∩ sphere 0 1).Nonempty := by
  by_contra h
  have hK : IsPreconnected (φ '' sphere (3 / 2 : ℂ) 1) :=
    (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ _).image _
      φ.continuous.continuousOn
  have hsub : φ '' sphere (3 / 2) 1 ⊆ ball 0 1 := by
    refine hK.subset_left_of_subset_union isOpen_ball isClosed_closedBall.isOpen_compl
      (disjoint_compl_right.mono_left ball_subset_closedBall) (fun x hx => ?_)
      (inter_ball_nonempty hφ)
    rcases lt_trichotomy (dist x 0) 1 with h' | h' | h'
    · exact Or.inl h'
    · exact absurd ⟨x, hx, h'⟩ h
    · exact Or.inr fun hc => hc.not_gt h'
  -- the ray from `3/2` to the right stays off the disc, so the moved circle would surround it
  have hray := subset_image_ball (X := Complex.ofReal '' Ici (3 / 2)) (φ := φ) (c := 3 / 2)
    (isPreconnected_Ici.image _ Complex.continuous_ofReal.continuousOn) ?_
    ⟨3 / 2, ⟨3 / 2, mem_Ici.2 le_rfl, by norm_num⟩, 3 / 2, mem_ball_self one_pos,
      hφ _ (by simp [marks])⟩
  · have hb := ((isCompact_closedBall (3 / 2 : ℂ) 1).image φ.continuous).isBounded.subset
      (hray.trans (image_mono ball_subset_closedBall))
    obtain ⟨r, hr⟩ := hb.exists_norm_le
    have := hr _ ⟨max (3 / 2) (r + 1), mem_Ici.2 (le_max_left _ _), rfl⟩
    rw [Complex.norm_real] at this
    linarith [le_max_right (3 / 2) (r + 1), le_abs_self (max (3 / 2) (r + 1)),
      Real.norm_eq_abs (max (3 / 2) (r + 1))]
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ ht'
    have := mem_ball_zero_iff.1 (hsub ht')
    rw [Complex.norm_real] at this
    linarith [mem_Ici.1 ht, le_abs_self t, Real.norm_eq_abs t]

/-- **Two crossing loops**: any representatives of the loops around `0` and around `3/2` meet away
from the punctures. -/
theorem exists_loops : ∃ a b : EssentialLoop 𝓘(ℝ, ℂ) marks, a ≠ b ∧
    ∀ L L', a.IsRepresentative L → b.IsRepresentative L' → ¬ L ∩ L' ⊆ ↑marks := by
  have hess : ∀ c : ℂ, c = 0 ∨ c = 3 / 2 → IsEssentialLoopCurve 𝓘(ℝ, ℂ) marks (sphere c 1) :=
    fun c hc => by
      refine ⟨PlaneCircles.around c, PlaneCircles.around_injective c, PlaneCircles.range_around c,
        fun z => ⟨fun h => ?_, by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]⟩,
        fun g hg => PlaneCircles.not_nullhomotopic_around
          (by rcases hc with rfl | rfl <;> simp [marks]) g hg⟩
      have h1 := mem_sphere.1 (PlaneCircles.mem_sphere_around c z)
      simp only [marks, Finset.mem_insert, Finset.mem_singleton] at h
      rcases hc with rfl | rfl <;> rcases h with e | e | e <;> rw [e, dist_eq_norm] at h1 <;>
        norm_num at h1
  refine ⟨Quot.mk _ ⟨_, hess 0 (Or.inl rfl)⟩, Quot.mk _ ⟨_, hess _ (Or.inr rfl)⟩, fun e => ?_,
    fun L L' hL hL' hsub => ?_⟩
  · obtain ⟨φ, hφ, h⟩ := exists_homeomorph ⟨hess (3 / 2) (Or.inr rfl), rfl⟩ ⟨hess 0 (Or.inl rfl), e⟩
    obtain ⟨x, hx, hx'⟩ := inter_ball_nonempty hφ
    exact (mem_ball.1 hx').ne (mem_sphere.1 (h ▸ hx))
  · obtain ⟨φ, hφ, rfl⟩ := exists_homeomorph ⟨hess 0 (Or.inl rfl), rfl⟩ hL
    obtain ⟨ψ, hψ, rfl⟩ := exists_homeomorph ⟨hess (3 / 2) (Or.inr rfl), rfl⟩ hL'
    obtain ⟨x, ⟨y, hy, hyx⟩, hx⟩ := inter_sphere_nonempty (φ := ψ.trans φ.symm) fun x hx => by
      rw [Homeomorph.trans_apply, hψ x hx, Homeomorph.symm_apply_eq, hφ x hx]
    have hm := hsub ⟨⟨x, hx, rfl⟩, y, hy, (φ.symm_apply_eq.1 hyx)⟩
    obtain ⟨f, -, hf, hfM, -⟩ := hess 0 (Or.inl rfl)
    obtain ⟨z, rfl⟩ := hf ▸ hx
    exact (hfM z).1 (φ.injective (hφ _ hm) ▸ hm)

end FurtherTheory.CrossingLoops

end
