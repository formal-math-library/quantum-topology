import Canon.Lemmas.FurtherProofs.TightWeb.Complement
import Canon.Lemmas.FurtherProofs.TightWeb.Transport

/-!
# Spheres off the glued sphere

The complement of the glued sphere is the complement of two balls round vertices of the old web.  A
ball off the old web whose boundary misses these two balls misses them altogether.

## Main results

* `FurtherProofs.TightWeb.IsGluing.boundsSmoothBallIn_of_disjoint`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

variable {N N' : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace Space N]
  [TopologicalSpace N'] [ChartedSpace Space N'] {K V : Set N} {K' V' : Set N'}
  {b : Bool → Space → N} {A : Space ≃ₗᵢ[ℝ] Space} {q : N → N'}

theorem zero_mem_tripod : (0 : Space) ∈ tripod := ⟨rfl, 0, 0, le_rfl, by simp, by simp⟩

/-- A sphere off a glued sphere that meets the new web at most once misses it and bounds a ball off
it, when the old web is tight. -/
theorem IsGluing.boundsSmoothBallIn_of_disjoint (h : IsGluing K V K' V' b A q) (ht : IsTight K V)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 2) {Z : Set N'} (hZ : Port.IsLevelSphere Z)
    (hZK : MeetsOnce K' V' Z) (hd : Disjoint Z (q '' (b false '' sphere 0 ρ))) :
    Disjoint Z K' ∧ Port.BoundsSmoothBallIn K'ᶜ Z := by
  obtain ⟨Q, hQ, hQ', hQs, hQt, hQo, hQq⟩ := h.exists_complementMap hρ
  have hZt : Z ⊆ Q.target := hQt ▸ subset_compl_iff_disjoint_right.2 hd
  have hK : ∀ y ∈ Q.target, Q.symm y ∈ K ↔ y ∈ K' := fun y hy => by
    rw [← h.mem_web _ (hQo (Q.map_target hy)), ← hQq, Q.right_inv hy]
  have hmem : ∀ y ∈ Q.target, Q.symm y ∈ Q.symm '' Z ↔ y ∈ Z := fun y hy =>
    ⟨fun ⟨z, hz, e⟩ => Q.symm.injOn (hZt hz) hy e ▸ hz, mem_image_of_mem _⟩
  have hS : Port.IsLevelSphere (Q.symm '' Z) := isLevelSphere_image hQ' hQ hZ hZt
  rcases hZK with hZK | ⟨x, hxV, hxK, hx⟩
  swap
  · have hxZ := (hxK.superset rfl).1
    refine absurd (hx.image hQ' hQ (hZt hxZ) hK hmem) (ht.not_crossesAt _ hS _ ?_ ?_)
    · rwa [← h.mem_vertices _ (hQo (Q.map_target (hZt hxZ))), ← hQq, Q.right_inv (hZt hxZ)]
    · refine (subset_singleton_iff.2 ?_).antisymm (singleton_subset_iff.2
        ⟨mem_image_of_mem _ hxZ, (hK _ (hZt hxZ)).2 (hxK.superset rfl).2⟩)
      rintro _ ⟨⟨y, hy, rfl⟩, hyK⟩
      rw [hxK.subset ⟨hy, (hK y (hZt hy)).1 hyK⟩]
  have hd' : Disjoint (Q.symm '' Z) K := disjoint_left.2 fun _ ⟨y, hy, e⟩ hyK =>
    disjoint_left.1 hZK hy ((hK y (hZt hy)).1 (e ▸ hyK))
  obtain ⟨Φ, h₁, h₂, h₃, h₄, h₅⟩ := ht.boundsSmoothBallIn _ hS hd'
  -- the two balls round the vertices are off the ball
  have hoff : ∀ s r, 0 ≤ r → b s '' closedBall 0 r ⊆ Q.sourceᶜ →
      Disjoint (Φ.symm '' closedBall 0 1) (b s '' closedBall 0 r) := fun s r hr hB => by
    have hY : Disjoint (b s '' closedBall 0 r) (Φ.symm '' sphere 0 1) := by
      rw [← h₄]
      refine disjoint_left.2 fun y hy hy' => hB hy ?_
      obtain ⟨z, hz, rfl⟩ := hy'
      exact Q.map_target (hZt hz)
    obtain hY | hY := Port.subset_ball_or_compl_closedBall h₃
      ((convex_closedBall (0 : Space) r).isPreconnected.image _
        (h.isConeChart s).isOpenEmbedding.continuous.continuousOn) hY
    · refine absurd ?_ (h₅ (image_mono ball_subset_closedBall
        (hY (mem_image_of_mem _ (mem_closedBall_self hr)))))
      exact (h.isConeChart s).preimage_web.superset zero_mem_tripod
    · exact (subset_compl_iff_disjoint_right.1 hY).symm
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  have hQO : Φ.symm '' closedBall 0 1 ⊆ Kᶜ ∩ Q.source := subset_inter h₅ <| by
    rw [hQs, subset_compl_iff_disjoint_right, disjoint_union_right]
    exact ⟨hoff false ρ hρ0.le (by rw [hQs, compl_compl]; exact subset_union_left),
      hoff true ρ⁻¹ (inv_pos.2 hρ0).le (by rw [hQs, compl_compl]; exact subset_union_right)⟩
  have hB := (boundsSmoothBallIn_image hQ hQ' inter_subset_right
    ⟨Φ, h₁, h₂, h₃, h₄, hQO⟩).mono (O' := K'ᶜ) fun _ ⟨y, hy, e⟩ hyK => hy.1 <|
      Q.left_inv hy.2 ▸ (hK _ (Q.map_source hy.2)).2 (e ▸ hyK)
  exact ⟨hZK, Q.toPartialEquiv.image_symm_image_of_subset_target hZt ▸ hB⟩

end FurtherProofs.TightWeb
