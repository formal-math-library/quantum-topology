/-
The number of circles after the last gluing.
-/
import Canon.Lemmas.FurtherProofs.TightWeb.Arcs
import Canon.Lemmas.FurtherProofs.TightWeb.Chords
import Canon.Lemmas.FurtherProofs.TightWeb.GluingSymm
import Canon.Lemmas.Topology.QuotientComponents

/-!
# The number of circles after the last gluing

When a web with two vertices is glued at them, the result is a link.  The ends of the edges may be
matched in six ways, and both parities of the number of circles occur.

## Main results

* `FurtherProofs.TightWeb.exists_even_circles`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.TightWeb

theorem turn_tip {A : Space ≃ₗᵢ[ℝ] Space} {σ : Equiv.Perm (Fin 3)}
    (hσ : ∀ k, A (tip k) = tip (σ k)) (k : Fin 3) : turn A (tip k) = tip (σ k) := by
  rw [turn, norm_tip, one_pow, inv_one, one_smul, hσ]

theorem arcs_subset_outside {N : Type*} (K : Set N) (b : Bool → Space → N) :
    arcs K b ⊆ outside b := by
  rintro x ⟨-, hx⟩ hx'
  exact hx (iUnion_mono (fun s ↦ image_mono (closedBall_subset_ball (by norm_num))) hx')

namespace IsGluing

variable {N : Type u} [TopologicalSpace N] [ChartedSpace Space N] {N' : Type v}
  [TopologicalSpace N'] [ChartedSpace Space N'] {K V : Set N} {K' V' : Set N'}
  {b : Bool → Space → N} {A : Space ≃ₗᵢ[ℝ] Space} {q : N → N'} (h : IsGluing K V K' V' b A q)
include h

/-- The arcs are mapped onto the new web. -/
theorem exists_mem_arcs {y : N'} (hy : y ∈ K') : ∃ x ∈ arcs K b, q x = y := by
  obtain ⟨x, hx, rfl⟩ := h.image_outside.ge (mem_univ y)
  by_cases hxb : x ∈ ⋃ s, b s '' ball 0 1
  swap
  · exact ⟨x, ⟨(h.mem_web x hx).1 hy, hxb⟩, rfl⟩
  obtain ⟨s, z, hz, rfl⟩ := mem_iUnion.1 hxb
  rw [mem_ball_zero_iff] at hz
  have hz2 := (h.mem_outside_iff _ _).1 hx
  have hz0 : 0 < ‖z‖ := one_half_pos.trans hz2
  -- the other point of the same image is outside the unit ball
  obtain ⟨s', w, hw, hq⟩ : ∃ s' w, 1 ≤ ‖w‖ ∧ q (b s' w) = q (b s z) := by
    rcases s
    · refine ⟨true, turn A z, ?_, h.map_turn ⟨hz2, hz.trans one_lt_two⟩⟩
      rw [norm_turn]
      exact (one_le_inv₀ hz0).2 hz.le
    · have hw : ‖turn A.symm z‖ = ‖z‖⁻¹ := norm_turn _ _
      have h1 : 1 ≤ ‖z‖⁻¹ := (one_le_inv₀ hz0).2 hz.le
      refine ⟨false, turn A.symm z, hw ▸ h1, ?_⟩
      rw [← h.map_turn, turn_turn_symm A (norm_pos_iff.1 hz0)]
      rw [hw]
      refine ⟨one_half_lt_one.trans_le h1, ?_⟩
      rw [← inv_inv (2 : ℝ), inv_lt_inv₀ hz0 (by norm_num)]
      simpa using hz2
  have hwo := (h.mem_outside_iff s' _).2 (one_half_lt_one.trans_le hw)
  refine ⟨_, (chart_mem_arcs_iff h.isConeChart h.disjoint).2 ⟨?_, hw⟩, hq⟩
  rw [← (h.isConeChart s').preimage_web]
  exact (h.mem_web _ hwo).1 (hq ▸ hy)

/-- Two points of the arcs are identified when they are ends that are joined. -/
theorem eq_iff_of_mem_arcs {σ : Equiv.Perm (Fin 3)} (hσ : ∀ k, A (tip k) = tip (σ k)) {x y : N}
    (hx : x ∈ arcs K b) (hy : y ∈ arcs K b) : q x = q y ↔ x = y ∨
      ∃ k, x = arcEnd b (false, k) ∧ y = arcEnd b (true, σ k) ∨
        y = arcEnd b (false, k) ∧ x = arcEnd b (true, σ k) := by
  have key : ∀ {z}, b false z ∈ arcs K b → b true (turn A z) ∈ arcs K b →
      ∃ k, b false z = arcEnd b (false, k) ∧ b true (turn A z) = arcEnd b (true, σ k) := by
    intro z hz hz'
    obtain ⟨h1, h2⟩ := (chart_mem_arcs_iff h.isConeChart h.disjoint).1 hz
    have h3 := ((chart_mem_arcs_iff h.isConeChart h.disjoint).1 hz').2
    rw [norm_turn, one_le_inv₀ (one_pos.trans_le h2)] at h3
    obtain ⟨k, t, ht, rfl⟩ := mem_tripod_iff_exists.1 h1
    have h4 := le_antisymm h3 h2
    rw [norm_smul, norm_tip, mul_one, Real.norm_of_nonneg ht] at h4
    rw [h4, one_smul, turn_tip hσ]
    exact ⟨k, rfl, rfl⟩
  rw [h.eq_iff x (arcs_subset_outside K b hx) y (arcs_subset_outside K b hy)]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨z, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (key hx hy).imp fun k ↦ .inl
    · exact (key hy hx).imp fun k ↦ .inr
  · rintro ⟨k, hk⟩
    refine ⟨tip k, by rw [norm_tip]; norm_num, ?_⟩
    rw [turn_tip hσ]
    exact hk

end IsGluing

/-- The spheres round the last two vertices can be glued such that the link has an even number of
components. -/
theorem exists_even_circles {N : Type u} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N] {K V : Set N} (hw : IsWeb K V)
    {b : Bool → Space → N} (hb : ∀ s, IsConeChart K V (b s))
    (hd : Disjoint (range (b false)) (range (b true))) (hV : V = {b false 0, b true 0}) :
    ∃ A : Space ≃ₗᵢ[ℝ] Space, A '' tripod = tripod ∧
      LinearMap.det (A.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 ∧
      ∀ (N' : Type v) [TopologicalSpace N'] [T2Space N'] [ChartedSpace Space N'] (K' V' : Set N')
        (q : N → N'), IsGluing K V K' V' b A q → Even (Nat.card (ConnectedComponents K')) := by
  let e : Bool × Fin 3 → arcs K b := fun a ↦ ⟨arcEnd b a, arcEnd_mem_arcs hb hd a⟩
  have he : OpenArc.IsCurve e := isCurve_arcEnd hb hd hw hV
  have hc : CompactSpace (arcs K b) := isCompact_iff_compactSpace.1 (hw.isClosed.sdiff
    (isOpen_iUnion fun s ↦ (hb s).isOpenEmbedding.isOpenMap _ isOpen_ball)).isCompact
  have := he.finite_connectedComponents
  obtain ⟨σ, hσ⟩ := exists_perm_even_card (c := fun a ↦ (e a : ConnectedComponents (arcs K b)))
    (he.exists_other_end fun a a' h ↦ arcEnd_injective hb hd (congrArg Subtype.val h))
  obtain ⟨A, hA, hdet⟩ := exists_isometry_tip σ
  refine ⟨A, image_tripod_eq hA, hdet, fun N' _ _ _ K' V' q h ↦ ?_⟩
  let f : arcs K b → K' := fun x ↦ ⟨q x, (h.mem_web x (arcs_subset_outside K b x.2)).2 x.2.1⟩
  have hf : Continuous f := .subtype_mk (continuousOn_iff_continuous_domRestrict.1
    (h.isLocalDiffeomorphOn.contMDiffOn.continuousOn.mono (arcs_subset_outside K b))) _
  have hfs : Function.Surjective f := fun y ↦ by
    obtain ⟨x, hx, hxy⟩ := h.exists_mem_arcs y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hff : ∀ x y, f x = f y ↔ x = y ∨ ∃ k, x = e (false, k) ∧ y = e (true, σ k) ∨
      y = e (false, k) ∧ x = e (true, σ k) := fun x y ↦ by
    simpa [f, e, Subtype.ext_iff] using h.eq_iff_of_mem_arcs hA x.2 y.2
  rw [(hf.isClosedMap.isQuotientMap hf hfs).card_connectedComponents_eq]
  refine hσ _ ?_ fun k ↦ ⟨_, _, rfl, rfl, (hff _ _).2 (.inr ⟨k, .inl ⟨rfl, rfl⟩⟩)⟩
  rintro _ _ ⟨x, y, rfl, rfl, hxy⟩
  rcases (hff _ _).1 hxy with rfl | ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  exacts [.inl rfl, .inr ⟨k, .inl ⟨rfl, rfl⟩⟩, .inr ⟨k, .inr ⟨rfl, rfl⟩⟩]

end FurtherProofs.TightWeb
