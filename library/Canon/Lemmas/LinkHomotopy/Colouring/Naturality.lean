/-
Transport of flat connections is natural in the group.
-/
import Canon.Lemmas.LinkHomotopy.Colouring.Transport

/-!
# Naturality of the transport across an elementary move

Homomorphisms that carry one flat connection and its quotient connection to another carry the
meridian and the transported connection to those of the other.

## Main results

* `LinkHomotopy.Sweep.Data.isMeridianAt_map`: meridians map to meridians.
* `LinkHomotopy.Sweep.Data.map_transport_eq`: transports map to transports.
-/

open Set Filter Metric
open scoped Topology

namespace LinkHomotopy

namespace Sweep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G Q G' Q' : Type*} [Group G] [Group Q] [Group G'] [Group Q']

/-- The image of the choices of a transport under a map of groups. -/
def Frame.map (F : Frame E G) (φ : G → G') : Frame E G' :=
  ⟨φ F.meridian, F.base, φ ∘ F.lift⟩

variable {S : Sweep E} {π : G →* Q} {π' : G' →* Q'} {φ : G →* G'} {ψ : Q →* Q'}
variable {X₀ X₁ Y : Set E} {c : E → E → G} {q : E → E → Q}
variable {c' : E → E → G'} {q' : E → E → Q'}

namespace Data

/-- In a ball off the new link, a segment from a point off the plane to a point of the plane off
the rim misses the old link. -/
theorem segment_probe_compl (D : S.Data π X₀ X₁ Y c q) {p x z : E} {r : ℝ}
    (hr : ball p r ⊆ X₁ᶜ) (hx : x ∈ ball p r) (hz : z ∈ ball p r) (hhx : S.height x ≠ 0)
    (hhz : S.height z = 0) (hzr : z ∉ S.rim) : segment ℝ x z ⊆ X₀ᶜ := by
  intro w hw
  refine D.notMem₀ (hr ((convex_ball p r).segment_subset hx hz hw)) fun h => hzr ?_
  obtain ⟨a, b, -, -, hab, rfl, hf⟩ := apply_mem_segment S.height hw
  rw [h.1.1, hhz, mul_zero, add_zero, eq_comm, mul_eq_zero, or_iff_left hhx] at hf
  subst hf
  rw [zero_add] at hab
  subst hab
  simpa using h

/-- A segment of the tile misses the other link. -/
theorem segment_tile_compl (D : S.Data π X₀ X₁ Y c q) {x y : E} (hx : x ∈ S.tile)
    (hy : y ∈ S.tile) : segment ℝ x y ⊆ Yᶜ :=
  fun _ hw hwY => D.disjoint_tile.le_bot ⟨hwY, S.convex_tile.segment_subset hx hy hw⟩

/-- A meridian maps to a meridian. -/
theorem isMeridianAt_map (D : S.Data π X₀ X₁ Y c q) (hπ' : CommKernel π')
    (hcomm : ∀ g, π' (φ g) = ψ (π g))
    (hc : ∀ x y, segment ℝ x y ⊆ X₀ᶜ → φ (c x y) = c' x y)
    (hq : ∀ x y, segment ℝ x y ⊆ Yᶜ → ψ (q x y) = q' x y) {p : E} (hp : p ∈ S.rim \ X₁) {a : G}
    (ha : a ∈ π.ker) (h : S.IsMeridianAt π c q p a) : S.IsMeridianAt π' c' q' p (φ a) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨s, hs, hB⟩ := Metric.isOpen_iff.1 D.isClosed₁.isOpen_compl p hp.2
  refine ⟨min r s, lt_min hr hs, fun x hx y hy zi hzi zo hzo hhx hhy hhi hho hii ho => ?_⟩
  have hl := ball_subset_ball (x := p) (min_le_left r s)
  have hB' : ball p (min r s) ⊆ X₁ᶜ := (ball_subset_ball (min_le_right r s)).trans hB
  have hzo' : zo ∉ S.rim := fun h => by
    obtain ⟨k, hk⟩ := ho
    exact absurd (h.1.2 k) (not_le_of_gt hk)
  have hzi' := S.notMem_rim_of_mem_inner hii
  have h' := congrArg φ (h x (hl hx) y (hl hy) zi (hl hzi) zo (hl hzo) hhx hhy hhi hho hii ho)
  rw [map_mul, map_mul, map_mul, map_kernelAct D.commKernel hπ' D.surjective hcomm _ ha, map_mul,
    hc _ _ (D.segment_probe_compl hB' hx hzo hhx.ne hho hzo'),
    hc _ _ (segment_symm ℝ y zo ▸ D.segment_probe_compl hB' hy hzo hhy.ne' hho hzo'),
    hc _ _ (D.segment_probe_compl hB' hx hzi hhx.ne hhi hzi'),
    hc _ _ (segment_symm ℝ y zi ▸ D.segment_probe_compl hB' hy hzi hhy.ne' hhi hzi'),
    hq _ _ (((convex_ball p _).segment_subset hx (mem_ball_self (lt_min hr hs))).trans
      (hB'.trans (compl_subset_compl.2 D.subset₁))),
    hq _ _ (D.segment_tile_compl hp.1.1 S.centre_mem_tile)] at h'
  exact h'

/-- The transported connection maps to the transported connection. -/
theorem map_transport_eq (D : S.Data π X₀ X₁ Y c q) {F : Frame E G}
    (hF : S.IsFrame π X₀ X₁ c q F) (hπ' : CommKernel π')
    (hcomm : ∀ g, π' (φ g) = ψ (π g)) {X₀' : Set E} (hX : X₀' ⊆ X₀) (hX' : X₀ \ X₁ ⊆ X₀')
    (hc : ∀ x y, segment ℝ x y ⊆ X₀ᶜ → φ (c x y) = c' x y)
    (hq : ∀ x y, segment ℝ x y ⊆ Yᶜ → ψ (q x y) = q' x y) {x y : E}
    (h : segment ℝ x y ⊆ X₁ᶜ) :
    φ (S.transport π X₀ c q F x y) = S.transport π' X₀' c' q' (F.map φ) x y := by
  classical
  obtain ⟨L, hL⟩ := D.exists_limit hF h
  rw [transport_eq hL]
  refine (transport_eq ?_).symm
  have hgauge : ∀ z, z ∉ X₁ → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      φ (S.gaugeAt X₀ c F ε z) = S.gaugeAt X₀' c' (F.map φ) ε z := by
    intro z hz
    have hto : Tendsto (fun ε => z + S.germ ε) (𝓝[>] 0) (𝓝 z) := by
      simpa using S.germ_tendsto.const_add z
    by_cases hz₀ : z ∈ X₀
    · obtain ⟨s, hs, hsB, hb, hbn⟩ := hF.base_spec z ⟨hz₀, hz⟩
      filter_upwards [hto.eventually_mem (ball_mem_nhds z hs), S.eventually_height z] with ε h₁ h₂
      rw [gaugeAt, gaugeAt, if_pos hz₀, if_pos (hX' ⟨hz₀, hz⟩), map_mul,
        hc _ _ ((((convex_ball z s).inter (convex_neg S.height)).segment_subset ⟨hb, hbn⟩
          ⟨h₁, h₂.1 (D.sdiff_subset ⟨hz₀, hz⟩).1.1.le⟩).trans (D.lower_compl₀ hsB))]
      rfl
    · obtain ⟨s, hs, hsB⟩ := Metric.isOpen_iff.1 D.isClosed₀.isOpen_compl z hz₀
      filter_upwards [hto.eventually_mem (ball_mem_nhds z hs)] with ε h₁
      rw [gaugeAt, gaugeAt, if_neg hz₀, if_neg fun h' => hz₀ (hX h'),
        hc _ _ (((convex_ball z s).segment_subset (mem_ball_self hs) h₁).trans hsB)]
  filter_upwards [hL, hgauge x (h (left_mem_segment ℝ x y)), hgauge y (h (right_mem_segment ℝ x y)),
    S.eventually_good x y, S.eventually_segment_subset D.isClosed₁.isOpen_compl h]
    with ε h₀ hgx hgy hg ⟨_, _, _, _, _, _, _, hseg⟩
  have hgen : φ (S.generic π c q F (x + S.germ ε) (y + S.germ ε)) =
      S.generic π' c' q' (F.map φ) (x + S.germ ε) (y + S.germ ε) := by
    set u := x + S.germ ε
    set v := y + S.germ ε
    have hcorr : φ (S.correction π q F u v) = S.correction π' q' (F.map φ) u v := by
      simp only [correction]
      by_cases hh : S.height u * S.height v < 0 ∧ S.crossing u v ∈ S.inner
      swap
      · rw [if_neg hh, if_neg hh, map_one]
      have hne : S.height u ≠ S.height v := fun e => by
        have := hh.1
        rw [e] at this
        exact (mul_self_nonneg _).not_gt this
      have hq₁ : ψ (q u (S.crossing u v) * q (S.crossing u v) S.centre) =
          q' u (S.crossing u v) * q' (S.crossing u v) S.centre := by
        rw [map_mul, hq _ _ (((convex_segment u v).segment_subset (left_mem_segment ℝ u v)
            (S.crossing_mem_segment hh.1)).trans (hseg.trans (compl_subset_compl.2 D.subset₁))),
          hq _ _ (D.segment_tile_compl (S.mem_tile_of_mem_inner (S.height_crossing hne) hh.2)
            S.centre_mem_tile)]
      rw [if_pos hh, if_pos hh]
      by_cases hu : S.height u < 0
      · rw [if_pos hu, if_pos hu,
          map_kernelAct D.commKernel hπ' D.surjective hcomm _ hF.meridian_mem, hq₁]
        rfl
      · rw [if_neg hu, if_neg hu, map_inv,
          map_kernelAct D.commKernel hπ' D.surjective hcomm _ hF.meridian_mem, hq₁]
        rfl
    rw [generic, generic, map_mul, hcorr, hc _ _ (D.segment_compl₀ hg hseg)]
  rw [← h₀, transportAt, transportAt, map_mul, map_mul, map_inv, hgx, hgy, hgen]

end Data

end Sweep

end LinkHomotopy
