/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Surface
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Narrowing

/-!
# Ribbon graphs with narrower ends on the boundary

The arcs of a ribbon graph can be made narrower near their ends on the boundary, such that the
squares there avoid a given closed set.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.exists_narrowing_notMem`: these graphs.
-/

open Set Topology RibbonGraphB

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (RibbonGraph)

/-- **Narrower ends**: the squares at the ends of arcs on the boundary can avoid any closed set
without their middles. -/
theorem exists_narrowing_notMem {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) {B : Set W.W}
    (hB : IsClosed B) (h : ∀ r e, (∀ c top, (r, e) ∉ Γ.legs c top) → Γ.arc r (mid (level e)) ∉ B) :
    ∃ N : Narrowing Γ, N.coupon = Γ.coupon ∧ (∀ c top, ∀ a ∈ Γ.legs c top, N.size a = 1) ∧
      ∀ r e, (∀ c top, (r, e) ∉ Γ.legs c top) →
        ∀ q ∈ unitTile, N.rebox.graph.arc r (q.1, level e, q.2) ∉ B := by
  have key : ∀ a : Fin Γ.arcs × Bool, ∃ δ ∈ Ioc (0 : ℝ) 1, (∀ c top, a ∈ Γ.legs c top → δ = 1) ∧
      ((∀ c top, a ∉ Γ.legs c top) → ∀ q ∈ unitTile,
        Γ.arc a.1 (1 / 2 + δ * (q.1 - 1 / 2), level a.2, δ * q.2) ∉ B) := by
    intro a
    by_cases ha : ∃ c top, a ∈ Γ.legs c top
    · obtain ⟨c, top, hc⟩ := ha
      exact ⟨1, by norm_num, fun _ _ _ => rfl, fun h => absurd hc (h c top)⟩
    push Not at ha
    have hl := RibbonGraph.level_mem a.2
    obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhdsWithin_iff.1
      ((Γ.continuousOn_thick (.inl a.1) _ (mid_mem_box hl)).preimage_mem_nhdsWithin
        (hB.isOpen_compl.mem_nhds (h a.1 a.2 ha)))
    have h₁ : min 1 (ε / 2) ≤ 1 := min_le_left _ _
    have h₂ : min 1 (ε / 2) ≤ ε / 2 := min_le_right _ _
    have h₃ : 0 < min 1 (ε / 2) := by positivity
    refine ⟨min 1 (ε / 2), ⟨h₃, h₁⟩, fun c top hc => absurd hc (ha c top), ?_⟩
    rintro - ⟨s, z⟩ ⟨⟨hs₀, hs₁⟩, hz₀, hz₁⟩
    refine hεB ⟨?_, ⟨?_, ?_⟩, hl, ?_, ?_⟩
    · simp only [mid, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, sub_self]
      refine ⟨⟨?_, ?_⟩, ⟨by linarith, hε⟩, ?_, ?_⟩ <;> nlinarith
    all_goals
      simp only at hs₀ hs₁ hz₀ hz₁ ⊢
      nlinarith
  choose size hsize hone hnot using key
  let N : Narrowing Γ := {
    coupon := Γ.coupon
    isThick_coupon := Γ.isThick_coupon
    image_coupon_subset := fun c => subset_rfl
    place := fun _ => id
    bijOn_place := fun _ => bijOn_id _
    coupon_square := fun c s _ t _ => ⟨rfl, .rfl⟩
    size := size
    size_mem := hsize
    coupon_joint := fun c top i => ⟨1, one_pos, fun s _ z _ t _ => by
      rw [hone _ c top (List.get_mem _ _), one_mul, one_mul, add_sub_cancel]⟩ }
  refine ⟨N, rfl, fun c top a ha => hone a c top ha, fun r e ha q hq => ?_⟩
  have hw : N.width r (level e) = size (r, e) := by
    simpa using N.width_level (r, e) (t := 0) (by norm_num)
  have h₁ := hnot (r, e) ha q hq
  rw [← hw] at h₁
  exact h₁

end FurtherTheorems.GraphHQFT.Thickening
