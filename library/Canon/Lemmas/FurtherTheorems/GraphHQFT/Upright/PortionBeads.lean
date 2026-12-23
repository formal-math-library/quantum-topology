/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Union
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.BisectionExists
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Composition
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.HeightChange

/-!
# Beads on the arcs of composed upright graphs

## Main results

* `FurtherTheorems.GraphHQFT.UprightGraph.Portion.IsComposed.exists_bisections`: there are beads on all
  arcs of a composed graph and of its two parts that correspond to each other.
-/

open Set Function RibbonGraphB FurtherTheory.GraphHQFT
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightGraph.Portion

open FurtherTheory.GraphHQFT.RibbonGraph (portPlace_mem level_mem)
open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {V V' W : HQFT.Cobordism.{0} 2} {Γ : UprightGraph V} {Γ' : UprightGraph V'}
  {Υ : UprightGraph W}

section One

variable (F : Γ.Portion Υ)

/-- A thickened stratum in the interior of the manifold of a portion. -/
theorem isThick_map {f : ℝ × ℝ × ℝ → V.W} (hf : IsThick V ∅ f) : IsThick W ∅ (F.map ∘ f) :=
  hf.comp isOpen_univ F.contMDiff_map.contMDiffOn
    (fun w _ => (V.orientation.preservesAt_toOrientation_iff W.orientation w).2
      (F.isPreserving w)) F.injective_map.injOn fun _ _ => mem_univ _

/-- The heights of the shortened arc in the arc. -/
theorem exists_continuousOn_height (r : Γ.Arc) : ∃ θ : ℝ × ℝ × ℝ → ℝ,
    ContinuousOn θ box ∧ ∀ p ∈ box, θ p ∈ Icc (0 : ℝ) 1 ∧ cmp (θ p) (1 / 2) = cmp p.2.1 (1 / 2) ∧
      Υ.arc (F.arc r) p = F.map (Γ.arc r (p.1, θ p, p.2.2)) := by
  choose! θ hθ hc he using F.exists_arc_eq r
  exact ⟨θ, continuousOn_height (F.map.continuous.comp_continuousOn (Γ.continuousOn_arc r))
    (F.injOn_comp_arc r) (Υ.continuousOn_arc _) hθ he, fun p hp => ⟨hθ p hp, hc p hp, he p hp⟩⟩

/-- **The heights of a piece of an arc near its middle**, in the shortened arc. -/
theorem exists_isHeight_map (r : Γ.Arc) : ∃ a < (1 / 2 : ℝ), ∃ a' > (1 / 2 : ℝ),
    ∀ {h : ℝ × ℝ × ℝ → ℝ} {η : ℝ}, 0 < η → IsHeight h η → (∀ p ∈ box, h p ∈ Ioo a a') →
      ∃ (h' : ℝ × ℝ × ℝ → ℝ) (η' : ℝ), 0 < η' ∧ IsHeight h' η' ∧ (∀ p ∈ box, h' p ∈ Ioo (0 : ℝ) 1) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (-η') (1 + η'), ∀ z ∈ Icc (-1 : ℝ) 1,
          F.map (Γ.arc r (s, h (s, t, z), z)) =
            Υ.arc (F.arc r) (s, h' (s, t, z), z) := by
  obtain ⟨θ, hθc, hθ⟩ := F.exists_continuousOn_height r
  -- the heights of the ends
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1).Nonempty := ⟨(0, 0), by simp⟩
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (fun q : ℝ × ℝ => θ (q.1, t, q.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun t ht =>
    hθc.comp (f := fun q : ℝ × ℝ => (q.1, t, q.2)) (by fun_prop) fun q hq => ⟨hq.1, ht, hq.2⟩
  obtain ⟨q₀, hq₀, h₀⟩ := hK.exists_isMaxOn hne (hc 0 (by simp))
  obtain ⟨q₁, hq₁, h₁⟩ := hK.exists_isMinOn hne (hc 1 (by simp))
  have h₂ := hθ (q₀.1, 0, q₀.2) ⟨hq₀.1, by simp, hq₀.2⟩
  have h₃ := hθ (q₁.1, 1, q₁.2) ⟨hq₁.1, by simp, hq₁.2⟩
  refine ⟨_, (cmp_eq_lt_iff _ _).1 (h₂.2.1.trans ((cmp_eq_lt_iff _ _).2 (by norm_num))), _,
    (cmp_eq_gt_iff _ _).1 (h₃.2.1.trans ((cmp_eq_gt_iff _ _).2 (by norm_num))),
    fun hη hh hb => exists_isHeight_of_lines (G := F.map ∘ Γ.arc r) (Υ.isThick_arc _) hθc
      (fun p hp => (hθ p hp).2.2) (fun s hs z hz => h₀ (show (s, z) ∈ _ from ⟨hs, hz⟩))
      (fun s hs z hz => h₁ (show (s, z) ∈ _ from ⟨hs, hz⟩)) hη hh hb
      (F.isThick_map (isThick_heights (Γ.isThick_arc r) hη hh fun p hp =>
        ⟨h₂.1.1.trans_lt (hb p hp).1, (hb p hp).2.trans_le h₃.1.2⟩))⟩

/-- The middle of an arc is off the coupons of the larger graph. -/
theorem map_middle_notMem {r : Γ.Arc} {p : ℝ × ℝ × ℝ} (hp : p ∈ slab (1 / 2) (1 / 2))
    (c : Υ.Coupon) : F.map (Γ.arc r p) ∉ Υ.coupon c '' box := by
  have hp' := slab_subset (by norm_num) hp
  obtain ⟨s, t, z⟩ := p
  obtain rfl : t = 1 / 2 := le_antisymm hp.2.1.2 hp.2.1.1
  obtain ⟨t, -, ht, h⟩ := F.exists_arc_eq r _ hp'
  obtain rfl : t = 1 / 2 := (cmp_eq_eq_iff _ _).1 (ht.trans (cmp_self_eq_eq _))
  rintro ⟨q, hq, e⟩
  obtain ⟨top, -, -, h'⟩ := Υ.arc_coupon _ c _ hp' q hq (h.trans e.symm)
  cases top <;> norm_num [level] at h'

/-- **Beads on the arcs of a portion** that are also beads on the shortened arcs. -/
theorem exists_bisection_map : ∃ (B : Γ.Bisection) (h : Γ.Arc → ℝ × ℝ × ℝ → ℝ), ∀ r,
    (∀ p ∈ box, h r p ∈ Ioo (0 : ℝ) 1) ∧ (∃ η > 0, IsHeight (h r) η ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Ioo (-η) (1 + η), ∀ z ∈ Icc (-1 : ℝ) 1,
        F.map (B.bead r (portPlace 1 0 s, t, z)) = Υ.arc (F.arc r) (s, h r (s, t, z), z)) ∧
      ∀ c, Disjoint (F.map ∘ B.bead r '' box) (Υ.coupon c '' box) := by
  choose a ha a' ha' H using F.exists_isHeight_map
  have hK : IsClosed (⋃ c, Υ.coupon c '' box) := isClosed_iUnion_of_finite fun c =>
    (isCompact_box.image_of_continuousOn (Υ.continuousOn_coupon c)).isClosed
  obtain ⟨B, hB⟩ := Γ.exists_bisection (fun _ => by norm_num) ha ha'
    (fun _ => hK.isOpen_compl.preimage F.map.continuous) fun r => by
      rintro _ ⟨p, hp, rfl⟩ h
      obtain ⟨c, h⟩ := mem_iUnion.1 h
      exact F.map_middle_notMem hp c h
  choose η hη hh he using B.exists_eq_arc
  choose h' η' hη' hh' hm he' using fun r => H r (hη r) (hh r) (hB r).2
  refine ⟨B, h', fun r => ⟨hm r, ⟨min (η r) (η' r), lt_min (hη r) (hη' r),
    (hh' r).mono (min_le_right _ _), fun s hs t ht z hz => ?_⟩, fun c => disjoint_left.2 ?_⟩⟩
  · have h₁ := min_le_left (η r) (η' r)
    have h₂ := min_le_right (η r) (η' r)
    exact (congrArg _ (he r s hs t ⟨by linarith [ht.1], by linarith [ht.2]⟩ z hz)).trans
      (he' r s hs t ⟨by linarith [ht.1], by linarith [ht.2]⟩ z hz)
  · rintro _ ⟨p, hp, rfl⟩ h
    exact (hB r).1 (mem_image_of_mem _ hp) (mem_iUnion.2 ⟨c, h⟩)

end One

namespace IsComposed

variable {F : Γ.Portion Υ} {F' : Γ'.Portion Υ} (h : F.IsComposed F')

include h

/-- A point in the interior of one of the manifolds is not in the other one. -/
theorem map_ne {v : V.W} {v' : V'.W} (hv : v ∈ (𝓡∂ (2 + 1)).interior V.W ∨
    v' ∈ (𝓡∂ (2 + 1)).interior V'.W) : F.map v ≠ F'.map v' := fun e => by
  obtain ⟨h₁, h₂, -⟩ := h.mem_boundary v v' e
  rcases hv with hv | hv
  exacts [disjoint_left.1 ((𝓡∂ (2 + 1)).disjoint_interior_boundary (M := V.W)) hv h₁,
    disjoint_left.1 ((𝓡∂ (2 + 1)).disjoint_interior_boundary (M := V'.W)) hv h₂]

/-- **There are beads on all arcs that correspond to each other.** -/
theorem exists_bisections : ∃ (B₀ : Γ.Bisection) (B₁ : Γ'.Bisection) (B : Υ.Bisection),
    (∀ r, B.bead (F.arc r) = F.map ∘ B₀.bead r) ∧
      ∀ r, B.bead (F'.arc r) = F'.map ∘ B₁.bead r := by
  obtain ⟨B₀, h₀, H₀⟩ := F.exists_bisection_map
  obtain ⟨B₁, h₁, H₁⟩ := F'.exists_bisection_map
  obtain ⟨e, he⟩ : ∃ e : Γ.Arc ⊕ Γ'.Arc ≃ Υ.Arc, ∀ r, e r = Sum.elim F.arc F'.arc r :=
    ⟨.ofBijective _ h.bijective_arc, fun _ => rfl⟩
  set b : Γ.Arc ⊕ Γ'.Arc → ℝ × ℝ × ℝ → W.W :=
    Sum.elim (fun r => F.map ∘ B₀.bead r) fun r => F'.map ∘ B₁.bead r
  have hi₀ : ∀ r, ∀ q ∈ box, B₀.bead r q ∈ (𝓡∂ (2 + 1)).interior V.W := fun r q hq =>
    (B₀.isThick r).mem_interior hq
  have hi₁ : ∀ r, ∀ q ∈ box, B₁.bead r q ∈ (𝓡∂ (2 + 1)).interior V'.W := fun r q hq =>
    (B₁.isThick r).mem_interior hq
  refine ⟨B₀, B₁, {
    bead r := b (e.symm r)
    height r := Sum.elim h₀ h₁ (e.symm r)
    isThick r := ?_
    height_mem r := ?_
    exists_eq_arc r := ?_
    disjoint_bead r r' hr := ?_
    disjoint_coupon r c := ?_
    eq_of_arc r r' p hp q hq hb := ?_ }, fun r => ?_, fun r => ?_⟩
  · rcases e.symm r with r | r
    exacts [F.isThick_map (B₀.isThick r), F'.isThick_map (B₁.isThick r)]
  · rcases e.symm r with r | r
    exacts [(H₀ r).1, (H₁ r).1]
  · obtain ⟨r | r, rfl⟩ := e.surjective r <;> rw [e.symm_apply_apply, he]
    exacts [(H₀ r).2.1, (H₁ r).2.1]
  · have hr := e.symm.injective.ne hr
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hb⟩
    generalize e.symm r = r at hr hb
    generalize e.symm r' = r' at hr hb
    rcases r with r | r <;> rcases r' with r' | r'
    · exact (B₀.disjoint_bead r r' fun h => hr (by rw [h])).ne_of_mem (mem_image_of_mem _ hp)
        (mem_image_of_mem _ hq) (F.injective_map hb).symm
    · exact h.map_ne (.inl (hi₀ r p hp)) hb.symm
    · exact h.map_ne (.inl (hi₀ r' q hq)) hb
    · exact (B₁.disjoint_bead r r' fun h => hr (by rw [h])).ne_of_mem (mem_image_of_mem _ hp)
        (mem_image_of_mem _ hq) (F'.injective_map hb).symm
  · rcases e.symm r with r | r
    exacts [(H₀ r).2.2 c, (H₁ r).2.2 c]
  · obtain ⟨r | r, rfl⟩ := e.surjective r <;> obtain ⟨r' | r', rfl⟩ := e.surjective r' <;>
      rw [e.symm_apply_apply, he] at hb
    · obtain ⟨t, ht, -, h'⟩ := F.exists_arc_eq r p hp
      obtain ⟨rfl, hq⟩ := B₀.eq_of_arc r r' (p.1, t, p.2.2) ⟨hp.1, ht, hp.2.2⟩ q hq
        (F.injective_map (h'.symm.trans hb))
      exact ⟨rfl, hq⟩
    · obtain ⟨t, -, -, h'⟩ := F.exists_arc_eq r p hp
      exact (h.map_ne (.inr (hi₁ r' q hq)) (h'.symm.trans hb)).elim
    · obtain ⟨t, -, -, h'⟩ := F'.exists_arc_eq r p hp
      exact (h.map_ne (.inl (hi₀ r' q hq)) (h'.symm.trans hb).symm).elim
    · obtain ⟨t, ht, -, h'⟩ := F'.exists_arc_eq r p hp
      obtain ⟨rfl, hq⟩ := B₁.eq_of_arc r r' (p.1, t, p.2.2) ⟨hp.1, ht, hp.2.2⟩ q hq
        (F'.injective_map (h'.symm.trans hb))
      exact ⟨rfl, hq⟩
  · exact congrArg b (e.symm_apply_eq.2 (he (.inl r)).symm)
  · exact congrArg b (e.symm_apply_eq.2 (he (.inr r)).symm)

end IsComposed

end FurtherTheorems.GraphHQFT.UprightGraph.Portion

end
