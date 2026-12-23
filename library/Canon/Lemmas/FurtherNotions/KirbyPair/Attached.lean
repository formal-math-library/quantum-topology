/-
The front boundaries before and after one more 1-handle is attached.
-/
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.DisjointSupports
import Canon.Lemmas.FurtherNotions.KirbySlide.AddPair
import Canon.Lemmas.FurtherNotions.KirbySlide.MovedPiece
import Canon.Lemmas.FurtherNotions.KirbyValue.Cut

/-!
# Attaching one more 1-handle

Off the feet of a new 1-handle `φ` the front boundaries before and after it is attached are drawn in
the same way.  An isotopy off a page is an isotopy of space, so that the isotopies of the new front
boundary are also isotopies of the old one.

## Main definitions

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsAttached`: one more 1-handle is attached.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsAttached.trace_eq`: points off the feet of the new
  handle.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsAttached.exists_isIsotopyEnd`: isotopies.
-/

open Set Function Metric Topology TopologicalSpace Skein FurtherNotions.KirbyIsotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody

variable {s t : ℕ}

/-- The 1-handles of `V'` are those of `V` and one more, with the attaching map `φ`. -/
structure IsAttached (V : OneHandlebody s t) (φ : AttachingMap) (V' : OneHandlebody s t) :
    Prop where
  notMem : φ ∉ V.handles
  height_eq : V'.height = V.height
  handles_eq : V'.handles = insert φ V.handles

namespace IsAttached

variable {V V' : OneHandlebody s t} {φ : AttachingMap} (h : V.IsAttached φ V')
include h

/-- The new attaching map is not among the feet of the old front boundary. -/
theorem notMem_feet : φ ∉ V.region.feet :=
  (Handlebody.notMem_feet h.notMem h.height_eq h.handles_eq).1

/-- The feet of the new front boundary are those of the old one and the new attaching map. -/
theorem feet_eq : V'.region.feet = insert φ V.region.feet :=
  (Handlebody.notMem_feet h.notMem h.height_eq h.handles_eq).2

/-- The new attaching map is among the feet of the new front boundary. -/
theorem mem_feet : φ ∈ V'.region.feet :=
  h.feet_eq ▸ mem_insert _ _

/-- Both front boundaries lie in the same slab of space. -/
theorem carrier_eq : V'.region.carrier = V.region.carrier :=
  congrArg slab h.height_eq

/-- The feet of the old front boundary and the new attaching map are together the feet of 1-handles.
-/
theorem isFeet : IsFeet (insert φ V.region.feet) :=
  h.feet_eq ▸ V'.region.isFeet

/-- The two closed balls at the feet of the new 1-handle form a closed set. -/
theorem isClosed_balls : IsClosed (balls {φ}) := by
  have e : balls {φ} = ⋃ b, φ b '' closedBall 0 2 := by
    ext p
    simp [balls]
  rw [e]
  exact isClosed_iUnion_of_finite fun b => ((isCompact_closedBall 0 2).image
    (h.isFeet.contDiff φ (mem_insert _ _) b).continuous).isClosed

/-- Points off the feet of the new handle are drawn in the same way before and after the handle is
attached. -/
theorem trace_eq {p : Space} (hp : p ∈ V.region.outside) (hp' : p ∈ V'.region.outside)
    (hφ : p ∉ balls {φ}) :
    V'.region.trace {V'.region.toFront ⟨p, hp'⟩} = V.region.trace {V.region.toFront ⟨p, hp⟩} := by
  have h₁ := Region.isEmbedding_without h.notMem_feet h.isFeet h.isClosed_balls
    (R := V.region) (R' := V.region) rfl subset_rfl (subset_insert _ _)
  have h₂ := Region.isEmbedding_without h.notMem_feet h.isFeet h.isClosed_balls
    (R := V.region) (R' := V'.region) h.carrier_eq (h.feet_eq ▸ subset_insert _ _) h.feet_eq.le
  let q : (V.region.without h.isClosed_balls).outside := ⟨p, ⟨hp.1, hφ⟩, hp.2⟩
  have e₁ := h₁.trace_image {Region.toFront _ q}
  have e₂ := h₂.trace_image {Region.toFront _ q}
  rw [image_singleton, h₁.map_toFront] at e₁
  rw [image_singleton, h₂.map_toFront] at e₂
  exact e₂.trans e₁.symm

/-- More handles leave less of the slab. -/
theorem cut_le {r : ℝ} : V'.cut (cutRadius fun _ => r) ≤ V.cut (cutRadius fun _ => r) := by
  intro p hp
  rw [mem_cut] at hp ⊢
  exact ⟨h.height_eq ▸ hp.1, fun ψ hψ => hp.2 ψ (h.feet_eq ▸ mem_insert_of_mem _ hψ)⟩

/-- **Isotopies off a page.**  The end of an isotopy of the new front boundary off one page is also
the end of an isotopy of the old one. -/
theorem exists_isIsotopyEnd {r : ℝ} (hr : r ∈ Ioo (1 / 2 : ℝ) 2)
    {f' : V'.region.Front → V'.region.Front}
    (hf' : IsIsotopyEnd (𝓡 3) (V'.region.pages {r})ᶜ f') :
    ∃ f, IsIsotopyEnd (𝓡 3) (V.region.pages {r})ᶜ f ∧ ∀ x x',
      V'.region.trace {x'} = V.region.trace {x} → Disjoint (V'.region.trace {x'}) (balls {φ}) →
      Disjoint (V'.region.trace {f' x'}) (balls {φ}) →
        V'.region.trace {f' x'} = V.region.trace {f x} := by
  let x₀ : V.region.Front := Classical.arbitrary _
  let x₀' : V'.region.Front := Classical.arbitrary _
  have hρ : V.IsCut (cutRadius fun _ => r) := isCut_cutRadius fun _ _ => hr
  have hρ' : V'.IsCut (cutRadius fun _ => r) := isCut_cutRadius fun _ _ => hr
  obtain ⟨Φ, h1, h0, ⟨K, hKU, hK, hKΦ⟩, hf⟩ := id hf'
  obtain ⟨Θ, hΘ, hΦΘ⟩ := exists_isSupportedFamily_cut (x₀ := x₀') hρ' h1 h0 hK
    (by rwa [image_cut hr]) hKΦ
  have hΘ' : Manifold.IsSupportedFamily (V.cut (cutRadius fun _ => r) : Set Space) Θ := by
    obtain ⟨a, b, c, C, hC, hCU, hid⟩ := id hΘ
    exact ⟨a, b, c, C, hC, hCU.trans h.cut_le, hid⟩
  obtain ⟨f, hfI, hfΘ⟩ := KirbyIsotopy.exists_isIsotopyEnd_of_isSupportedFamily
    (V.cut (cutRadius fun _ => r)).isOpen
    (fun p hp => Region.isLocalDiffeomorphAt_point (x₀ := x₀) (cut_le_outside hρ hp))
    (injOn_point_cut hρ) hΘ'
  rw [image_cut hr] at hfI
  refine ⟨f, hfI, fun x x' hx hd hd' => ?_⟩
  by_cases hc : x' ∈ V'.region.pages {r}
  · obtain ⟨ψ, hψ, v, hv, p, rfl, hp⟩ := id hc
    obtain ⟨hpo, hpx⟩ := hx.le (Region.coe_mem_trace_iff.2 (mem_singleton _))
    obtain rfl : V.region.toFront ⟨p, hpo⟩ = x := hpx
    have hvs : v ∈ shell := by
      rw [shell, mem_ofPred_eq, mem_singleton_iff.1 hv]
      exact hr
    have hψ' : ψ ∈ V.region.feet := by
      refine (h.feet_eq.le hψ).resolve_left ?_
      rintro rfl
      refine disjoint_left.1 hd (Region.coe_mem_trace_iff.2 (mem_singleton _)) ?_
      obtain hp | hp := hp
      · exact ⟨ψ, rfl, false, v, mem_closedBall_of_mem_shell hvs, hp.symm⟩
      · exact ⟨ψ, rfl, true, _, mem_closedBall_of_mem_shell (invert_mem_shell hvs), hp.symm⟩
    rw [hf'.eq_of_notMem fun h => h hc, hfI.eq_of_notMem fun h => h ⟨ψ, hψ', v, hv, _, rfl, hp⟩, hx]
  · obtain ⟨p, hp, rfl⟩ := (image_cut (x₀ := x₀') hr).ge hc
    have hpo := cut_le_outside hρ' hp
    have hpx := hx.le ((Region.mem_trace_iff_point (x₀ := x₀') hpo).2 (mem_singleton _))
    obtain rfl : V.region.point x₀ p = x :=
      (Region.mem_trace_iff_point (cut_le_outside hρ (h.cut_le hp))).1 hpx
    have hq := hΘ.mapsTo 1 hp
    have e : f' (V'.region.point x₀' p) = V'.region.point x₀' (Θ 1 p) := by
      rw [hΦΘ 1 p hp, hf]
    rw [e] at hd' ⊢
    rw [hfΘ p (h.cut_le hp), Region.point_of_mem (cut_le_outside hρ' hq),
      Region.point_of_mem (cut_le_outside hρ (h.cut_le hq))]
    exact h.trace_eq _ _ (disjoint_left.1 hd'
      ((Region.mem_trace_iff_point (x₀ := x₀') (cut_le_outside hρ' hq)).2 (mem_singleton _)))

/-- An isotopy of the front face moves the handles without the new one. -/
theorem exists_isCarriedTo {V₁ : OneHandlebody s t} {F : ℝ → Space → Space}
    (hF : Handlebody.IsFaceIsotopy s t V'.height V₁.height F) (hc : V'.IsCarriedTo V₁ (F 1)) :
    ∃ (V₀ : OneHandlebody s t) (ψ : AttachingMap), V₀.IsAttached ψ V₁ ∧
      V.IsCarriedTo V₀ (F 1) ∧ ∀ b, EqOn (ψ b) (F 1 ∘ φ b) (closedBall 0 2) := by
  obtain ⟨ψ, hψ, hψF⟩ := hc.1 φ (h.handles_eq ▸ mem_insert _ _)
  have h0 : (0 : Space) ∈ closedBall (0 : Space) 2 := mem_closedBall_self zero_le_two
  let V₀ : OneHandlebody s t :=
    { height := V₁.height
      one_le_height := V₁.one_le_height
      handles := V₁.handles \ {ψ}
      isFeet := V₁.isFeet.mono (union_subset_union_left _ (union_subset_union_right _ sdiff_subset))
      mem_slab := fun χ hχ => V₁.mem_slab χ hχ.1 }
  refine ⟨V₀, ψ, ⟨fun h => h.2 rfl, rfl, (insert_sdiff_self_of_mem hψ).symm⟩,
    ⟨fun χ hχ => ?_, fun χ hχ => ?_⟩, hψF⟩
  · obtain ⟨χ', hχ', e⟩ := hc.1 χ (h.handles_eq ▸ mem_insert_of_mem _ hχ)
    refine ⟨χ', ⟨hχ', ?_⟩, e⟩
    rintro rfl
    have e1 : F 1 (χ false 0) = F 1 (φ false 0) := (e false h0).symm.trans (hψF false h0)
    obtain ⟨rfl, -⟩ := h.isFeet.injective χ (mem_insert_of_mem _ (Or.inl (Or.inr hχ))) φ
      (mem_insert _ _) false false 0 h0 0 h0 ((hF.bijective 1).1 e1)
    exact h.notMem hχ
  · obtain ⟨χ', hχ', e⟩ := hc.2 χ hχ.1
    refine ⟨χ', (h.handles_eq.le hχ').resolve_left ?_, e⟩
    rintro rfl
    exact hχ.2 (V₁.isFeet.injective χ (Or.inl (Or.inr hχ.1)) ψ (Or.inl (Or.inr hψ)) false false 0
      h0 0 h0 ((e false h0).trans (hψF false h0).symm)).1

end IsAttached

end FurtherNotions.RelativeHandlebody.OneHandlebody

end
