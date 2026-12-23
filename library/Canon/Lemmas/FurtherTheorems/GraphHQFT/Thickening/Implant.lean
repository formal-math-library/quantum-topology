/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
# Implanting maps of a model space

A self-map of a compact set `R` of a model space which is the identity off an open part of `R` is
carried by an embedding of `R` to a self-map of the ambient space that is the identity off the image
of `R`.

## Main definitions

* `FurtherTheorems.GraphHQFT.Thickening.implant`: the implanted map.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.continuousOn_of_comp`: lifts through an embedding of a compact
  set are continuous.
* `FurtherTheorems.GraphHQFT.Thickening.continuous_implant`: implanted maps are continuous with their
  parameters.
-/

open Set Function Topology

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

variable {X Y Z K : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace K]

/-- A map into a compact set is continuous if its composite with an embedding of this set is. -/
theorem continuousOn_of_comp [T2Space X] {i : Y → X} {R : Set Y} (hR : IsCompact R)
    (hi : ContinuousOn i R) (hinj : InjOn i R) {σ : Z → Y} {S : Set Z} (hσ : MapsTo σ S R)
    (h : ContinuousOn (fun z => i (σ z)) S) : ContinuousOn σ S := by
  have : CompactSpace R := isCompact_iff_compactSpace.1 hR
  have he : IsClosedEmbedding (R.domRestrict i) :=
    hi.domRestrict.isClosedEmbedding (injOn_iff_injective.1 hinj)
  rw [continuousOn_iff_continuous_domRestrict] at h ⊢
  have h' : Continuous fun z : S => (⟨σ z, hσ z.2⟩ : R) := he.isEmbedding.continuous_iff.2 h
  exact continuous_subtype_val.comp h'

open Classical in
/-- The map that is `g` on the part `R` of the model, embedded by `i`, and the identity off it. -/
def implant (i : Y → X) (R : Set Y) (g : Y → Y) (x : X) : X :=
  if h : x ∈ i '' R then i (g h.choose) else x

variable {i : Y → X} {R : Set Y} {g : Y → Y}

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem implant_apply (hi : InjOn i R) {y : Y} (hy : y ∈ R) : implant i R g (i y) = i (g y) := by
  have h : i y ∈ i '' R := mem_image_of_mem i hy
  rw [implant, dif_pos h, hi h.choose_spec.1 hy h.choose_spec.2]

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem implant_of_notMem {x : X} (hx : x ∉ i '' R) : implant i R g x = x :=
  dif_neg hx

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem injective_implant (hi : InjOn i R) (hg : InjOn g R) (hm : MapsTo g R R) :
    Injective (implant i R g) := by
  have key : ∀ x, x ∈ i '' R ↔ implant i R g x ∈ i '' R := fun x => by
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨y, hy, rfl⟩
      rw [implant_apply hi hy]
      exact mem_image_of_mem i (hm hy)
    · by_contra hx
      rw [implant_of_notMem hx] at h
      exact hx h
  intro x x' h
  by_cases hx : x ∈ i '' R
  · have hx' : x' ∈ i '' R := (key x').2 (h ▸ (key x).1 hx)
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hx'
    rw [implant_apply hi hy, implant_apply hi hy'] at h
    rw [hg hy hy' (hi (hm hy) (hm hy') h)]
  · have hx' : x' ∉ i '' R := fun hx' => hx ((key x).2 (h ▸ (key x').1 hx'))
    rwa [implant_of_notMem hx, implant_of_notMem hx'] at h

/-- **Implanted maps are continuous** with their parameters. -/
theorem continuous_implant [T2Space X] (hR : IsCompact R) (hi : ContinuousOn i R)
    (hinj : InjOn i R) {O : Set Y} (hOR : O ⊆ R) (hO : IsOpen (i '' O)) {g : K → Y → Y}
    (hg : ContinuousOn (fun p : K × Y => g p.1 p.2) (univ ×ˢ R)) (hm : ∀ k, MapsTo (g k) R R)
    (hgO : ∀ k, ∀ y ∈ R, y ∉ O → g k y = y) :
    Continuous fun p : K × X => implant i R (g p.1) p.2 := by
  have h₁ : ContinuousOn (fun p : K × X => implant i R (g p.1) p.2) (univ ×ˢ (i '' R)) := by
    rcases R.eq_empty_or_nonempty with rfl | ⟨y₀, -⟩
    · simp
    have : Nonempty Y := ⟨y₀⟩
    have hc : ContinuousOn (invFunOn i R) (i '' R) :=
      continuousOn_of_comp hR hi hinj (fun x hx => invFunOn_mem hx)
        (continuousOn_id.congr fun x hx => invFunOn_eq hx)
    have hc' : ContinuousOn (fun p : K × X => (p.1, invFunOn i R p.2)) (univ ×ˢ (i '' R)) :=
      continuousOn_fst.prodMk (hc.comp continuousOn_snd fun p hp => hp.2)
    have h := hi.comp (hg.comp hc' fun p hp => ⟨mem_univ _, invFunOn_mem hp.2⟩)
      fun p hp => hm p.1 (invFunOn_mem hp.2)
    refine h.congr fun p hp => ?_
    conv_lhs => rw [← invFunOn_eq hp.2]
    exact implant_apply hinj (invFunOn_mem hp.2)
  have h₂ : ContinuousOn (fun p : K × X => implant i R (g p.1) p.2) (univ ×ˢ (i '' O)ᶜ) := by
    refine continuousOn_snd.congr fun p hp => ?_
    by_cases hx : p.2 ∈ i '' R
    · obtain ⟨y, hy, hyp⟩ := hx
      rw [← hyp, implant_apply hinj hy, hgO p.1 y hy fun hyO => hp.2 (hyp ▸ mem_image_of_mem i hyO)]
    · exact implant_of_notMem hx
  have hRO : i '' R ∪ (i '' O)ᶜ = univ :=
    eq_univ_of_forall fun x => (em (x ∈ i '' O)).imp (fun h => image_mono hOR h) id
  have hu : (univ : Set (K × X)) = univ ×ˢ (i '' R) ∪ univ ×ˢ (i '' O)ᶜ := by
    rw [← prod_union, hRO, univ_prod_univ]
  rw [← continuousOn_univ, hu]
  exact h₁.union_of_isClosed h₂ (isClosed_univ.prod (hR.image_of_continuousOn hi).isClosed)
    (isClosed_univ.prod hO.isClosed_compl)

end FurtherTheorems.GraphHQFT.Thickening

end
