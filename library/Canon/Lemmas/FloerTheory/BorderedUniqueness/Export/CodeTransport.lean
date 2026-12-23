/-
Codes of bordered diagrams pushed along an embedding of their surface.
-/
import Canon.BorderedFloer.BorderedDiagram
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Bordered codes along an embedding

An embedding of a surface carries a code to one of the image.  The loops may be parametrised
afresh, as long as they run into the extra point along the old ones from the same side.

## Main results

* `FloerTheory.BorderedUniqueness.isBorderedCodeAt_embedding`: the code of the image.
* `FloerTheory.BorderedUniqueness.isNiceBorderedDiagram_embedding`: niceness of the image.
-/

open scoped Topology Real
open Set Filter HeegaardFloer BorderedFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {E : X → M}

/-- The image of a component is the component of the image. -/
theorem image_connectedComponentIn_embedding (hE : Topology.IsEmbedding E) (U : Set X) (x : X) :
    E '' connectedComponentIn U x = connectedComponentIn (E '' U) (E x) := by
  by_cases hx : x ∈ U
  swap
  · rw [connectedComponentIn_eq_empty hx,
      connectedComponentIn_eq_empty (mt hE.injective.mem_set_image.1 hx), image_empty]
  refine (hE.continuous.continuousOn.image_connectedComponentIn_subset hx).antisymm ?_
  set K := connectedComponentIn (E '' U) (E x)
  have hK : K ⊆ E '' U := connectedComponentIn_subset _ _
  have himage : E '' (E ⁻¹' K) = K :=
    image_preimage_eq_of_subset (hK.trans (image_subset_range _ _))
  intro y hy
  rw [← himage] at hy
  refine image_mono ?_ hy
  refine IsPreconnected.subset_connectedComponentIn ?_
    (mem_connectedComponentIn (mem_image_of_mem E hx))
    fun v hv => hE.injective.mem_set_image.1 (hK hv)
  rw [← hE.isInducing.isPreconnected_image, himage]
  exact isPreconnected_connectedComponentIn

variable (hE : Topology.IsEmbedding E) {S : Set M} (hS : range E = S)

/-- A chart of the whole space carried to its image. -/
def embeddingChart (c : OpenPartialHomeomorph (univ : Set X) ℂ) : OpenPartialHomeomorph S ℂ :=
  ((Homeomorph.Set.univ X).trans (hE.toHomeomorph.trans (Homeomorph.setCongr hS))).symm
    |>.transOpenPartialHomeomorph c

/-- The inverse of the chart carried along. -/
theorem coe_embeddingChart_symm (c : OpenPartialHomeomorph (univ : Set X) ℂ) (z : ℂ) :
    ((embeddingChart hE hS c).symm z : M) = E (c.symm z : X) :=
  rfl

/-- The chart carried along has the same target. -/
theorem embeddingChart_target (c : OpenPartialHomeomorph (univ : Set X) ℂ) :
    (embeddingChart hE hS c).target = c.target := by
  simp [embeddingChart]

/-- Its corners are the images of the corners. -/
theorem cornerSet_embeddingChart (c : OpenPartialHomeomorph (univ : Set X) ℂ) (j : ZMod 4) :
    cornerSet (embeddingChart hE hS c) j = E '' cornerSet c j := by
  simp only [cornerSet, image_image, coe_embeddingChart_symm]

include hE hS in
/-- The regions of the image are the images of the regions. -/
theorem region_embedding (T : Set X) (y : X) :
    region S (E '' T) (E y) = E '' region univ T y := by
  rw [region, region, image_connectedComponentIn_embedding hE, image_sdiff hE.injective,
    image_univ, hS]

variable {g m : ℕ} {a : Fin g → Circle → X} {b : Fin (g + 1) → Circle → X}
  {l : Fin 2 → Circle → X} {a' : Fin g → Circle → M} {b' : Fin (g + 1) → Circle → M}
  {l' : Fin 2 → Circle → M} (ha : ∀ i, range (a' i) = E '' range (a i))
  (hb : ∀ j, range (b' j) = E '' range (b j)) (hl : ∀ s, range (l' s) = E '' range (l s))

omit [TopologicalSpace X] [TopologicalSpace M] in
include ha hl in
private theorem lower_eq :
    (⋃ i, range (a' i)) ∪ (⋃ s, range (l' s)) =
      E '' ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) := by
  simp only [ha, hl, image_union, image_iUnion]

omit [TopologicalSpace X] [TopologicalSpace M] in
include hb in
private theorem upper_eq : (⋃ j, range (b' j)) = E '' ⋃ j, range (b j) := by
  simp only [hb, image_iUnion]

variable (hone : l' 0 1 = E (l 0 1))
  (hgerm : ∀ s, ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ t' ∈ Ioo 0 ε,
    l' s (Circle.exp (2 * π * -t)) = E (l s (Circle.exp (2 * π * -t'))))

include hE hS ha hb hl hone hgerm

/-- **The code of the image.** -/
theorem isBorderedCodeAt_embedding {p₀ : Fin m}
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
    {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → X}
    {c : Fin m → OpenPartialHomeomorph (univ : Set X) ℂ} {w : X}
    (h : IsBorderedCodeAt univ a b l p₀ edge low up P pt c w) :
    IsBorderedCodeAt S a' b' l' p₀ edge low up P (E ∘ pt)
      (fun p => embeddingChart hE hS (c p)) (E w) := by
  obtain ⟨⟨hinj, h0, h0B, hiff⟩, hlu, hc, ⟨ε, hε, hray⟩, hcoh, hedge, hw, hP⟩ := h
  have hA := lower_eq ha hl
  have hB := upper_eq hb
  simp only [IsBorderedCodeAt, hA, hB, ← image_union, region_embedding hE hS,
    cornerSet_embeddingChart]
  refine ⟨⟨hE.injective.comp hinj, (congrArg E h0).trans hone.symm,
      mt hE.injective.mem_set_image.1 h0B, fun y => ?_⟩,
    fun p hp => ?_, fun p => ?_, ?_, fun p q => ?_, fun d => ?_,
    image_mono hw, fun d => (hP d).trans (image_subset_image_iff hE.injective).symm⟩
  · rw [hone, range_comp, ← image_inter hE.injective]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ((hiff x).1 hx).imp (congrArg E) (mem_image_of_mem E)
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact mem_image_of_mem E ((hiff _).2 (.inl rfl))
      · exact mem_image_of_mem E ((hiff _).2 (.inr hx))
  · obtain ⟨⟨u, hu⟩, v, hv⟩ := hlu p hp
    refine ⟨?_, (hb (up p)).ge ⟨_, ⟨v, rfl⟩, congrArg E hv⟩⟩
    rcases hlp : low p with i | s <;> rw [hlp] at hu
    · exact (ha i).ge ⟨_, ⟨u, rfl⟩, congrArg E hu⟩
    · exact (hl s).ge ⟨_, ⟨u, rfl⟩, congrArg E hu⟩
  · obtain ⟨ht, h0', hz⟩ := hc p
    refine ⟨(embeddingChart_target hE hS _).trans ht, by
      rw [coe_embeddingChart_symm, h0', Function.comp_apply], fun z hzb => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hz z hzb
    split_ifs at h1 h2 ⊢ with hpp <;>
      simp only [coe_embeddingChart_symm, hl, hE.injective.mem_set_image] <;>
      exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((hgerm 0 ε hε).and (hgerm 1 ε hε))
    refine ⟨δ, hδ, fun t ht => ?_⟩
    obtain ⟨⟨t₀, ht₀, he₀⟩, t₁, ht₁, he₁⟩ := hsub ht
    obtain ⟨r, hr, hr'⟩ := (hray t₀ ht₀).1
    obtain ⟨r', hrr, hr''⟩ := (hray t₁ ht₁).2
    exact ⟨⟨r, hr, he₀.trans (congrArg E hr')⟩, r', hrr, he₁.trans (congrArg E hr'')⟩
  · obtain ⟨k, hk, hkS, hkc⟩ := hcoh p q
    refine ⟨fun t z => E (k t z), hE.continuous.comp_continuousOn hk, fun t ht =>
      ⟨hE.injective.comp_injOn (hkS t ht).1, fun z _ => hS.le (mem_range_self _)⟩,
      fun z hz => ⟨congrArg E (hkc z hz).1, congrArg E (hkc z hz).2⟩⟩
  · obtain ⟨h1, h2, k, hk, hk0, hk1, hint, ⟨ε₀, hε₀, hs⟩, ⟨ε₁, hε₁, he⟩, hcor⟩ := hedge d
    refine ⟨h1, h2, fun t s => E (k t s), hE.continuous.comp_continuousOn hk, congrArg E hk0,
      congrArg E hk1, fun t ht => ⟨mem_image_of_mem E (hint t ht).1, fun hp => (hint t ht).2 ?_⟩,
      ⟨ε₀, hε₀, fun t ht => ?_⟩, ⟨ε₁, hε₁, fun t ht => ?_⟩, fun s hs' => ?_⟩
    · obtain ⟨q, hq⟩ := hp
      exact ⟨q, hE.injective hq⟩
    · obtain ⟨r, hr, hr'⟩ := hs t ht
      exact ⟨r, hr, congrArg E hr'⟩
    · obtain ⟨r, hr, hr'⟩ := he t ht
      exact ⟨r, hr, congrArg E hr'⟩
    · obtain ⟨g0, g1, g2⟩ := hcor s hs'
      refine ⟨mem_image_of_mem E g0, mem_image_of_mem E g1, fun t ht => ?_⟩
      exact ⟨hS.le (mem_range_self _), mt hE.injective.mem_set_image.1 (g2 t ht).2⟩

/-- **A nice diagram on the image.** -/
theorem isNiceBorderedDiagram_embedding (h : IsNiceBorderedDiagram univ a b l) :
    IsNiceBorderedDiagram S a' b' l' := by
  obtain ⟨m, p₀, edge, low, up, P, pt, c, w, hcode, hdisc, hsmall⟩ := h
  refine ⟨m, p₀, edge, low, up, P, _, _, _,
    isBorderedCodeAt_embedding hE hS ha hb hl hone hgerm hcode, ?_, hsmall⟩
  rw [lower_eq ha hl, upper_eq hb, ← image_union]
  rintro y hy hyw
  obtain ⟨y, rfl⟩ := hS.ge hy.1
  rw [region_embedding hE hS, hE.injective.mem_set_image] at hyw
  obtain ⟨⟨e⟩, d, hd⟩ := hdisc y ⟨mem_univ y, mt hE.injective.mem_set_image.2 hy.2⟩ hyw
  refine ⟨⟨(Homeomorph.setCongr (region_embedding hE hS _ y)).trans ?_⟩, d, ?_⟩
  · exact ((hE.homeomorphImage _).symm).trans e
  · rw [cornerSet_embeddingChart, region_embedding hE hS]
    exact image_mono hd

end FloerTheory.BorderedUniqueness

end
