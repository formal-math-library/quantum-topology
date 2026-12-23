/-
Curves on a surface that is pushed off its rim.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ForkStates

/-!
# Curves on a surface that is pushed off its rim

Curves which follow the collar near the rim are carried along when the surface is pushed off it.

* `FurtherTheorems.GraphLikeBasis.JoinsApart.image`: curves under an embedding.
* `FurtherTheorems.GraphLikeBasis.IsRimPush.image_inter_of_isVertical`: the curves of the pushed part.
* `FurtherTheorems.GraphLikeBasis.IsRimPush.image_connectedComponentIn`: their pieces.
-/

open Set Function Topology BordismB

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {K A : Set X}

/-- A map that is continuous and injective on a compact set maps the components of its subsets onto
those of their images. -/
theorem image_connectedComponentIn_of_isCompact (hK : IsCompact K) {g : X → Y}
    (hg : ContinuousOn g K) (hi : InjOn g K) (hA : A ⊆ K) {x : X} (hx : x ∈ A) :
    g '' connectedComponentIn A x = connectedComponentIn (g '' A) (g x) := by
  refine ((hg.mono hA).image_connectedComponentIn_subset hx).antisymm fun y hy => ?_
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hc : IsClosedEmbedding (K.domRestrict g) :=
    hg.domRestrict.isClosedEmbedding (injOn_iff_injective.1 hi)
  have h1 := isPreconnected_connectedComponentIn.preimage_of_isClosedMap hc.injective
    hc.isClosedMap (s := connectedComponentIn (g '' A) (g x))
    (by rw [range_domRestrict]; exact (connectedComponentIn_subset _ _).trans (image_mono hA))
  obtain ⟨a, ha, rfl⟩ := connectedComponentIn_subset _ _ hy
  refine ⟨a, (h1.image _ continuous_subtype_val.continuousOn).subset_connectedComponentIn
    ⟨⟨x, hA hx⟩, mem_connectedComponentIn (mem_image_of_mem g hx), rfl⟩ ?_
      ⟨⟨a, hA ha⟩, hy, rfl⟩, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (hi.mem_image_iff hA z.2).1 (connectedComponentIn_subset _ _ hz)

/-- Curves that join points of different sets do so in the image under an embedding. -/
theorem JoinsApart.image {ι : Type*} {S : ι → Set X} (h : JoinsApart A S) (hK : IsCompact K)
    {g : X → Y} (hg : ContinuousOn g K) (hi : InjOn g K) (hA : A ⊆ K) (hS : ∀ i, S i ⊆ K) :
    JoinsApart (g '' A) fun i => g '' S i := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, j, hij, p, hp, q, hq, hpq⟩ := h x hx
  refine ⟨i, j, hij, _, mem_image_of_mem g hp, _, mem_image_of_mem g hq, ?_⟩
  rw [← image_connectedComponentIn_of_isCompact hK hg hi hA hx, ← image_iUnion,
    ← hi.image_inter ((connectedComponentIn_subset _ _).trans hA) (iUnion_subset hS), hpq,
    image_pair]

variable {F : Type*} [TopologicalSpace F] {S E : ExtendedSurface} {H : ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ} {ρ : F → ℝ} {ε δ : ℝ} {β : ℝ → ℝ} {f : F → F} {C : Set F}

namespace IsRimPush

/-- The new rim is in the moved part. -/
theorem depth_lt (hp : IsRimPush H κ ρ ε δ β f) : δ < ε :=
  hp.zero ▸ (hp.depth_mem ⟨le_rfl, not_le.1 fun h => hp.pos.ne'
    (hp.zero.symm.trans (hp.eq_self 0 h))⟩).2

/-- **Curves which follow the collar keep their shape** when the surface is pushed off its rim. -/
theorem image_inter_of_isVertical (hp : IsRimPush H κ ρ ε δ β f) (hC : IsVertical H κ ε C)
    {Z : Set F} (hZ : ∀ x ∈ Z, 0 ≤ ρ x) : f '' (C ∩ Z) = C ∩ f '' Z := by
  have key : ∀ x ∈ Z, f x ∈ C ↔ x ∈ C := fun x hx => by
    by_cases h : ∀ y ∈ levelZero H κ, ∀ r ∈ Ico 0 ε, shadow H κ r y ≠ x
    · rw [hp.apply_eq_self x (hZ x hx) h]
    · push Not at h
      obtain ⟨y, hy, r, hr, rfl⟩ := h
      have h1 := hp.depth_mem hr
      rw [hp.apply_shadow y hy r hr, hC y hy _ ⟨hp.pos.le.trans h1.1, h1.2⟩, hC y hy r hr]
  ext x
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(key x hx.2).2 hx.1, mem_image_of_mem f hx.2⟩
  · rintro ⟨hx, x, hxZ, rfl⟩
    exact ⟨x, ⟨(key x hxZ).1 hx, hxZ⟩, rfl⟩

/-- The push carries the pieces of curves which follow the collar onto such pieces. -/
theorem image_connectedComponentIn [T2Space F] (hp : IsRimPush H κ ρ ε δ β f)
    (hC : IsVertical H κ ε C) {Z : Set F} (hZ : ∀ x ∈ Z, 0 ≤ ρ x) (hZc : IsCompact Z) {x : F}
    (hx : x ∈ C ∩ Z) :
    f '' connectedComponentIn (C ∩ Z) x = connectedComponentIn (C ∩ f '' Z) (f x) := by
  rw [← hp.image_inter_of_isVertical hC hZ]
  exact image_connectedComponentIn_of_isCompact hZc (hp.continuousOn.mono hZ) (hp.injOn.mono hZ)
    inter_subset_right hx

end IsRimPush

end FurtherTheorems.GraphLikeBasis
