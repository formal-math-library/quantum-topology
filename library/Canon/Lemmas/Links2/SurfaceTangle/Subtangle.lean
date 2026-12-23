/-
Unions of components of a tangle are tangles.
-/
import Canon.Lemmas.Skein.TangleUnstack
import Canon.Published2.SurfaceTangle

/-!
# Unions of components of a tangle

Every band of a tangle is connected, so it lies in one component of the tangle.  Therefore some of
the components of a tangle consist of some of its bands, and they form a tangle again.

## Main results

* `Published2.SurfaceTangle.isStatedTangle_inter`: the points of a tangle in a set that contains
  with a point its whole component form a tangle.
* `Published2.SurfaceTangle.isStatedTangle_components`: some components of a tangle form a tangle.
-/

open scoped Manifold ContDiff
open Set

namespace Published2.SurfaceTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {L : Type*}

/-- The part of a tangle in a set `A` is a tangle, if `A` contains every connected part of the
tangle that it meets. -/
theorem isStatedTangle_inter (T : SurfaceTangle I S L) {A : Set (S × ℝ)}
    (hA : ∀ C ⊆ T.1.1, IsPreconnected C → (C ∩ A).Nonempty → C ⊆ A) :
    Skein.IsStatedTangle I (endLocus I S) L (T.1.1 ∩ A) fun l => T.1.2 l ∩ A := by
  obtain ⟨n, m, c, a, σ, hpar, hB, he⟩ := T.2
  have hc : ∀ i s t, |t| ≤ 1 → (c i (s, t) ∈ A ↔ c i (0, 0) ∈ A) := by
    intro i s t ht
    have hC : c i '' (univ ×ˢ Icc (-1 : ℝ) 1) ⊆ T.1.1 := by
      rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      rw [hB]
      exact .inl ⟨i, s, t, abs_le.2 ht, rfl⟩
    have hpre : IsPreconnected (c i '' (univ ×ˢ Icc (-1 : ℝ) 1)) :=
      (isPreconnected_univ.prod isPreconnected_Icc).image _
        (hpar.1.1.1 i).continuous.continuousOn
    have m1 : c i (s, t) ∈ c i '' (univ ×ˢ Icc (-1 : ℝ) 1) :=
      ⟨(s, t), ⟨mem_univ _, abs_le.1 ht⟩, rfl⟩
    have m0 : c i (0, 0) ∈ c i '' (univ ×ˢ Icc (-1 : ℝ) 1) := ⟨(0, 0), ⟨mem_univ _, by simp⟩, rfl⟩
    exact ⟨fun h => hA _ hC hpre ⟨_, m1, h⟩ m0, fun h => hA _ hC hpre ⟨_, m0, h⟩ m1⟩
  have ha : ∀ j, ∀ p ∈ Skein.bandRect, (a j p ∈ A ↔ a j (0, 0) ∈ A) := by
    intro j p hp
    have hC : a j '' Skein.bandRect ⊆ T.1.1 := by
      rintro _ ⟨p, hp, rfl⟩
      rw [hB]
      exact .inr (mem_iUnion.2 ⟨j, p, hp, rfl⟩)
    have hpre : IsPreconnected (a j '' Skein.bandRect) :=
      (isPreconnected_Icc.prod isPreconnected_Icc).image _ (hpar.1.2.1 j).continuousOn
    have m0 : a j (0, 0) ∈ a j '' Skein.bandRect := ⟨(0, 0), ⟨by simp, by simp⟩, rfl⟩
    exact ⟨fun h => hA _ hC hpre ⟨_, ⟨p, hp, rfl⟩, h⟩ m0,
      fun h => hA _ hC hpre ⟨_, m0, h⟩ ⟨p, hp, rfl⟩⟩
  obtain ⟨k, e, hinj, hmem, hsurj⟩ := Skein.exists_enumeration_of_pred fun i => c i (0, 0) ∈ A
  obtain ⟨k', e', hinj', hmem', hsurj'⟩ := Skein.exists_enumeration_of_pred fun j => a j (0, 0) ∈ A
  refine ⟨k, k', fun i => c (e i), fun j => a (e' j), fun j => σ (e' j), hpar.reindex hinj hinj',
    ?_, ?_⟩
  · rw [hB]
    ext x
    constructor
    · rintro ⟨⟨i, s, t, ht, rfl⟩ | hx, hxA⟩
      · obtain ⟨l, rfl⟩ := hsurj i ((hc i s t ht).1 hxA)
        exact .inl ⟨l, s, t, ht, rfl⟩
      · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
        obtain ⟨l, rfl⟩ := hsurj' j ((ha j p hp).1 hxA)
        exact .inr (mem_iUnion.2 ⟨l, p, hp, rfl⟩)
    · rintro (⟨l, s, t, ht, rfl⟩ | hx)
      · exact ⟨.inl ⟨e l, s, t, ht, rfl⟩, (hc _ s t ht).2 (hmem l)⟩
      · obtain ⟨l, p, hp, rfl⟩ := mem_iUnion.1 hx
        exact ⟨.inr (mem_iUnion.2 ⟨e' l, p, hp, rfl⟩), (ha _ p hp).2 (hmem' l)⟩
  · funext l
    rw [he]
    have h0 : ∀ s ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), s) ∈ Skein.bandRect := fun s hs => ⟨by simp, hs⟩
    have h1 : ∀ s ∈ Icc (-1 : ℝ) 1, ((1 : ℝ), s) ∈ Skein.bandRect := fun s hs => ⟨by simp, hs⟩
    ext x
    constructor
    · rintro ⟨⟨j, s, hs, ⟨hσ, rfl⟩ | ⟨hσ, rfl⟩⟩, hxA⟩
      · obtain ⟨i, rfl⟩ := hsurj' j ((ha j _ (h0 s hs)).1 hxA)
        exact ⟨i, s, hs, .inl ⟨hσ, rfl⟩⟩
      · obtain ⟨i, rfl⟩ := hsurj' j ((ha j _ (h1 s hs)).1 hxA)
        exact ⟨i, s, hs, .inr ⟨hσ, rfl⟩⟩
    · rintro ⟨j, s, hs, ⟨hσ, rfl⟩ | ⟨hσ, rfl⟩⟩
      · exact ⟨⟨e' j, s, hs, .inl ⟨hσ, rfl⟩⟩, (ha _ _ (h0 s hs)).2 (hmem' j)⟩
      · exact ⟨⟨e' j, s, hs, .inr ⟨hσ, rfl⟩⟩, (ha _ _ (h1 s hs)).2 (hmem' j)⟩

/-- Some components of a tangle form a tangle, with the labels that their ends have. -/
theorem isStatedTangle_components (T : SurfaceTangle I S L) (K : Set (ConnectedComponents ↥T.1.1)) :
    Skein.IsStatedTangle I (endLocus I S) L (Subtype.val '' (ConnectedComponents.mk ⁻¹' K))
      fun l => T.1.2 l ∩ Subtype.val '' (ConnectedComponents.mk ⁻¹' K) := by
  have h := isStatedTangle_inter T (A := Subtype.val '' (ConnectedComponents.mk ⁻¹' K)) ?_
  · rwa [inter_eq_right.2 (Subtype.coe_image_subset _ _)] at h
  · rintro C hC hpre ⟨_, hx, x, hxK, rfl⟩ y hy
    refine ⟨⟨y, hC hy⟩, ?_, rfl⟩
    have hCpre : IsPreconnected ((↑) ⁻¹' C : Set ↥T.1.1) :=
      Topology.IsInducing.subtypeVal.isPreconnected_image.1
        (by rwa [Subtype.image_preimage_coe, inter_eq_right.2 hC])
    have := hCpre.subset_connectedComponent (x := x) hx (show (⟨y, hC hy⟩ : ↥T.1.1) ∈ _ from hy)
    rwa [mem_preimage, ConnectedComponents.coe_eq_coe'.2 this]

end Published2.SurfaceTangle
