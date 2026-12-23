/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PointRestrict
import Canon.Lemmas.KTheory.Sections.CellDecomposition
import Canon.Lemmas.KTheory.Sections.HalfSpace

/-!
# Cells carried along an embedding

An embedding that carries two cells onto two cells carries the cut between them onto one, and a
map of twistings over it carries the boundary between them to the boundary between their images.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMap.cellBoundary_pushK`: the boundaries.
-/

open Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X X' H P P' : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace X'] [MulAction G X']

/-- A part that an embedding maps onto another is mapped into it homeomorphically. -/
theorem isOpenEmbedding_restrict_image {f : X' → X} (hf : IsEmbedding f) {S' : SubMulAction G X'}
    {S : SubMulAction G X} (hS : f '' (S' : Set X') = S) :
    ∃ h : Set.MapsTo f S' S, IsOpenEmbedding (h.restrict f S' S) ∧
      Function.Surjective (h.restrict f S' S) := by
  have h : Set.MapsTo f S' S := fun x hx => hS.subset ⟨x, hx, rfl⟩
  have hs : Function.Surjective (h.restrict f S' S) := fun y =>
    let ⟨x, hx, hxy⟩ := hS.superset y.2
    ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hi : IsEmbedding (h.restrict f S' S) := (hf.comp .subtypeVal).codRestrict _ _
  exact ⟨h, ⟨hi, by rw [hs.range_eq]; exact isOpen_univ⟩, hs⟩

/-- An embedding carries a cut onto a cut. -/
theorem IsCut.of_image {f : X' → X} (hf : IsEmbedding f) {O' C' : SubMulAction G X'}
    {O C : SubMulAction G X} (hO : f '' (O' : Set X') = O) (hC : f '' (C' : Set X') = C)
    (hc : IsCut O' (O' ⊔ C') C') : IsCut O (O ⊔ C) C := by
  obtain ⟨V, hV, hVO⟩ := isOpen_induced_iff.1 hc.isOpenEmbedding.isOpen_range
  obtain ⟨W, hW, rfl⟩ := hf.isInducing.isOpen_iff.1 hV
  have hmem : ∀ x (hx : x ∈ O' ⊔ C'), f x ∈ W ↔ x ∈ O' := fun x hx => by
    refine (Set.ext_iff.1 hVO ⟨x, hx⟩).trans ⟨?_, fun h => ⟨⟨x, h⟩, rfl⟩⟩
    rintro ⟨z, hz⟩
    have h1 : z.1 = x := congrArg Subtype.val hz
    exact h1 ▸ z.2
  refine isCut_of_isOpen hW (Set.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩)
    (Set.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩)
  · obtain ⟨x, hx, rfl⟩ := hO.superset hy
    exact ⟨Or.inl hy, (hmem x (Or.inl hx)).2 hx⟩
  · refine hy.1.resolve_right fun h => ?_
    obtain ⟨x, hx, rfl⟩ := hC.superset h
    exact Set.disjoint_left.1 hc.disjoint ((hmem x (Or.inr hx)).1 hy.2) hx
  · obtain ⟨x, hx, rfl⟩ := hC.superset hy
    exact ⟨Or.inr hy, fun h => Set.disjoint_left.1 hc.disjoint ((hmem x (Or.inr hx)).1 h) hx⟩
  · refine hy.1.resolve_left fun h => hy.2 ?_
    obtain ⟨x, hx, rfl⟩ := hO.superset h
    exact (hmem x (Or.inl hx)).2 hx

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X]
  [ContinuousSMul G X'] [T2Space X] [T2Space X'] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P] [TopologicalSpace P']
  [MulAction G P'] {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle G X' H P'}
  {f : X' → X} {F : P' → P} {ι : Type*} {C' : Finset ι → SubMulAction G X'}
  {C : Finset ι → SubMulAction G X}

/-- **A map over an embedding carries the boundary between cells to that between their
images.** -/
theorem IsBundleMap.cellBoundary_pushK (hb : IsBundleMap τ' τ f F) (hf : IsEmbedding f)
    {r c : Finset ι} (hr : f '' (C' r : Set X') = C r) (hc : f '' (C' c : Set X') = C c)
    (hcut : IsCut (C' c) (C' c ⊔ C' r) (C' r)) [LocallyCompactSpace ↥(C' c ⊔ C' r)]
    (hmr : Set.MapsTo f (C' r) (C r)) (hor : IsOpenEmbedding (hmr.restrict f (C' r) (C r)))
    (hmc : Set.MapsTo f (C' c) (C c)) (hoc : IsOpenEmbedding (hmc.restrict f (C' c) (C c)))
    (j : ℕ) (x : τ'.PartK (C' r) (j + 1)) :
    τ.cellBoundary C j r c (hb.pushK hmr hor (j + 1) x) =
      hb.pushK hmc hoc j (τ'.cellBoundary C' j r c x) := by
  have hU : f '' ((C' c ⊔ C' r : SubMulAction G X') : Set X') =
      ((C c ⊔ C r : SubMulAction G X) : Set X) := by
    show f '' ((C' c : Set X') ∪ C' r) = (C c : Set X) ∪ C r
    rw [Set.image_union, hc, hr]
  obtain ⟨hmU, hoU, hsU⟩ := isOpenEmbedding_restrict_image hf hU
  have hsurj : ∀ {S' : SubMulAction G X'} {S : SubMulAction G X} (h : Set.MapsTo f S' S),
      f '' (S' : Set X') = S → Function.Surjective (h.restrict f S' S) := fun _ hS y =>
    let ⟨x, hx, hxy⟩ := hS.superset y.2
    ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let e := hoU.isEmbedding.toHomeomorphOfSurjective hsU
  have : LocallyCompactSpace ↥(C c ⊔ C r) := e.symm.isClosedEmbedding.locallyCompactSpace
  have hpU : IsProperMap (hmU.restrict f _ _) := e.isProperMap
  have hpr : IsProperMap (hmr.restrict f _ _) :=
    (hor.isEmbedding.toHomeomorphOfSurjective (hsurj hmr hr)).isProperMap
  have hpc : IsProperMap (hmc.restrict f _ _) :=
    (hoc.isEmbedding.toHomeomorphOfSurjective (hsurj hmc hc)).isProperMap
  rw [cellBoundary_eq _ hcut, cellBoundary_eq _ (IsCut.of_image hf hc hr hcut)]
  refine (hb.bijective_pullK hmc hoc (hsurj hmc hc) hpc j).injective ?_
  rw [hb.pullK_pushK hmc hoc hpc, ← hb.pullK_isBundleMapAlong_id hmc hpc j,
    hb.isBundleMapAlong_id.pullK_boundary continuous_id (IsCut.of_image hf hc hr hcut) hcut
      hmU hmc hmr hpU hpc hpr j]
  exact congrArg (hcut.boundary j) ((hb.pullK_isBundleMapAlong_id hmr hpr (j + 1) _).trans
    (hb.pullK_pushK hmr hor hpr (j + 1) x))

end KTheory.CompactOperatorBundle
