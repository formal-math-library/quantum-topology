/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveFacet
import Canon.Lemmas.KTheory.Sections.SliceAlong

/-!
# The boundary from a facet and the classes from a subgroup

When the whole of a cut has no groups, the boundary is onto, so by naturality it carries the range
of a restriction at the closed part onto that at the open part.  For a space that embeds in the
alcove and is mapped into a space with a larger group, this gives that the boundary from a facet
to a face of the alcove carries the classes at the facet from a subgroup fixing the image of both
onto those at the face, and that restriction from the subgroup is injective at the face when it
is so at the facet.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMapAlong.map_range_boundary`: the general statement.
* `LieStrata.IsFactorFrame.map_imageFrom_cellBoundary`: facets and faces of the alcove.
* `LieStrata.IsFactorFrame.injective_pullK_face`: injectivity passes from facets to faces.
-/

open Function Set Topology Module LieAlgebra QuantumGroup Verlinde.AlcoveComplex KTheory
  KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator ZeroAtInfty

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G K X X' H P P' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  [TopologicalSpace X'] [MulAction K X'] [ContinuousSMul K X'] [T2Space X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction K P']
  {τ' : CompactOperatorBundle K X' H P'} {τ : CompactOperatorBundle G X H P} {φ : K →* G}
  {f : X' → X} {Fm : P' → P}

/-- **The boundary carries ranges onto ranges when the whole has no groups.** -/
theorem IsBundleMapAlong.map_range_boundary (hb : IsBundleMapAlong φ τ' τ f Fm)
    (hφ : Continuous φ) {O U C : SubMulAction G X} {O' U' C' : SubMulAction K X'}
    [LocallyCompactSpace U] [LocallyCompactSpace U'] (hc : IsCut O U C) (hc' : IsCut O' U' C')
    (h0 : ∀ i (x : τ.PartK U i), x = 0)
    (hU : MapsTo f U' U) (hUp : IsProperMap (hU.restrict f U' U))
    (hO : MapsTo f O' O) (hOp : IsProperMap (hO.restrict f O' O))
    (hC : MapsTo f C' C) (hCp : IsProperMap (hC.restrict f C' C)) (j : ℕ) :
    (hb.pullK hφ hC hCp (j + 1)).range.map (hc'.boundary j) = (hb.pullK hφ hO hOp j).range := by
  ext z
  simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, hb.pullK_boundary hφ hc hc' hU hO hC hUp hOp hCp j x⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨x, rfl⟩ := (hc.bijective_boundary_of_eq_zero (τ := τ) h0 j).2 w
    exact ⟨_, ⟨x, rfl⟩, (hb.pullK_boundary hφ hc hc' hU hO hC hUp hOp hCp j x).symm⟩

/-- **Injectivity passes to the open part when the whole has no groups**, if the boundary of the
pulled back cut is injective. -/
theorem IsBundleMapAlong.injective_pullK_of_boundary (hb : IsBundleMapAlong φ τ' τ f Fm)
    (hφ : Continuous φ) {O U C : SubMulAction G X} {O' U' C' : SubMulAction K X'}
    [LocallyCompactSpace U] [LocallyCompactSpace U'] (hc : IsCut O U C) (hc' : IsCut O' U' C')
    (h0 : ∀ i (x : τ.PartK U i), x = 0)
    (hU : MapsTo f U' U) (hUp : IsProperMap (hU.restrict f U' U))
    (hO : MapsTo f O' O) (hOp : IsProperMap (hO.restrict f O' O))
    (hC : MapsTo f C' C) (hCp : IsProperMap (hC.restrict f C' C)) (j : ℕ)
    (h' : Injective (hc'.boundary (τ := τ') j)) (hinj : Injective (hb.pullK hφ hC hCp (j + 1))) :
    Injective (hb.pullK hφ hO hOp j) :=
  (injective_iff_map_eq_zero _).2 fun w hw => by
    obtain ⟨x, rfl⟩ := (hc.bijective_boundary_of_eq_zero (τ := τ) h0 j).2 w
    rw [hb.pullK_boundary hφ hc hc' hU hO hC hUp hOp hCp j x] at hw
    rw [(injective_iff_map_eq_zero _).1 hinj x ((injective_iff_map_eq_zero _).1 h' _ hw), map_zero]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [ContinuousSMul G X] [T2Space X] [ContinuousSMul K X']
  [T2Space X'] in
/-- An embedding maps a part onto the fixed points of its image homeomorphically. -/
theorem isHomeomorph_restrict_fixedImage (hf : IsEmbedding f) {L : Subgroup G} {S : Set X'}
    (h : MapsTo f S (fixedImage f L S)) :
    IsHomeomorph (h.restrict f S (fixedImage f L S : Set X)) :=
  isHomeomorph_iff_isEmbedding_surjective.2
    ⟨hf.restrict h, fun ⟨_, ⟨y, hy, rfl⟩, _⟩ => ⟨⟨y, hy⟩, rfl⟩⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [ContinuousSMul G X] [T2Space X] [ContinuousSMul K X']
  [T2Space X'] in
/-- A cut of fixed points maps onto a cut of their image. -/
theorem IsCut.fixedImage (hf : IsEmbedding f) {L : Subgroup G} {O U C : SubMulAction K X'}
    (hc : IsCut O U C) (hU : ∀ x ∈ U, ∀ l : L, (l : G) • f x = f x) :
    IsCut (CompactOperatorBundle.fixedImage f L (O : Set X'))
      (CompactOperatorBundle.fixedImage f L (U : Set X'))
      (CompactOperatorBundle.fixedImage f L (C : Set X')) := by
  have hm : ∀ {S : Set X'}, S ⊆ U → MapsTo f S (CompactOperatorBundle.fixedImage f L S) :=
    fun hS => mapsTo_fixedImage fun x hx => hU x (hS hx)
  have hO := isHomeomorph_restrict_fixedImage hf (hm hc.left_subset)
  have hC := isHomeomorph_restrict_fixedImage hf (hm hc.right_subset)
  have hUh := isHomeomorph_restrict_fixedImage hf (hm (Subset.refl (U : Set X')))
  have hsub : ∀ {S : Set X'}, S ⊆ U → (CompactOperatorBundle.fixedImage f L S : Set X) ⊆
      CompactOperatorBundle.fixedImage f L (U : Set X') :=
    fun hS _ hx => ⟨image_mono hS hx.1, hx.2⟩
  refine ⟨hsub hc.left_subset, hsub hc.right_subset, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨y, hy, rfl⟩, hfix⟩
    exact (hc.cover hy).imp (fun h => ⟨⟨y, h, rfl⟩, hfix⟩) fun h => ⟨⟨y, h, rfl⟩, hfix⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨⟨y, hy, rfl⟩, -⟩ ⟨⟨y', hy', he⟩, -⟩
    exact Set.disjoint_left.1 hc.disjoint hy (hf.injective he ▸ hy')
  · rw [show Set.inclusion (hsub hc.left_subset) = hUh.homeomorph _ ∘ Set.inclusion hc.left_subset
      ∘ (hO.homeomorph _).symm from funext fun z => ?_]
    · exact (hUh.homeomorph _).isOpenEmbedding.comp
        (hc.isOpenEmbedding.comp (hO.homeomorph _).symm.isOpenEmbedding)
    · exact Subtype.ext (congrArg Subtype.val ((hO.homeomorph _).apply_symm_apply z).symm :)
  · rw [show Set.inclusion (hsub hc.right_subset) = hUh.homeomorph _ ∘ Set.inclusion hc.right_subset
      ∘ (hC.homeomorph _).symm from funext fun z => ?_]
    · exact (hUh.homeomorph _).isClosedEmbedding.comp
        (hc.isClosedEmbedding.comp (hC.homeomorph _).symm.isClosedEmbedding)
    · exact Subtype.ext (congrArg Subtype.val ((hC.homeomorph _).apply_symm_apply z).symm :)

end KTheory.CompactOperatorBundle

namespace LieStrata.IsFactorFrame

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {S : Submonoid (Matrix n n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (h : IsFactorFrame S φ C B θ)

include h

variable {G K X X' Hs P P' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  [TopologicalSpace X'] [MulAction K X'] [ContinuousSMul K X'] [T2Space X']
  [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs] [CompleteSpace Hs] [Nontrivial Hs]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction K P']
  {τ' : CompactOperatorBundle K X' Hs P'} {τ : CompactOperatorBundle G X Hs P} {ψ : K →* G}
  {g : X' → X} {Fm : P' → P} (hb : IsBundleMapAlong ψ τ' τ g Fm) (hψ : Continuous ψ)
  {f : X' → (Σ j, I j) → ℝ} (hinv : ∀ (k : K) x, f (k • x) = f x) (hf : IsEmbedding f)
  (hrange : h.toIsCompactFrame.alcoveSystem.alcove ⊆ range f) (hg : IsEmbedding g)
  (M : Subgroup G) [CompactSpace M] [T2Space M] [ContinuousSMul M X] (hM : ∀ k, ψ k ∈ M)

include hf hrange hg in
omit [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [ContinuousSMul K X']
  [T2Space X'] in
/-- The fixed points over a face with a facet are cut as the two are and have no groups. -/
private theorem exists_cut_fixedImage (τ : CompactOperatorBundle G X Hs P)
    {c : Finset (Σ j, Option (I j))} {i : Σ j, Option (I j)} (hi : i ∉ c) (hr : IsCell (insert i c))
    (hfix : ∀ x, f x ∈ h.cellSet c ∪ h.cellSet (insert i c) → ∀ m : M, (m : G) • g x = g x) :
    ∃ U : SubMulAction M X, LocallyCompactSpace U ∧
      IsCut (fixedImage g M (invariantPart f hinv (h.cellSet c) : Set X')) U
        (fixedImage g M (invariantPart f hinv (h.cellSet (insert i c)) : Set X')) ∧
      (∀ a (x : (τ.onSubgroup M).PartK U a), x = 0) ∧
      ∃ hU : MapsTo g (invariantPart f hinv (h.cellSet c) ⊔
          invariantPart f hinv (h.cellSet (insert i c)) : SubMulAction K X') U,
        IsProperMap (hU.restrict g _ _) := by
  set U' := invariantPart f hinv (h.cellSet c) ⊔ invariantPart f hinv (h.cellSet (insert i c))
    with hU'
  have := h.locallyCompactSpace_cell_facet hinv hf hrange hi hr
  have hfixU : ∀ x ∈ U', ∀ m : M, (m : G) • g x = g x := hfix
  have hUm : MapsTo g U' (fixedImage g M (U' : Set X')) := mapsTo_fixedImage hfixU
  have hUh := isHomeomorph_restrict_fixedImage hg hUm
  obtain ⟨m, e, he, hre, -⟩ := h.exists_halfSpaceCoord hinv hf hrange hi hr
  let u : fixedImage g M (U' : Set X') ≃ₜ U' := (hUh.homeomorph _).symm
  have : LocallyCompactSpace (fixedImage g M (U' : Set X')) :=
    u.isClosedEmbedding.locallyCompactSpace
  exact ⟨_, this, (h.isCut_cell_facet hinv hf hi hr).fixedImage hg hfixU,
    fun a x => suspended_eq_zero_of_halfSpace ((τ.onSubgroup M).restrict _) (c := e ∘ u)
      (fun l z => congrArg (e ∘ u) (Subtype.ext (z.2.2 l)))
      (he.isEmbedding.comp u.isEmbedding) (by rw [u.surjective.range_comp, hre]) x,
    hUm, (hUh.homeomorph _).isProperMap⟩

include hf hrange hg hM in
/-- **The boundary from a facet to a face carries the classes from a subgroup fixing both onto
those from it.** -/
theorem map_imageFrom_cellBoundary {c : Finset (Σ j, Option (I j))} {i : Σ j, Option (I j)}
    (hi : i ∉ c) (hr : IsCell (insert i c))
    (hfix : ∀ x, f x ∈ h.cellSet c ∪ h.cellSet (insert i c) → ∀ m : M, (m : G) • g x = g x)
    (j : ℕ) :
    (hb.imageFrom hψ M (invariantPart f hinv (h.cellSet (insert i c))) (j + 1)).map
        (τ'.cellBoundary (fun c => invariantPart f hinv (h.cellSet c)) j (insert i c) c) =
      hb.imageFrom hψ M (invariantPart f hinv (h.cellSet c)) j := by
  have hlc := h.locallyCompactSpace_cell_facet hinv hf hrange hi hr
  have hcut' := h.isCut_cell_facet hinv hf hi hr
  obtain ⟨U, _, hcut, hzero, hUm, hUp⟩ :=
    h.exists_cut_fixedImage hinv hf hrange hg M τ hi hr hfix
  have hOm := mapsTo_fixedImage (f := g) (L := M) fun x hx => hfix x (hcut'.left_subset hx)
  have hCm := mapsTo_fixedImage (f := g) (L := M) fun x hx => hfix x (hcut'.right_subset hx)
  have hCp := (isHomeomorph_restrict_fixedImage hg hCm).isClosedEmbedding.isProperMap
  have hOp := (isHomeomorph_restrict_fixedImage hg hOm).isClosedEmbedding.isProperMap
  rw [hb.imageFrom_eq hψ M hM hCm hCp, hb.imageFrom_eq hψ M hM hOm hOp,
    show τ'.cellBoundary (fun c => invariantPart f hinv (h.cellSet c)) j (insert i c) c =
      hcut'.boundary (τ := τ') j from dif_pos ⟨hcut', hlc⟩]
  exact (hb.codRestrict M hM).map_range_boundary (hψ.subtype_mk _) hcut hcut' hzero hUm
    hUp hOm _ hCm _ j

include hf hrange hg in
/-- **Restriction from a subgroup fixing a face and a facet is injective at the face when it is
so at the facet.** -/
theorem injective_pullK_face [T2Space K] {c : Finset (Σ j, Option (I j))} {i : Σ j, Option (I j)}
    (hi : i ∉ c) (hr : IsCell (insert i c))
    (hfix : ∀ x, f x ∈ h.cellSet c ∪ h.cellSet (insert i c) → ∀ m : M, (m : G) • g x = g x)
    (hC : MapsTo g (invariantPart f hinv (h.cellSet (insert i c)))
      (fixedImage g M (invariantPart f hinv (h.cellSet (insert i c)) : Set X')))
    (hCp : IsProperMap (hC.restrict g _ _))
    (hO : MapsTo g (invariantPart f hinv (h.cellSet c))
      (fixedImage g M (invariantPart f hinv (h.cellSet c) : Set X')))
    (hOp : IsProperMap (hO.restrict g _ _)) (j : ℕ)
    (hinj : Injective ((hb.codRestrict M hM).pullK (hψ.subtype_mk _) hC hCp (j + 1))) :
    Injective ((hb.codRestrict M hM).pullK (hψ.subtype_mk _) hO hOp j) := by
  have hlc := h.locallyCompactSpace_cell_facet hinv hf hrange hi hr
  have hcut' := h.isCut_cell_facet hinv hf hi hr
  obtain ⟨U, _, hcut, hzero, hUm, hUp⟩ :=
    h.exists_cut_fixedImage hinv hf hrange hg M τ hi hr hfix
  exact (hb.codRestrict M hM).injective_pullK_of_boundary (hψ.subtype_mk _) hcut hcut' hzero hUm
    hUp hO hOp hC hCp j (hcut'.bijective_boundary_of_eq_zero (τ := τ')
      (fun _ => h.cell_sup_facet_eq_zero hinv hf hrange τ' hi hr) j).1 hinj

end LieStrata.IsFactorFrame
