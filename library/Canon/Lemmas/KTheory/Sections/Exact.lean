/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Extension
import Canon.Lemmas.KTheory.Sections.Surjective

/-!
# The extension of a closed invariant subspace

For complementary open and closed invariant parts of a locally compact Hausdorff base, the
sections over the open part, over the whole base and over the closed part form an extension of
Banach algebras with actions.  A map of twistings over a homeomorphism of the bases gives an
isomorphism of equivariant `K_0`.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMap.isExtension`: the extension of two maps of twistings.
* `KTheory.CompactOperatorBundle.isExtension_restrict`: the extension of a closed invariant subset.
* `KTheory.CompactOperatorBundle.IsBundleMap.k0EquivOfHomeomorph`: invariance under
  homeomorphisms.
-/

open Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X X' H P P' : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
  {τ' : CompactOperatorBundle G X' H P'} {τ : CompactOperatorBundle G X H P}
  {f : X' → X} {F : P' → P}

/-- Extension by zero is continuous. -/
theorem IsBundleMap.continuous_extend (hb : IsBundleMap τ' τ f F) [T2Space X]
    (hf : IsOpenEmbedding f) : Continuous (hb.extend hf) :=
  AddMonoidHomClass.continuous_of_bound (hb.extend hf) 1 fun s => by
    rw [one_mul, hb.norm_extend hf s]

variable [IsTopologicalGroup G] [CompactSpace G]

/-- **The sections over an open invariant part, the whole base and the closed complement form an
extension.** -/
theorem IsBundleMap.isExtension {X₀ P₀ : Type*} [TopologicalSpace X₀] [MulAction G X₀]
    [ContinuousSMul G X₀] [TopologicalSpace P₀] [MulAction G P₀]
    {τ₀ : CompactOperatorBundle G X₀ H P₀} {i : X₀ → X} {I : P₀ → P}
    (hb : IsBundleMap τ' τ f F) (hj : IsBundleMap τ₀ τ i I) [T2Space X] [LocallyCompactSpace X]
    (hf : IsClosedEmbedding f) (hi : IsOpenEmbedding i)
    (hc : IsCompl (Set.range i) (Set.range f)) :
    AlgAction.IsExtension τ₀.sectionsAction τ.sectionsAction τ'.sectionsAction
      (hj.extend hi) (hb.pullback hf.isProperMap) where
  left_equivariant := hj.isEquivariant_extend hi
  right_equivariant := hb.isEquivariant_pullback hf.isProperMap
  injective := hj.extend_injective hi
  continuous_left := hj.continuous_extend hi
  continuous_right := hb.continuous_pullback hf.isProperMap
  surjective := hb.surjective_pullback hf
  exact s := ⟨hb.exists_extend_eq_of_pullback_eq_zero hj hf.isProperMap hi
      hc.sup_eq_top s,
    fun ⟨t, ht⟩ => ht ▸ hb.pullback_extend hj hf.isProperMap hi hc.disjoint t⟩

/-- **The extension of a closed invariant subset of the base.** -/
theorem isExtension_restrict [T2Space X] [LocallyCompactSpace X] (τ : CompactOperatorBundle G X H P)
    {S T : SubMulAction G X} (hT : IsClosed (T : Set X)) (hc : IsCompl (S : Set X) T) :
    AlgAction.IsExtension (τ.restrict S).sectionsAction τ.sectionsAction
      (τ.restrict T).sectionsAction
      ((τ.isBundleMap_restrict S).extend
        (IsOpen.isOpenEmbedding_subtypeVal (hc.eq_compl ▸ hT.isOpen_compl)))
      ((τ.isBundleMap_restrict T).pullback
        (IsClosed.isClosedEmbedding_subtypeVal hT).isProperMap) :=
  (τ.isBundleMap_restrict T).isExtension (τ.isBundleMap_restrict S)
    (IsClosed.isClosedEmbedding_subtypeVal hT) _
    (by rwa [Subtype.range_coe, Subtype.range_coe])

/-- A map of twistings over a homeomorphism gives an isomorphism of equivariant `K_0`. -/
def IsBundleMap.k0EquivOfHomeomorph [T2Space X] {e : X' ≃ₜ X} (hb : IsBundleMap τ' τ e F) :
    τ.sectionsAction.k0 ≃+ τ'.sectionsAction.k0 :=
  AlgAction.k0Equiv (hb.pullback e.isProperMap) (hb.extend e.isOpenEmbedding)
    (hb.isEquivariant_pullback e.isProperMap) (hb.isEquivariant_extend e.isOpenEmbedding)
    (fun s => Sections.ext fun q => by
      obtain ⟨p, rfl⟩ : q ∈ Set.range F := by simp [hb.range_eq]
      rw [hb.extend_apply_map, hb.pullback_apply])
    fun s => Sections.ext fun p => by rw [hb.pullback_apply, hb.extend_apply_map]

end KTheory.CompactOperatorBundle
