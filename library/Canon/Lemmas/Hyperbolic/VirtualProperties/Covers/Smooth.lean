/-
Finite coverings of smooth closed hyperbolic 3-manifolds.
-/
import Canon.Lemmas.Hyperbolic.ClosedHyperbolicManifold
import Canon.Lemmas.Hyperbolic.VirtualProperties.Covers.Subcover
import Canon.Lemmas.Manifold.OrientationCover.Smooth
import Canon.Manifold.Orientation

/-!
# Smooth and orientable finite coverings of closed hyperbolic 3-manifolds

## Main results

* `Hyperbolic.CompleteStructure.boundarylessManifold`: a compact space with a complete structure
  has no boundary in any atlas with values in the half-space.
* `Hyperbolic.CompleteStructure.exists_smooth_covering`: a subgroup of finite index of the
  fundamental group gives a finite covering by a smooth manifold, the projection being a local
  diffeomorphism.
* `Hyperbolic.CompleteStructure.exists_orientable_covering`: after a further passage to a
  subgroup of finite index the covering manifold is orientable.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace Hyperbolic.CompleteStructure

variable {X : Type*} [TopologicalSpace X]

/-- A compact space with a complete hyperbolic structure has empty boundary for every atlas with
values in the closed half-space. -/
theorem boundarylessManifold (S : CompleteStructure X) [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] : BoundarylessManifold (𝓡∂ 3) X :=
  have := S.t2Space_and_secondCountableTopology.1
  TopManifold.isClosedManifold_iff_boundarylessManifold.1 S.manifoldStructure.isClosedManifold

/-- A connected space with a complete hyperbolic structure has isomorphic fundamental groups at
any two points, each being the group of the structure. -/
theorem nonempty_mulEquiv_fundamentalGroup_basePoints (S : CompleteStructure X) (x y : X) :
    Nonempty (FundamentalGroup X x ≃* FundamentalGroup X y) :=
  ⟨(S.nonempty_mulEquiv_fundamentalGroup x).some.trans
    (S.nonempty_mulEquiv_fundamentalGroup y).some.symm⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]

/-- **Smooth finite coverings.** For a smooth closed hyperbolic 3-manifold every subgroup of
finite index of the fundamental group is the fundamental group of a smooth closed hyperbolic
manifold covering it with finitely many sheets by a local diffeomorphism. -/
theorem exists_smooth_covering (S : CompleteStructure M) (x : M)
    (H : Subgroup (FundamentalGroup M x)) [H.FiniteIndex] :
    ∃ (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanHalfSpace 3) M')
      (_ : IsManifold (𝓡∂ 3) ∞ M') (p : M' → M) (S' : CompleteStructure M') (x' : M'),
      ConnectedSpace M' ∧ CompactSpace M' ∧ BoundarylessManifold (𝓡∂ 3) M' ∧ IsCoveringMap p ∧
        Function.Surjective p ∧ (∀ y, (p ⁻¹' {y}).Finite) ∧
        IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ p ∧ p x' = x ∧ S'.Γ ≤ S.Γ ∧
        (S'.Γ.subgroupOf S.Γ).FiniteIndex ∧ Nonempty (H ≃* FundamentalGroup M' x') := by
  obtain ⟨M', _, p, S', x', hconn, hcomp, hp, hsurj, hfin, hx, hle, hind, he⟩ :=
    S.exists_covering_of_finiteIndex x H
  let _ : ChartedSpace (EuclideanHalfSpace 3) M' := hp.isLocalHomeomorph.pullbackChartedSpace
  exact ⟨M', inferInstance, hp.isLocalHomeomorph.pullbackChartedSpace,
    hp.isLocalHomeomorph.isManifold_pullbackChartedSpace _ _, p, S', x', hconn, hcomp,
    S'.boundarylessManifold, hp, hsurj, hfin,
    hp.isLocalHomeomorph.isLocalDiffeomorph_pullbackChartedSpace _ _, hx, hle, hind, he⟩

/-- **Orientable finite coverings.** For a smooth closed hyperbolic 3-manifold and a subgroup of
finite index of its fundamental group, some subgroup of finite index contained in it is the
fundamental group of an orientable smooth closed hyperbolic manifold covering it with finitely
many sheets by a local diffeomorphism. -/
theorem exists_orientable_covering (S : CompleteStructure M) (x : M)
    (H : Subgroup (FundamentalGroup M x)) [H.FiniteIndex] :
    ∃ (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanHalfSpace 3) M')
      (_ : IsManifold (𝓡∂ 3) ∞ M') (p : M' → M) (_ : CompleteStructure M') (x' : M')
      (K : Subgroup (FundamentalGroup M x)),
      ConnectedSpace M' ∧ CompactSpace M' ∧ BoundarylessManifold (𝓡∂ 3) M' ∧ IsCoveringMap p ∧
        Function.Surjective p ∧ (∀ y, (p ⁻¹' {y}).Finite) ∧
        IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ p ∧ Manifold.IsOrientableB (𝓡∂ 3) M' ∧
        K ≤ H ∧ K.FiniteIndex ∧ Nonempty (K ≃* FundamentalGroup M' x') := by
  obtain ⟨M₁, _, _, _, p₁, S₁, x₁, hconn, hcomp, hbl, hp, hsurj, hfin, hloc, hx, -, -, ⟨e⟩⟩ :=
    S.exists_smooth_covering x H
  by_cases hor : Manifold.IsOrientableB (𝓡∂ 3) M₁
  · exact ⟨M₁, inferInstance, inferInstance, inferInstance, p₁, S₁, x₁, H, hconn, hcomp, hbl, hp,
      hsurj, hfin, hloc, hor, le_rfl, inferInstance, ⟨e⟩⟩
  let N := Manifold.TwistedIBundle.Cover (𝓡∂ 3) M₁
  let q : N → M₁ := Manifold.TwistedIBundle.Cover.proj
  have hq : IsCoveringMap q := Manifold.TwistedIBundle.Cover.isCoveringMap_proj
  have hqd : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ q :=
    Manifold.TwistedIBundle.Cover.isLocalDiffeomorph_proj
  have hqs : Function.Surjective q := Manifold.TwistedIBundle.Cover.surjective_proj
  have hqf : ∀ y, (q ⁻¹' {y}).Finite := fun y => by
    obtain ⟨ξ, rfl⟩ := hqs y
    refine (Set.toFinite {ξ, Manifold.TwistedIBundle.Cover.deck ξ}).subset fun η hη => ?_
    rcases Manifold.TwistedIBundle.Cover.eq_or_eq_deck_of_proj_eq hη with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hNc : ConnectedSpace N :=
    Manifold.TwistedIBundle.Cover.connectedSpace_of_not_isOrientableB hor
  have hNk : CompactSpace N := by
    refine ⟨?_⟩
    simpa using Manifold.TwistedIBundle.Cover.isCompact_preimage_proj (I := 𝓡∂ 3) (S := M₁)
      isCompact_univ
  obtain ⟨S₂, hle, -, hind⟩ := S₁.exists_completeStructure_of_isCoveringMap hq
  have hind := hind hqf
  have := S.t2Space_and_secondCountableTopology.1
  have := S₂.t2Space_and_secondCountableTopology.1
  obtain ⟨y, hy⟩ := hqs x₁
  -- the subgroup that corresponds to the covering by the double cover
  obtain ⟨e₁⟩ := S₁.nonempty_mulEquiv_fundamentalGroup x₁
  obtain ⟨e₂⟩ := S₂.nonempty_mulEquiv_fundamentalGroup y
  let f : H →* S₁.Γ := (e.trans e₁ : H ≃* S₁.Γ)
  have hf : Function.Bijective f := (e.trans e₁).bijective
  let K₀ : Subgroup H := (S₂.Γ.subgroupOf S₁.Γ).comap f
  have hK₀ : K₀.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, Subgroup.index_comap_of_surjective _ hf.2]
    exact hind.index_ne_zero
  refine ⟨N, inferInstance, inferInstance, inferInstance, p₁ ∘ q, S₂, y, K₀.map H.subtype, hNc,
    hNk, S₂.boundarylessManifold, ?_, hsurj.comp hqs, fun z => ?_, fun z => ?_,
    ⟨Manifold.TwistedIBundle.Cover.orientation⟩, Subgroup.map_subtype_le K₀, ?_, ?_⟩
  · exact isLocalHomeomorph_iff_isCoveringMap.1
      (hp.isLocalHomeomorph.comp hq.isLocalHomeomorph)
  · rw [preimage_comp, ← biUnion_preimage_singleton]
    exact (hfin z).biUnion fun w _ => hqf w
  · exact (hqd z).comp (𝓡∂ 3) (P := M) (hloc (q z))
  · rw [Subgroup.finiteIndex_iff, Subgroup.index_map_subtype]
    exact mul_ne_zero hK₀.index_ne_zero Subgroup.FiniteIndex.index_ne_zero
  · have hmap : K₀.map f = S₂.Γ.subgroupOf S₁.Γ := Subgroup.map_comap_eq_self_of_surjective hf.2 _
    exact ⟨((K₀.equivMapOfInjective _ Subtype.val_injective).symm.trans
      (K₀.equivMapOfInjective f hf.1)).trans
        (((MulEquiv.subgroupCongr hmap).trans (Subgroup.subgroupOfEquivOfLe hle)).trans e₂.symm)⟩

end Hyperbolic.CompleteStructure
