import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Duality.Oriented.CompactExtension
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.Homology.Avoiding
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.Homology.Betti

/-!
# Squares under a surgery on a loop

Classes of degree two of the two sides of an exchange of a loop for a sphere which agree on the
common complement have the same square: a relative lift is supported in a compact set of the
complement, where the exchange preserves the orientation.  So a surgery on a loop seen by the
first cohomology keeps negative definiteness.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.IsLoopExchange.isCupSquare_of_map_eq`: the
  squares agree.
* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.IsLoopExchange.exists_map_eq`: a class of
  `X'` comes from one of `X`.
* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.IsLoopExchange.isNegativeDefinite`: negative
  definiteness is kept. -/

open Set Function Topology AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology
  TopologicalSpace

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] [T2Space X] [CompactSpace X] {X' : Type} [TopologicalSpace X']
  [ChartedSpace (EuclideanHalfSpace 4) X'] [IsManifold (𝓡∂ 4) ∞ X'] [T2Space X'] [CompactSpace X']
  {oX : Manifold.Orientation (𝓡∂ 4) X} {oX' : Manifold.Orientation (𝓡∂ 4) X'}
  {T : LoopModel → X} {F : BeltModel → X'} {h : X → X'}

/-- **Classes which agree on the common complement have the same square.** -/
theorem IsLoopExchange.isCupSquare_of_map_eq (e : IsLoopExchange oX oX' T F h)
    {a : singularCohomologyB ℚ X ℚ 1}
    (ha : singularCohomologyB.map ℚ ℚ 1 e.loopTube.coreMap a ≠ 0)
    {c : relativeCohomology ℚ X ℚ (∅ : Set X) 2} {c' : relativeCohomology ℚ X' ℚ (∅ : Set X') 2}
    (hc : singularCohomologyB.map ℚ ℚ 2 (subsetInclusion (loopCore T)ᶜ)
        (relativeCohomology.forget ℚ X ℚ ∅ 2 c) =
      singularCohomologyB.map ℚ ℚ 2 (e.map _ subset_rfl)
        (relativeCohomology.forget ℚ X' ℚ ∅ 2 c'))
    {q : ℚ} (hq : IsCupSquare oX c q) : IsCupSquare oX' c' q := by
  obtain ⟨z, φ₀, hz, hφ₀, rfl⟩ := hq
  obtain ⟨φ, K, hK, hKL, hKi, hφK, hφ⟩ := e.loopTube.exists_supported_off_core φ₀
  set ι := e.map _ (subset_refl (loopCore T)ᶜ)
  let j := subsetInclusion (loopCore T)ᶜ
  have hι : IsOpenEmbedding ι := e.isOpenEmbedding_map
  set K' : Set ↥(loopCore T)ᶜ := Subtype.val ⁻¹' K
  have hK' : IsCompact K' := IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
    (hKL.trans Subtype.range_coe.ge)
  -- the representative carried across
  obtain ⟨φ', hφ'K, hφ'd, η, hηK, hη⟩ := exists_isVanishingOn_compl_image_extension hι hK'
    (φ' := singularCochainMap ℚ ℚ 2 j φ.1) (IsVanishingOn.singularCochainMap ℚ j hφK)
    (by rw [← singularCochainMap_singularCoboundary,
      show singularCoboundary ℚ X ℚ 2 φ.1 = 0 from φ.2.2, map_zero])
  have hi' : ∀ y ∈ ι '' K', (𝓡∂ 4).IsInteriorPoint y := fun y ⟨x, hx, hxy⟩ =>
    hxy ▸ (e.isInteriorPoint_iff x.2).1 (hKi _ hx)
  obtain ⟨z', hz'⟩ := Manifold.exists_isFundamentalCycle_halfSpace oX'
  have hmem : φ' ∈ relativeCocycles ℚ X' ℚ ((𝓡∂ 4).boundary X') 2 :=
    ⟨mem_relativeCochains_iff_isVanishingOn.2 (hφ'K.mono fun y hy hy' =>
      disjoint_left.1 (𝓡∂ 4).disjoint_interior_boundary (hi' y hy') hy), hφ'd⟩
  refine ⟨z', ⟨φ', hmem⟩, hz', ?_, ?_⟩
  · refine relativeCohomology.forget_injective_of_eq_empty ℚ ℚ rfl 2
      ((e.bijective_map_two ha).1 ?_)
    rw [← hc, ← hφ₀, ← hφ, forget_map_id_empty, forget_map_id_empty]
    exact singularCohomologyB.mk_eq_mk_iff.2 (mem_singularCoboundaries_succ_iff.2
      ⟨η, eq_sub_iff_add_eq'.2 hη.symm⟩)
  -- the piece on which both squares are computed
  let W : Opens X := ⟨(loopCore T)ᶜ ∩ ((𝓡∂ 4).boundary X)ᶜ,
    e.loopTube.isClosed_core.isOpen_compl.inter
      (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 4) (M := X) (n := ∞) (by simp)).isOpen_compl⟩
  have hWi : ∀ y : W, (𝓡∂ 4).IsInteriorPoint (y : X) := fun y =>
    ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint _).resolve_right y.2.2
  let κ₀ : C(W, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let w : C(W, ↥(loopCore T)ᶜ) := inclusionMap inter_subset_left
  let κ : C(W, X') := ι.comp w
  have hKW : K ⊆ (W : Set X) := fun x hx => ⟨hKL hx, fun hb =>
    disjoint_left.1 (𝓡∂ 4).disjoint_interior_boundary (hKi x hx) hb⟩
  set KW : Set W := κ₀ ⁻¹' K
  have hKWc : IsCompact KW := IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
    (hKW.trans Subtype.range_coe.ge)
  have hO := Manifold.isOrientation_isLocalCycleAt (oX.restrictOpens W)
    (n := 4) (by simp) (by norm_num) fun y =>
      ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 (hWi y)
  obtain ⟨zK, hzK⟩ := exists_isOrientedFundamentalChain hO hKWc
  have hd₀ : ∀ y : W, MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : W → X) y :=
    fun y => (contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero y
  have hL₀ := cupValue_eq_pullback (oM := oX) κ₀ Subtype.val_injective hWi hWi hd₀
    (fun y => oX.restrictOpens_preserves W y) hKWc hzK hz (φ := φ.1) φ.2.2
    (by rwa [show κ₀ '' KW = K from image_preimage_eq_of_subset (hKW.trans Subtype.range_coe.ge)])
  have hκd : ∀ y : W, MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) κ y := fun y =>
    ((e.isLocalDiffeomorphAt y y.2.1).contMDiffAt.mdifferentiableAt (by simp)).comp y (hd₀ y)
  have hKW' : w '' KW = K' := by
    refine Subset.antisymm (image_subset_iff.2 fun y hy => hy) fun x hx => ⟨⟨x, hKW hx⟩, hx, rfl⟩
  have hL := cupValue_eq_pullback (oM := oX') κ
    (fun y y' hyy => Subtype.ext (e.injOn y.2.1 y'.2.1 hyy)) hWi
    (fun y => (e.isInteriorPoint_iff y.2.1).1 (hWi y)) hκd
    (fun y => Manifold.Orientation.PreservesAt.comp (g := h) (f := (Subtype.val : W → X))
      (e.preservesAt y y.2.1) (oX.restrictOpens_preserves W y)
      ((e.isLocalDiffeomorphAt y y.2.1).contMDiffAt.mdifferentiableAt (by simp)) (hd₀ y))
    hKWc hzK hz' (φ := φ') hφ'd
    (by rw [show κ '' KW = ι '' K' by rw [← hKW', image_image]; rfl]; exact hφ'K)
  rw [cupValue_eq_of_mk_eq hz hz hφ.symm, hL₀, hL]
  -- the two pull-backs differ by a coboundary supported in the compact set
  have hp : singularCochainMap ℚ ℚ 2 κ₀ φ.1 ∈ relativeCocycles ℚ W ℚ KWᶜ 2 :=
    ⟨mem_relativeCochains_iff_isVanishingOn.2 (IsVanishingOn.singularCochainMap ℚ κ₀ hφK), by
      refine mem_singularCocycles_iff.2 ?_
      rw [← singularCochainMap_singularCoboundary,
        show singularCoboundary ℚ X ℚ 2 φ.1 = 0 from φ.2.2, map_zero]⟩
  have hη' : singularCochainMap ℚ ℚ 1 w η ∈ relativeCochains ℚ W ℚ KWᶜ 1 :=
    mem_relativeCochains_iff_isVanishingOn.2 (IsVanishingOn.singularCochainMap ℚ w hηK)
  have heq : singularCochainMap ℚ ℚ 2 κ φ' = singularCochainMap ℚ ℚ 2 κ₀ φ.1 +
      singularCoboundary ℚ W ℚ 1 (singularCochainMap ℚ ℚ 1 w η) := by
    rw [← singularCochainMap_singularCoboundary, show κ = ι.comp w from rfl,
      singularCochainMap_comp,
      LinearMap.comp_apply, hη, map_add]
    rfl
  have hp' : singularCochainMap ℚ ℚ 2 κ φ' ∈ relativeCocycles ℚ W ℚ KWᶜ 2 := by
    rw [heq]
    exact Submodule.add_mem _ hp ⟨mem_relativeCochains_iff_isVanishingOn.2
      ((mem_relativeCochains_iff_isVanishingOn.1 hη').singularCoboundary ℚ),
      singularCoboundary_sq_apply ℚ W ℚ 1 _⟩
  have hclass : (Submodule.Quotient.mk ⟨_, hp⟩ : relativeCohomology ℚ W ℚ KWᶜ 2) =
      Submodule.Quotient.mk ⟨_, hp'⟩ := by
    refine ((relativeCohomology.mk_eq_mk_iff _ _).2 ?_).symm
    show singularCochainMap ℚ ℚ 2 κ φ' - singularCochainMap ℚ ℚ 2 κ₀ φ.1 ∈ _
    rw [heq, add_sub_cancel_left]
    exact mem_relativeCoboundaries_succ_iff.2 ⟨_, hη', rfl⟩
  exact congrArg (relativeCohomology.evalChain ℚ ℚ zK hzK.1)
    (show relativeCupProduct (LinearMap.mul ℚ ℚ) (Submodule.Quotient.mk ⟨_, hp⟩)
        (Submodule.Quotient.mk ⟨_, hp⟩) =
      relativeCupProduct (LinearMap.mul ℚ ℚ) (Submodule.Quotient.mk ⟨_, hp'⟩)
        (Submodule.Quotient.mk ⟨_, hp'⟩ : relativeCohomology ℚ W ℚ KWᶜ 2) by rw [hclass])

omit [CompactSpace X'] in
/-- For each class of `X'` there is a class of `X` with the same restriction to the common
complement, and it is zero only for the zero class. -/
theorem IsLoopExchange.exists_map_eq (e : IsLoopExchange oX oX' T F h)
    [Subsingleton (singularCohomologyB ℚ ↥((𝓡∂ 4).boundary X) ℚ 1)]
    {a : singularCohomologyB ℚ X ℚ 1}
    (ha : singularCohomologyB.map ℚ ℚ 1 e.loopTube.coreMap a ≠ 0)
    (γ' : singularCohomologyB ℚ X' ℚ 2) :
    ∃ γ : singularCohomologyB ℚ X ℚ 2,
      singularCohomologyB.map ℚ ℚ 2 (subsetInclusion (loopCore T)ᶜ) γ =
        singularCohomologyB.map ℚ ℚ 2 (e.map _ subset_rfl) γ' ∧ (γ = 0 → γ' = 0) := by
  obtain ⟨γ, hγ⟩ := (e.loopTube.bijective_map_compl_two ha).2
    (singularCohomologyB.map ℚ ℚ 2 (e.map _ subset_rfl) γ')
  refine ⟨γ, hγ, fun h0 => (e.bijective_map_two ha).1 ?_⟩
  rw [map_zero, ← hγ, h0, map_zero]

/-- **A surgery on a loop seen by the first cohomology keeps negative definiteness.** -/
theorem IsLoopExchange.isNegativeDefinite (e : IsLoopExchange oX oX' T F h)
    [Subsingleton (singularCohomologyB ℚ ↥((𝓡∂ 4).boundary X) ℚ 1)]
    (hb : IsRelativeRestrictionBijective ℚ X ℚ ((𝓡∂ 4).boundary X) 2)
    (hb' : IsRelativeRestrictionBijective ℚ X' ℚ ((𝓡∂ 4).boundary X') 2)
    {a : singularCohomologyB ℚ X ℚ 1}
    (ha : singularCohomologyB.map ℚ ℚ 1 e.loopTube.coreMap a ≠ 0)
    (hX : IsNegativeDefinite oX) : IsNegativeDefinite oX' := by
  refine ⟨Manifold.exists_isFundamentalCycle_halfSpace oX', fun d' hd' q hq => ?_⟩
  obtain ⟨γ, hγ, hγ0⟩ := e.exists_map_eq ha
    (relativeCohomology.forget ℚ X' ℚ ((𝓡∂ 4).boundary X') 2 d')
  obtain ⟨d, hd⟩ := hb.2 γ
  have hd0 : d ≠ 0 := fun h0 => hd' (hb'.1 ((hγ0 (by rw [← hd, h0, map_zero])).trans
    (map_zero _).symm))
  obtain ⟨⟨z, hz⟩, hneg⟩ := hX
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ d
  have hsq : IsCupSquare oX (relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id X) (mapsTo_empty _ _)
      (Submodule.Quotient.mk φ)) _ := ⟨z, φ, hz, rfl, rfl⟩
  rw [hq.unique hb' (e.isCupSquare_of_map_eq ha (by
    rw [forget_map_id_empty, forget_map_id_empty, ← hγ, ← hd]) hsq)]
  exact hneg _ hd0 _ hsq

end FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery
