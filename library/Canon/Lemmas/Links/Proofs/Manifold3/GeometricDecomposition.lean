import Canon.Bridge.Proofs.JSJ.Convert
import Canon.Lemmas.Hyperbolic.IrreducibleQuotient
import Canon.Lemmas.Links.Proofs.Manifold3.SeifertFibred
import Canon.Lemmas.Manifold.HalfSpaceCollar
import Canon.Lemmas.Manifold3.BoundaryPlane
import Canon.Lemmas.Manifold3.GeometricPieces
import Canon.Lemmas.Manifold3.IrreducibleInterior
import Canon.Manifold3.GeometricDecomposition.Proofs.Existence
import Canon.Manifold3.GeometricDecomposition.Proofs.Uniqueness

/-!
# Geometric decompositions along tori in two versions

Both `Canon.IsGeometricDecomposition` and `Manifold3.IsGeometricDecomposition` ask for finitely many
disjoint two-sided incompressible tori whose complement consists of Seifert fibred and hyperbolic
pieces. In a compact orientable 3-manifold they agree. In general the second notion asks moreover
that the hyperbolic pieces have finite volume, unless the manifold is compact and some component of
its boundary is not a torus. So the two differ in non-compact manifolds, such as the closed
half-space.

If a compact orientable manifold is bounded by tori, or closed, then a hyperbolic piece is the
interior of a compact irreducible atoroidal manifold bounded by tori. By geometrisation this one is
Seifert fibred or has a complete hyperbolic structure of finite volume.

## Main results

* `Published.Links.GeometricDecomposition.isGeometricDecomposition_iff_of_compactSpace`: the
  agreement in compact orientable 3-manifolds.
* `Published.Links.GeometricDecomposition.isGeometricDecomposition_iff`: the comparison in all
  3-manifolds.
* `Published.Links.GeometricDecomposition.empty_halfSpace`: the closed half-space.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Published.Links.GeometricDecomposition

open Manifold3 NormalSurfaces.TorusUniqueness
open GeometricDecompositionReduction (IsGeometricFamily HasToralBoundary HasFiniteVolumeOff)

section Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanHalfSpace 3) N]

/-- Finitely many disjoint two-sided incompressible tori are the middles of disjoint bands. -/
theorem exists_topBandFamily {𝒯 : Set (Set N)} (hfin : 𝒯.Finite) (hdis : 𝒯.PairwiseDisjoint id)
    (htori : ∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle) ∧ IsTwoSided T ∧ IsIncompressible T) :
    ∃ S : TopBandFamily N, S.middle = ⋃₀ 𝒯 := by
  have : Finite 𝒯 := hfin.to_subtype
  obtain ⟨m, ⟨σ⟩⟩ := Finite.exists_equiv_fin 𝒯
  let T : Fin m → Set N := fun i => σ.symm i
  have hT : ∀ i, T i ∈ 𝒯 := fun i => (σ.symm i).2
  let φ : ∀ i, T i ≃ₜ Circle × Circle := fun i => (htori _ (hT i)).1.some
  have hc : ∀ i, IsCompact (T i) := fun i =>
    have := (φ i).symm.compactSpace
    isCompact_iff_compactSpace.2 this
  obtain ⟨W, hW, hWdis⟩ := Pairwise.exists_mem_filter_of_disjoint (l := fun i => 𝓝ˢ (T i))
    fun i j hij => (SeparatedNhds.of_isCompact_isCompact (hc i) (hc j)
      (hdis (hT i) (hT j) fun h => hij (σ.symm.injective (Subtype.ext h)))).disjoint_nhdsSet
  choose U hU hTU hUW using fun i => mem_nhdsSet_iff_exists.1 (hW i)
  choose d hd hdU hd0 using fun i => GeometricDecompositionSmoothing.exists_collar (φ i)
    (htori _ (hT i)).2.1 (hU i) (hTU i)
  refine ⟨⟨m, d, hd, fun i j hij => (hWdis hij).mono ?_ ?_, fun i => ?_, fun i => ?_⟩, ?_⟩
  · exact ((hdU i).trans inter_subset_left).trans (hUW i)
  · exact ((hdU j).trans inter_subset_left).trans (hUW j)
  · rw [TopManifold.other_manifoldInterior_eq_modelInterior]
    exact (hdU i).trans inter_subset_right
  · obtain ⟨-, h2, hinc⟩ := htori _ (hT i)
    rw [hd0]
    exact (hinc.toOther h2 (isConnected_iff_connectedSpace.2
      ((φ i).symm.surjective.connectedSpace (φ i).symm.continuous))).isPi1Injective
  · show ⋃₀ range (fun i => range fun k => d i (k, 0)) = _
    rw [funext hd0]
    refine congrArg _ (Subset.antisymm (range_subset_iff.2 hT) fun R hR => ⟨σ ⟨R, hR⟩, ?_⟩)
    exact congrArg Subtype.val (σ.symm_apply_apply _)

variable [SecondCountableTopology N] [CompactSpace N]

/-- A component of the complement of bands in a compact orientable manifold bounded by tori is
Seifert fibred or has finite volume, if its part off the boundary is hyperbolic. -/
theorem seifertFibration_or_volume_lt_top (hN : Canon.IsOrientableManifold 3 N)
    (hb : HasToralBoundary N) (S : TopBandFamily N) {x : N} (hx : x ∉ S.middle)
    (H : Hyperbolic.CompleteStructure
      ↥(connectedComponentIn S.middleᶜ x \ TopManifold.boundary 3 N)) :
    Nonempty (SeifertFibration ↥(connectedComponentIn S.middleᶜ x)) ∨
      ∃ H' : Hyperbolic.CompleteStructure
        ↥(connectedComponentIn S.middleᶜ x \ TopManifold.boundary 3 N), H'.volume < ⊤ := by
  obtain ⟨c, hc, h0, hcut, -, hint⟩ := S.exists_collar
  have hd : Disjoint (range c) (TopManifold.boundary 3 N) := by
    rw [TopManifold.boundary_eq_other_of_chartedSpace]
    exact disjoint_left.2 fun z hz hb => hb (hint hz)
  obtain ⟨y, hy, h, hmove⟩ := exists_homeomorph_component S.isCompact_middle hc h0 hx
  obtain ⟨e⟩ := GeometricDecompositionTransfer.nonempty_homeomorph_interior S.isCompact_middle hc
    S.manifoldInterior_middle hd hy h hmove
  have hdiff := GeometricDecompositionTransfer.nonempty_seifertFibration_diff S.isCompact_middle hc
    S.manifoldInterior_middle hd hy
  have hyS : y ∈ S.cut := hcut ▸ hy
  have hK : connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y = S.piece y := by
    rw [TopBandFamily.piece, ← hcut]
  have hKor := S.isOrientableManifold_piece hyS hN
  have : CompactSpace ↥(S.piece y) :=
    isCompact_iff_compactSpace.1 (S.isClosed_piece hyS).isCompact
  have : ConnectedSpace ↥(S.piece y) :=
    isConnected_iff_connectedSpace.1 ⟨⟨y, S.mem_piece hyS⟩, S.isPreconnected_piece y⟩
  have hKb := fun z hz => GeometricDecompositionTransfer.nonempty_torus_component_piece S hyS
    ⟨z, hz⟩ fun hzN => by
      rw [← TopManifold.boundary_eq_other_of_chartedSpace] at hzN ⊢
      exact hb _ hzN
  rw [hK] at e h hdiff
  have HK : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 ↥(S.piece y))ᶜ :=
    H.transport e.symm
  have hirr : Canon.IsIrreducible ↥(S.piece y) := by
    obtain ⟨_, _⟩ := exists_smoothStructure_halfSpace (.ofOther hKor.1)
    exact (isIrreducible_of_compl_boundary HK.isIrreducible).toOther (.ofOther hKor.1)
  have hg := GeometricDecompositionUniqueness.isGeomAtoroidal_of_isAtoroidal hKor hirr
    (isAtoroidal_of_isOrientableManifold hKor HK)
  rcases GeometricDecompositionExistence.seifertFibration_or_completeStructure_of_toral hKor hirr
    hKb hg with ⟨⟨F⟩⟩ | ⟨H', hH'⟩
  · exact .inl ⟨(hdiff F).some.map h.symm⟩
  · exact .inr ⟨H'.transport e, by rwa [H'.transport_volume]⟩

end Piece

variable {M : Type*} [TopologicalSpace M] {𝒯 : Set (Set M)}

/-- In a compact orientable manifold bounded by tori the hyperbolic pieces of a family of tori have
finite volume. -/
theorem hasFiniteVolumeOff [CompactSpace M] (hM : Canon.IsOrientableManifold 3 M)
    (hb : HasToralBoundary M) (h : IsGeometricFamily 𝒯) : HasFiniteVolumeOff (⋃₀ 𝒯) := by
  have := hM.1.t2Space
  have := hM.1.secondCountable
  have := SeifertFibred.small_of_secondCountableTopology M
  let e : M ≃ₜ Shrink.{0} M := Shrink.homeomorph M
  have hN := hM.of_homeomorph e
  have := hN.1.t2Space
  have := hN.1.secondCountable
  have := e.compactSpace
  obtain ⟨_, _⟩ := exists_smoothStructure_halfSpace (.ofOther hN.1)
  have hcl : ∀ f : Shrink.{0} M ≃ₜ M, IsClosed (range f) := fun f => by
    rw [f.range_coe]
    exact isClosed_univ
  have hbN : HasToralBoundary (Shrink.{0} M) :=
    hb.of_isOpenEmbedding e.symm.isOpenEmbedding (hcl e.symm)
  have h' := h.image e
  obtain ⟨S, hS⟩ := exists_topBandFamily h'.1 h'.2.1 h'.2.2.1
  have hpre : e.symm ⁻¹' ⋃₀ 𝒯 = S.middle := by
    rw [hS, ← image_sUnion, e.image_eq_preimage_symm]
  intro x hx hF
  obtain ⟨z, rfl⟩ := e.symm.surjective x
  refine GeometricDecompositionReduction.exists_volume_lt_top_of_preimage e.symm.isOpenEmbedding
    (hcl e.symm) hx ?_ hF
  rw [hpre]
  intro w hw hFw
  have hgw := h'.2.2.2 w (by rwa [← hS])
  rw [← hS] at hgw
  obtain ⟨H⟩ := hgw.resolve_left (not_nonempty_iff.2 hFw)
  exact (seifertFibration_or_volume_lt_top hN hbN S hw H).resolve_left (not_nonempty_iff.2 hFw)

/-- **Incompressible tori.** `Canon.IsIncompressibleTorus`, for injectivity on fundamental groups,
agrees with the two-sided tori that are `Manifold3.IsIncompressible`, for the loop condition. -/
theorem isIncompressibleTorus_iff (hM : TopManifold.IsTopologicalManifold 3 M) {T : Set M} :
    Canon.IsIncompressibleTorus T ↔
      Nonempty (T ≃ₜ Circle × Circle) ∧ IsTwoSided T ∧ IsIncompressible T := by
  refine ⟨fun h => ⟨h.nonempty_homeomorph, h.toManifold3 hM⟩, fun ⟨⟨e⟩, h2, h⟩ => ?_⟩
  have := e.symm.compactSpace
  have h1 := h.isTwoSided_and_isPi1Injective h2 <| isConnected_iff_connectedSpace.2
    (e.symm.surjective.connectedSpace e.symm.continuous)
  refine ⟨⟨e⟩, ?_, h1.1, h1.2⟩
  rw [← hM.compl_boundary_eq_other]
  refine disjoint_left.1 (h2.disjoint_boundary (isCompact_iff_compactSpace.2 this) fun x => ?_)
  obtain ⟨φ, hφ⟩ := TopManifold.exists_chart_circle_prod_circle (e x)
  exact ⟨e.toOpenPartialHomeomorph.trans φ, by simp [hφ]⟩

/-- The interior of an open subset `P` of a 3-manifold is the part of `P` off the boundary. -/
theorem nonempty_homeomorph_manifoldInterior (hM : TopManifold.IsTopologicalManifold 3 M)
    {P : Set M} (hP : IsOpen P) :
    Nonempty (↥(Canon.manifoldInterior 3 P) ≃ₜ ↥(P \ TopManifold.boundary 3 M)) := by
  have h : Canon.manifoldInterior 3 P = Subtype.val ⁻¹' (TopManifold.boundary 3 M)ᶜ := by
    have := hM.toOther.of_isOpenEmbedding hP.isOpenEmbedding_subtypeVal
    rw [← (TopManifold.IsTopologicalManifold.ofOther this).compl_boundary_eq_other,
      TopManifold.boundary_subtype_of_isOpen hP, preimage_compl]
  refine ⟨(Homeomorph.setCongr h).trans
    { toFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }⟩

/-- The interior of a piece is hyperbolic, or hyperbolic of finite volume, exactly when the part of
the piece off the boundary of the manifold has such a complete structure. -/
theorem isHyperbolicThreeManifold_piece_iff (hM : TopManifold.IsTopologicalManifold 3 M)
    (hfin : 𝒯.Finite) (htori : ∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle)) {P : Set M}
    (hP : P ∈ Canon.decompositionPieces 𝒯) :
    (Canon.IsHyperbolicThreeManifold (Canon.manifoldInterior 3 P) ↔
      Nonempty (Hyperbolic.CompleteStructure ↥(P \ TopManifold.boundary 3 M))) ∧
    (Canon.IsFiniteVolumeHyperbolicThreeManifold (Canon.manifoldInterior 3 P) ↔
      ∃ S : Hyperbolic.CompleteStructure ↥(P \ TopManifold.boundary 3 M), S.volume < ⊤) := by
  have := hM.t2Space
  have := hM.toOther.locallyPathConnectedSpace
  obtain ⟨e⟩ := nonempty_homeomorph_manifoldInterior hM
    (isOpen_of_mem_decompositionPieces hfin htori hP)
  refine ⟨Hyperbolic.isHyperbolicThreeManifold_iff.trans
    (Hyperbolic.nonempty_completeStructure_congr e), fun ⟨v, hv⟩ => ?_, fun ⟨S, hS⟩ => ?_⟩
  · obtain ⟨S, hS⟩ := Hyperbolic.CompleteStructure.exists_volume_eq_of_hasHyperbolicVolume hv
    exact ⟨S.transport e.symm, by
      rw [S.transport_volume, hS]
      exact ENNReal.ofReal_lt_top⟩
  · exact ⟨_, (S.transport e).hasHyperbolicVolume (by rwa [S.transport_volume])⟩

/-- The families of `Canon.IsGeometricDecomposition` are the finite families of disjoint two-sided
incompressible tori whose pieces are Seifert fibred or hyperbolic, of any volume. -/
theorem isGeometricFamily_iff (hM : TopManifold.IsTopologicalManifold 3 M) :
    Canon.IsGeometricDecomposition 𝒯 ↔ IsGeometricFamily 𝒯 := by
  constructor
  · intro h
    have htori := fun T hT => (isIncompressibleTorus_iff hM).1 (h.isIncompressibleTorus T hT)
    refine ⟨h.finite, h.pairwiseDisjoint, htori, fun x hx => ?_⟩
    have hP : connectedComponentIn (⋃₀ 𝒯)ᶜ x ∈ Canon.decompositionPieces 𝒯 := ⟨x, hx, rfl⟩
    exact (h.isSeifertFibred_or_isHyperbolic _ hP).imp
      SeifertFibred.nonempty_seifertFibration_iff.1
      (isHyperbolicThreeManifold_piece_iff hM h.finite (fun T hT => (htori T hT).1) hP).1.1
  · rintro ⟨hfin, hdis, htori, h⟩
    refine ⟨hfin, hdis, fun T hT => (isIncompressibleTorus_iff hM).2 (htori T hT), fun P hP => ?_⟩
    have hiff := (isHyperbolicThreeManifold_piece_iff hM hfin (fun T hT => (htori T hT).1) hP).1
    obtain ⟨x, hx, rfl⟩ := hP
    exact (h x hx).imp SeifertFibred.nonempty_seifertFibration_iff.2 hiff.2

/-- **Geometric decompositions of 3-manifolds.** `Manifold3.IsGeometricDecomposition` is
`Canon.IsGeometricDecomposition` with hyperbolic pieces of finite volume, no bound being put on the
volume when the manifold is compact and some component of its boundary is not a torus. -/
theorem isGeometricDecomposition_iff (hM : TopManifold.IsTopologicalManifold 3 M) :
    IsGeometricDecomposition 𝒯 ↔ Canon.IsGeometricDecomposition 𝒯 ∧
      ((CompactSpace M → Canon.HasToroidalBoundary M) → ∀ P ∈ Canon.decompositionPieces 𝒯,
        ¬ Canon.IsSeifertFibred P →
          Canon.IsFiniteVolumeHyperbolicThreeManifold (Canon.manifoldInterior 3 P)) := by
  have htoral : Canon.HasToroidalBoundary M ↔ HasToralBoundary M := by
    rw [HasToralBoundary, hM.boundary_eq_other]
    exact ⟨fun h => h.2, fun h => ⟨hM.toOther, h⟩⟩
  have hnot : (CompactSpace M → HasToralBoundary M) ↔ ¬ (CompactSpace M ∧
      ∃ y ∈ TopManifold.boundary 3 M,
        IsEmpty (↥(connectedComponentIn (TopManifold.boundary 3 M) y) ≃ₜ Circle × Circle)) := by
    simp [HasToralBoundary]
  rw [isGeometricFamily_iff hM, htoral, hnot]
  constructor
  · intro h
    refine ⟨⟨h.1, h.2.1, h.2.2.1, fun x hx => (h.2.2.2 x hx).imp_right fun ⟨S, _⟩ => ⟨S⟩⟩,
      fun hb P hP hF => ?_⟩
    refine (isHyperbolicThreeManifold_piece_iff hM h.1 (fun T hT => (h.2.2.1 T hT).1) hP).2.2 ?_
    obtain ⟨x, hx, rfl⟩ := hP
    obtain ⟨S, hS⟩ := (h.2.2.2 x hx).resolve_left
      (mt SeifertFibred.nonempty_seifertFibration_iff.2 hF)
    exact ⟨S, hS.resolve_right hb⟩
  · rintro ⟨h, hv⟩
    refine ⟨h.1, h.2.1, h.2.2.1, fun x hx => or_iff_not_imp_left.2 fun hF => ?_⟩
    obtain ⟨S⟩ := (h.2.2.2 x hx).resolve_left hF
    by_cases hb : CompactSpace M ∧ ∃ y ∈ TopManifold.boundary 3 M,
        IsEmpty (↥(connectedComponentIn (TopManifold.boundary 3 M) y) ≃ₜ Circle × Circle)
    · exact ⟨S, .inr hb⟩
    · have hP : connectedComponentIn (⋃₀ 𝒯)ᶜ x ∈ Canon.decompositionPieces 𝒯 := ⟨x, hx, rfl⟩
      obtain ⟨S', hS'⟩ := (isHyperbolicThreeManifold_piece_iff hM h.1
        (fun T hT => (h.2.2.1 T hT).1) hP).2.1
        (hv hb _ hP (mt SeifertFibred.nonempty_seifertFibration_iff.1 hF))
      exact ⟨S', .inl hS'⟩

/-- **Geometric decompositions of compact manifolds.** In a compact orientable 3-manifold, with
boundary or without, `Manifold3.IsGeometricDecomposition` agrees with
`Canon.IsGeometricDecomposition`. -/
theorem isGeometricDecomposition_iff_of_compactSpace [CompactSpace M]
    (hM : Canon.IsOrientableManifold 3 M) :
    IsGeometricDecomposition 𝒯 ↔ Canon.IsGeometricDecomposition 𝒯 := by
  have hM' := TopManifold.IsTopologicalManifold.ofOther hM.1
  refine (isGeometricDecomposition_iff hM').trans (and_iff_left_of_imp fun h hb P hP hF => ?_)
  have h' := (isGeometricFamily_iff hM').1 h
  have hb' : HasToralBoundary M := by
    rw [HasToralBoundary, hM'.boundary_eq_other]
    exact (hb inferInstance).2
  refine (isHyperbolicThreeManifold_piece_iff hM' h'.1 (fun T hT => (h'.2.2.1 T hT).1) hP).2.2 ?_
  obtain ⟨x, hx, rfl⟩ := hP
  exact hasFiniteVolumeOff hM hb' h' x hx
    (not_nonempty_iff.1 (mt SeifertFibred.nonempty_seifertFibration_iff.2 hF))

/-- A complete hyperbolic structure on a simply connected space has infinite volume. -/
theorem volume_eq_top [SimplyConnectedSpace M] (S : Hyperbolic.CompleteStructure M) :
    S.volume = ⊤ := by
  let p := Hyperbolic.UpperHalfSpace.mk 0 1 one_pos
  have := (S.proj_isQuotientCoveringMap.fundamentalGroupEquiv ⟨p, rfl⟩).symm.toEquiv.subsingleton
  have h : Subsingleton S.Γ := MulOpposite.opEquiv.subsingleton
  refine top_unique (Hyperbolic.UpperHalfSpace.volume_univ.ge.trans ?_)
  exact le_iSup₂_of_le univ ⟨MeasurableSet.univ, fun g hg hg1 =>
    absurd (congrArg Subtype.val (h.elim ⟨g, hg⟩ 1)) hg1⟩ le_rfl

/-- **The two notions differ in non-compact manifolds.** The closed half-space has a hyperbolic
interior, of infinite volume, and no Seifert fibration. So the family without tori is a geometric
decomposition in the sense of `Canon.IsGeometricDecomposition` only. -/
theorem empty_halfSpace :
    Canon.IsGeometricDecomposition (∅ : Set (Set (EuclideanHalfSpace 3))) ∧
      ¬ IsGeometricDecomposition (∅ : Set (Set (EuclideanHalfSpace 3))) := by
  let X := EuclideanHalfSpace 3
  have : SecondCountableTopology X := (𝓡∂ 3).secondCountableTopology
  let e : Hyperbolic.UpperHalfSpace ≃ₜ ↥((univ : Set X) \ TopManifold.boundary 3 X) :=
    Hyperbolic.UpperHalfSpace.isOpenEmbedding_toHalfSpace.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (by
        rw [Hyperbolic.UpperHalfSpace.range_toHalfSpace_eq_compl_boundary, compl_eq_univ_sdiff]))
  have huniv : ∀ x : X, connectedComponentIn (⋃₀ (∅ : Set (Set X)))ᶜ x = univ := fun x => by
    rw [sUnion_empty, compl_empty, connectedComponentIn_univ,
      PreconnectedSpace.connectedComponent_eq_univ]
  constructor
  · refine (isGeometricFamily_iff TopManifold.IsTopologicalManifold.of_chartedSpace).2
      ⟨finite_empty, pairwiseDisjoint_empty, fun T hT => hT.elim, fun x _ => .inr ?_⟩
    rw [huniv]
    exact (Hyperbolic.nonempty_completeStructure_congr e).1
      nonempty_completeStructure_upperHalfSpace
  · intro h
    have h0 := h.2.2.2 0 (by simp)
    rw [huniv] at h0
    rcases h0 with ⟨⟨F⟩⟩ | ⟨S, hS | ⟨hc, -⟩⟩
    · obtain ⟨e₀⟩ := nonempty_homeomorph_boundary_halfSpace
      exact (isEmpty_seifertFibration_of_homeomorph_boundary e₀).false
        (F.map (Homeomorph.Set.univ _))
    · have := e.symm.contractibleSpace
      exact hS.ne (volume_eq_top S)
    · exact Manifold.HalfSpaceCollar.not_compactSpace hc

end Published.Links.GeometricDecomposition
