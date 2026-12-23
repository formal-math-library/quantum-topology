/-
Torus decompositions of closed three-manifolds that contain an incompressible torus.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold.OrientableHalfSpace
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Assembly
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Family
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.ToralPiece

/-!
# Closed manifolds with an incompressible torus

A closed orientable irreducible three-manifold that contains an incompressible torus has a torus
decomposition with at least one torus.  If the empty family is a decomposition as well, then the
manifold is Seifert fibred.

## Main results

* `UniversalPairing.exists_isTorusDecomposition_nonempty`: a decomposition with few tori, not none.
* `UniversalPairing.nonempty_seifertFibration_of_empty`: no tori.
-/

open Set Topology
open Manifold3 (IsTorusDecomposition SeifertFibration IsAtoroidal)
open NormalSurfaces NormalSurfaces.TorusUniqueness
open scoped Manifold ContDiff

namespace UniversalPairing

/-- A closed orientable manifold is a manifold with boundary whose boundary is empty. -/
theorem exists_halfSpaceModel {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (hor : Manifold.IsOrientableB (𝓡 3) M) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : IsManifold (𝓡∂ 3) ∞ M),
      Manifold.IsOrientableB (𝓡∂ 3) M ∧ (𝓡∂ 3).boundary M = ∅ := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hTM : TopManifold.IsTopologicalManifold 3 M := .of_chartedSpace_euclideanSpace
  have hb : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  have horM := Bridge.isOrientableManifold_of_isOrientableB (n := 3) hor
  obtain ⟨cs, hsm⟩ := Manifold3.exists_smoothStructure_halfSpace hTM
  clear hor
  let := cs
  have := IsManifold.of_le (I := (𝓡∂ 3)) (M := M) (m := 1) (n := ∞) (by simp)
  exact ⟨cs, hsm, Bridge.isOrientableB_halfSpace_of_isOrientableManifold horM,
    by rw [← TopManifold.boundary_eq_modelBoundary, hb]⟩

/-- A manifold with an incompressible torus has an infinite group. -/
theorem infinite_of_isInnerTorus {M : Type*} [TopologicalSpace M] [PathConnectedSpace M] {F : Set M}
    (hF : IsInnerTorus F) (x : M) : Infinite (FundamentalGroup M x) := by
  obtain ⟨⟨c, hc, -, rfl⟩, hinj⟩ := hF
  let f : C(Circle × Circle, M) := ⟨fun p => c (p, 0), by fun_prop⟩
  have hf := injective_map_of_isPi1Injective_range (f := f)
    (hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)) hinj (1, 1)
  have : Infinite (FundamentalGroup (Circle × Circle) (1, 1)) :=
    Infinite.of_injective _ (FundamentalGroup.torusEquiv (1 : Circle) 1).symm.injective
  exact Infinite.of_injective _ ((FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (f (1, 1)) x)).injective.comp hf)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [ConnectedSpace M] {F : Set M}

/-- **No tori.**  A closed manifold with an incompressible torus for which the empty family is a
torus decomposition is Seifert fibred. -/
theorem nonempty_seifertFibration_of_empty (hbd : (𝓡∂ 3).boundary M = ∅) (hF : IsInnerTorus F)
    (h : IsTorusDecomposition (𝓡∂ 3) (∅ : Set (Set M))) : Nonempty (SeifertFibration M) := by
  obtain ⟨-, -, -, X, hX, hkind⟩ := h
  obtain rfl : X = univ := by
    obtain ⟨c, -, -, -, rfl⟩ := sUnion_empty ▸ hX
    exact eq_univ_of_forall fun y ⟨p, _⟩ => p.1.2.elim
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have h1 := hkind x (mem_univ x)
  rw [isPreconnected_univ.connectedComponentIn (mem_univ x)] at h1
  obtain ⟨S⟩ := h1.resolve_right fun hA => by
    obtain ⟨⟨c, hc, -, rfl⟩, hinj⟩ := hF
    let f : C(Circle × Circle, M) := ⟨fun p => c (p, 0), by fun_prop⟩
    obtain ⟨g, -, hg⟩ := TorusFamily.isAtoroidal_congr (Homeomorph.Set.univ M) hA f
      (injective_map_of_isPi1Injective_range (hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)) hinj)
    have h2 := hg (1, 1)
    rw [TopManifold.boundary_eq_modelBoundary, hbd] at h2
    exact h2
  exact ⟨S.map (Homeomorph.Set.univ M)⟩

omit [ConnectedSpace M] in
/-- The tori of a decomposition make up a two-sided cut. -/
theorem exists_cut_of_isTorusDecomposition {𝒯 : Set (Set M)} (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) :
    ∃ C : Canon.TwoSidedCut M, C.surface = ⋃₀ 𝒯 := by
  obtain ⟨hfin, -, htor, X, ⟨c, hc, h0, -, -⟩, -⟩ := h
  exact ⟨⟨⋃₀ 𝒯, c, hfin.isCompact_sUnion fun T hT => TorusFamily.isCompact (htor T hT), hc, h0⟩,
    rfl⟩

/-- A closed manifold with an incompressible torus has a torus decomposition with at least one
torus, and none of its proper subfamilies with this property is a torus decomposition. -/
theorem exists_isTorusDecomposition_nonempty [T2Space M] [SecondCountableTopology M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hbd : (𝓡∂ 3).boundary M = ∅) (hF : IsInnerTorus F) :
    ∃ 𝒯 : Set (Set M), IsTorusDecomposition (𝓡∂ 3) 𝒯 ∧ 𝒯.Nonempty ∧
      ∀ 𝒮 ⊂ 𝒯, 𝒮.Nonempty → ¬ IsTorusDecomposition (𝓡∂ 3) 𝒮 := by
  suffices h : ∃ 𝒯 : Set (Set M), IsTorusDecomposition (𝓡∂ 3) 𝒯 ∧ 𝒯.Nonempty by
    obtain ⟨𝒯, ⟨h1, h2⟩, hmin⟩ := (measure (ncard (α := Set M))).wf.has_min
      {𝒯 | IsTorusDecomposition (𝓡∂ 3) 𝒯 ∧ 𝒯.Nonempty} h
    exact ⟨𝒯, h1, h2, fun 𝒮 hlt hne h' => hmin 𝒮 ⟨h', hne⟩
      (ncard_lt_ncard hlt (TorusFamily.finite h1))⟩
  have hb : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle) := by
    simp [hbd]
  obtain ⟨𝒯, c, hfin, hd, hinc, hc, h0, hint, hgeo⟩ := exists_family_isGeomAtoroidal hM hirr hb
  have hne : 𝒯.Nonempty := by
    by_contra hne
    obtain rfl := not_nonempty_iff_eq_empty.1 hne
    have hu : cutSet c = univ := eq_univ_of_forall fun y ⟨p, _⟩ => by
      obtain ⟨T, hT, -⟩ := p.1.2
      exact hT
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    have hg := (hgeo x (hu ▸ mem_univ x)).of_homeomorph ((Homeomorph.setCongr (by
      rw [hu, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ])).trans
        (Homeomorph.Set.univ M))
    obtain ⟨y, hy, -⟩ := hg F hF
    rw [Canon.manifoldBoundary_eq_boundary, hbd] at hy
    exact hy
  have hS : IsCompact (⋃₀ 𝒯) :=
    hfin.isCompact_sUnion fun T hT => TorusFamily.isCompact (hinc T hT)
  exact ⟨𝒯, ⟨hfin, hd, hinc, cutSet c, isCutAlong_of_collar hc h0 (isClosed_band hS hc),
    fun x hx => seifertFibration_or_isAtoroidal_of_isToralPiece _
      (isToralPiece_piece hfin hd hinc hc h0 hint hM hirr hb hne hx) (hgeo x hx)⟩, hne⟩

end UniversalPairing
