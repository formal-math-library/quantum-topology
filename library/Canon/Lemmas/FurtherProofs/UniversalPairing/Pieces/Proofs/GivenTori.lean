/-
Torus decompositions of closed three-manifolds with given tori.
-/
import Canon.Bridge.Proofs.Manifold3.EssentialSurface
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.ClosedTori
import Canon.Manifold3.GeometricDecomposition.Proofs.SmoothFamily

/-!
# Torus decompositions with given tori

Finitely many disjoint incompressible tori in a closed orientable three-manifold are smooth for some
smooth structure.  If the manifold is irreducible, then they belong to a torus decomposition.

## Main results

* `UniversalPairing.exists_bandFamily_tori_eq`: the smooth structure.
* `UniversalPairing.exists_isTorusDecomposition_superset`: the decomposition.
-/

open Set Function Topology
open Manifold3 (IsTorusDecomposition)
open NormalSurfaces NormalSurfaces.TorusUniqueness
open scoped Manifold ContDiff

namespace UniversalPairing

/-- **Smooth bands** pulled back along a homeomorphism, with the charts. -/
theorem exists_bandFamily_pullback {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace 3) M] (e : M' ≃ₜ M) (S : BandFamily M) :
    letI := e.chartedSpacePullback (H := EuclideanHalfSpace 3)
    ∃ S' : BandFamily M', S'.tori = image e.symm '' S.tori := by
  let _ := e.chartedSpacePullback (H := EuclideanHalfSpace 3)
  have hr (i : Fin S.n) : (range fun k => (e.symm ∘ S.band i) (k, 0)) = e.symm '' S.torus i :=
    range_comp e.symm fun k => S.band i (k, 0)
  refine ⟨{
    n := S.n
    band := fun i => e.symm ∘ S.band i
    isOpenEmbedding := fun i => e.symm.isOpenEmbedding.comp (S.isOpenEmbedding i)
    isLocalDiffeomorphAt := fun i p => (S.isLocalDiffeomorphAt i p).comp (K := 𝓡∂ 3) (P := M')
      ((e.diffeomorphPullback (𝓡∂ 3) ∞).symm.isLocalDiffeomorph _)
    pairwise_disjoint := fun i j hij => by
      simp only [range_comp]
      exact disjoint_image_of_injective e.symm.injective (S.pairwise_disjoint hij)
    range_subset_interior := fun i => by
      rintro _ ⟨p, rfl⟩
      have h := S.range_subset_interior i ⟨p, rfl⟩
      rw [← e.apply_symm_apply (S.band i p)] at h
      exact h
    isPi1Injective := fun i => by
      rw [hr]
      exact (S.isPi1Injective i).image e.symm }, ?_⟩
  exact (congrArg range (funext hr)).trans (range_comp (image e.symm) S.torus)

/-- **Given tori are smooth** for some smooth structure of a closed manifold. -/
theorem exists_bandFamily_tori_eq {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (hor : Manifold.IsOrientableB (𝓡 3) M) {𝒰 : Set (Set M)} (hfin : 𝒰.Finite)
    (hd : 𝒰.PairwiseDisjoint id) (hU : ∀ T ∈ 𝒰, IsInnerTorus T) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : IsManifold (𝓡∂ 3) ∞ M),
      Manifold.IsOrientableB (𝓡∂ 3) M ∧ (𝓡∂ 3).boundary M = ∅ ∧
        ∃ S : BandFamily M, S.tori = 𝒰 := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hMt : TopManifold.IsTopologicalManifold 3 M := .of_chartedSpace_euclideanSpace
  have horM := Bridge.isOrientableManifold_of_isOrientableB (n := 3) hor
  have hb : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  have key (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : IsManifold (𝓡∂ 3) ∞ M) :
      Manifold.IsOrientableB (𝓡∂ 3) M ∧ (𝓡∂ 3).boundary M = ∅ :=
    have := IsManifold.of_le (I := 𝓡∂ 3) (M := M) (m := 1) (n := ∞) (by simp)
    ⟨Bridge.isOrientableB_halfSpace_of_isOrientableManifold horM,
      by rw [← TopManifold.boundary_eq_modelBoundary, hb]⟩
  obtain ⟨_, _⟩ := Manifold3.exists_smoothStructure_halfSpace hMt
  obtain ⟨h, S, -, hS⟩ := Manifold3.GeometricDecompositionSmoothing.exists_bandFamily hfin hd
    fun T hT => by
      obtain ⟨⟨c, hc, -, rfl⟩, hinj⟩ := hU T hT
      let e : Circle × Circle ≃ₜ ↥(range fun k => c (k, 0)) :=
        (hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph
      exact ⟨⟨e.symm⟩, Manifold3.isTwoSided_range_of_isOpenEmbedding_real hc,
        (Manifold3.isLoopIncompressible_of_isPi1Injective
          (TopManifold.isTopologicalManifold_torus.of_homeomorph e) hinj).isIncompressible_of_torus
            hMt ⟨e.symm⟩⟩
  obtain ⟨S', hS'⟩ := exists_bandFamily_pullback h S
  have hsm := h.isManifold_pullback (𝓡∂ 3) ∞
  refine ⟨h.chartedSpacePullback, hsm, (key _ hsm).1, (key _ hsm).2, S', ?_⟩
  rw [hS', hS, ← image_comp]
  exact (image_congr fun T _ => by simp [← image_comp]).trans (image_id 𝒰)

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M]

/-- **A torus decomposition with given tori** and at least one torus, such that no proper subfamily
with these properties is a torus decomposition. -/
theorem exists_isTorusDecomposition_superset (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hbd : (𝓡∂ 3).boundary M = ∅) {F : Set M}
    (hF : IsInnerTorus F) (S₀ : BandFamily M) :
    ∃ 𝒯 : Set (Set M), IsTorusDecomposition (𝓡∂ 3) 𝒯 ∧ 𝒯.Nonempty ∧ S₀.tori ⊆ 𝒯 ∧
      ∀ 𝒮 ⊂ 𝒯, 𝒮.Nonempty → S₀.tori ⊆ 𝒮 → ¬ IsTorusDecomposition (𝓡∂ 3) 𝒮 := by
  suffices h : ∃ 𝒯 : Set (Set M), IsTorusDecomposition (𝓡∂ 3) 𝒯 ∧ 𝒯.Nonempty ∧ S₀.tori ⊆ 𝒯 by
    obtain ⟨𝒯, ⟨h1, h2, h3⟩, hmin⟩ := (measure (ncard (α := Set M))).wf.has_min
      {𝒯 | IsTorusDecomposition (𝓡∂ 3) 𝒯 ∧ 𝒯.Nonempty ∧ S₀.tori ⊆ 𝒯} h
    exact ⟨𝒯, h1, h2, h3, fun 𝒮 hlt hne hsub h' => hmin 𝒮 ⟨h', hne, hsub⟩
      (ncard_lt_ncard hlt (TorusFamily.finite h1))⟩
  rcases Nat.eq_zero_or_pos S₀.n with hn | hn
  · obtain ⟨𝒯, h1, h2, -⟩ := exists_isTorusDecomposition_nonempty hM hirr hbd hF
    refine ⟨𝒯, h1, h2, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact absurd i.pos (by omega)
  have hb : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle) := by
    simp [hbd]
  obtain ⟨S, hSn, hS, hno⟩ := exists_forall_step_not hM hirr hb hn
    (fun x _ h => absurd h (by simp [hbd])) (fun S => S₀.tori ⊆ S.tori) subset_rfl
  refine ⟨S.tori, ?_, S.tori_nonempty hSn, hS⟩
  obtain ⟨c, hc, h0, hint, hcut, -, -⟩ := S.exists_collar
  refine ⟨S.finite_tori, S.pairwiseDisjoint_tori, fun T hT => S.isIncompressibleTorus hT, cutSet c,
    isCutAlong_of_collar hc h0 (isClosed_band S.isCompact_union hc), fun x hx => ?_⟩
  rw [hcut] at hx ⊢
  refine seifertFibration_or_isAtoroidal_of_isToralPiece _ (S.isToralPiece hM hirr hb hSn hx)
    (by_contra fun hbad => ?_)
  obtain ⟨s, -⟩ := BandFamily.exists_step hx hbad
  refine hno s (hS.trans ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨i.castSucc, by simp [BandFamily.torus, BandFamily.Step.next, BandFamily.snoc,
    BandFamily.widen]⟩

end UniversalPairing
