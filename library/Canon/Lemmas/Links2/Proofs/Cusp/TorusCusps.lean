/-
Hyperbolic 3-manifolds with torus cusps in the proofs and in the library.
-/
import Canon.Lemmas.Links2.Proofs.Hyperbolic.FiniteVolume
import Canon.Lemmas.Links2.Proofs.Manifold.OrientableUniverse
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Manifold.Hyperbolic.Cusped
import Canon.Published2.Cusp.Manifold

/-!
# Hyperbolic 3-manifolds with torus cusps

The proofs take the boundary and the interior of a topological manifold without a choice of charts,
and number its cusps by a finite type `ι`.  The official notion is for a space with charts to the
half-space and for cusps numbered by `Fin k`.  They agree for all charts and all numberings.

## Main results

* `Published2.Links.Cusp.hasTorusCusps_iff`, `Published2.Links.Cusp.hasTorusCusps_iff_exists`:
  hyperbolic manifolds with torus cusps.
* `Published2.Links.Cusp.isCuspedHyperbolicManifold_iff`: the orientable ones.
-/

open Set
open scoped Manifold

namespace Published2.Links.Cusp

variable {ι M : Type*} [Finite ι] [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {k : ℕ}

/-- **Torus cusps.**  A space with charts to the half-space has torus cusps at a finite family of
tori in the sense of the proofs exactly when it has them officially, for any numbering of the
tori. -/
theorem hasTorusCusps_iff (e : ι → Canon.Torus → M) (r : Fin k ≃ ι) :
    Canon.HasTorusCusps M e ↔ Published2.Cusp.HasTorusCusps (e ∘ r) := by
  have hi : Canon.manifoldInterior 3 M = (𝓡∂ 3).interior M :=
    TopManifold.other_manifoldInterior_eq_modelInterior
  have hb : Canon.manifoldBoundary 3 M = (𝓡∂ 3).boundary M := Canon.manifoldBoundary_eq_boundary
  constructor
  · intro h
    have hv := h.finiteVolume
    rw [Hyperbolic.isFiniteVolumeHyperbolicThreeManifold_iff_exists_volume_lt_top, hi] at hv
    exact ⟨h.isManifold.t2Space, h.compactSpace, ⟨⟨e ∘ r, fun i => h.isEmbedding (r i),
      fun i j hij => h.disjoint (r.injective.ne hij),
      (r.surjective.iUnion_comp fun i => range (e i)).trans (h.iUnion_range.trans hb)⟩, rfl⟩, hv⟩
  · intro h
    have := h.t2Space
    have := h.compactSpace
    have := (𝓡∂ 3).secondCountableTopology
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
    obtain ⟨T, hT⟩ := h.exists_boundaryTori
    have hT : ∀ i, T.torus (r.symm i) = e i := fun i =>
      (congrFun hT _).trans (congrArg e (r.apply_symm_apply i))
    refine ⟨⟨inferInstance, inferInstance, fun x => ⟨chartAt _ x, mem_chart_source _ x⟩⟩,
      inferInstance, fun i => hT i ▸ T.isEmbedding _, fun i j hij => ?_, ?_, ?_⟩
    · simpa [Function.onFun, hT] using T.disjoint (r.symm.injective.ne hij)
    · rw [hb, ← T.iUnion_range, ← r.symm.surjective.iUnion_comp]
      simp only [hT]
    · rw [Hyperbolic.isFiniteVolumeHyperbolicThreeManifold_iff_exists_volume_lt_top, hi]
      exact h.exists_completeStructure

omit [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- A topological space has torus cusps in the sense of the proofs exactly when it has charts to the
half-space with which it has them officially. -/
theorem hasTorusCusps_iff_exists (e : ι → Canon.Torus → M) (r : Fin k ≃ ι) :
    Canon.HasTorusCusps M e ↔
      ∃ _ : ChartedSpace (EuclideanHalfSpace 3) M, Published2.Cusp.HasTorusCusps (e ∘ r) :=
  ⟨fun h => let := h.isManifold.atlas; ⟨_, (hasTorusCusps_iff e r).1 h⟩,
    fun ⟨_, h⟩ => (hasTorusCusps_iff e r).2 h⟩

/-- **Orientable manifolds with torus cusps.**  The orientable ones among these manifolds are those
with an orientation in local homology. -/
theorem isCuspedHyperbolicManifold_iff (e : ι → Canon.Torus → M) (r : Fin k ≃ ι) :
    Canon.IsCuspedHyperbolicManifold M e ↔
      Published2.Cusp.HasTorusCusps (e ∘ r) ∧ Nonempty (TopManifold.Orientation 3 M) := by
  rw [← hasTorusCusps_iff]
  exact ⟨fun h => ⟨h.1, ((Manifold.isOrientableManifold_iff_orientation (by norm_num)).1 h.2).2⟩,
    fun h => ⟨h.1, (Manifold.isOrientableManifold_iff_orientation (by norm_num)).2
      ⟨.ofOther h.1.isManifold, h.2⟩⟩⟩

end Published2.Links.Cusp
