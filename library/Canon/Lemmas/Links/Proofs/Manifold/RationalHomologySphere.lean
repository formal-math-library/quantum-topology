import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Canon.Bridge.Proofs.Manifold.FirstHomology
import Canon.Lemmas.BorderedFloer.SolidTorusManifold
import Canon.Lemmas.Checks.Manifold3.Proofs.RationalHomologySphere
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Other.Proofs.Lemmas.Manifold.Open.EuclideanSubset
import Canon.Other.Proofs.Manifold.HomologySphere
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Rational homology 3-spheres in two descriptions

`Manifold3.IsRationalHomologySphere` asks for a closed connected 3-manifold, charted over any model
with corners, with finite first singular homology group. `Canon.IsRationalHomologySphere` speaks of
a topological space alone: it is a closed connected topological 3-manifold, it is orientable, and
its abelianised fundamental groups are finite.

The two agree, for all models and in all universes. By invariance of domain a manifold without
boundary is one for every atlas; by Hurewicz's theorem the two finiteness conditions agree; and
orientability is no further condition, as a closed connected 3-manifold that is not orientable has
infinite first homology.

## Main results

* `Published.Links.RationalHomologySphere.isRationalHomologySphere_iff`: the two notions agree.
-/

open Module Set
open scoped Manifold

universe u

namespace Published.Links.RationalHomologySphere

section Interior

variable {n : ℕ} {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- On a space charted over a model with corners of dimension `n`, the interior points are the
points with a neighbourhood homeomorphic to an open subset of `ℝⁿ`. -/
theorem mem_manifoldInterior_iff [FiniteDimensional ℝ E] (hE : finrank ℝ E = n)
    (I : ModelWithCorners ℝ E H) (x : M) :
    x ∈ Canon.manifoldInterior n M ↔ I.IsInteriorPoint x := by
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (hE.trans finrank_euclideanSpace_fin.symm)
  rw [Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph]
  exact ⟨fun ⟨e, he⟩ => ⟨e.transHomeomorph L.symm.toHomeomorph, he⟩,
    fun ⟨e, he⟩ => ⟨e.transHomeomorph L.toHomeomorph, he⟩⟩

/-- A space charted over a model with corners of dimension `n` has no boundary point exactly when
every point has a neighbourhood homeomorphic to an open subset of `ℝⁿ`. -/
theorem manifoldInterior_eq_univ_iff [FiniteDimensional ℝ E] (hE : finrank ℝ E = n)
    (I : ModelWithCorners ℝ E H) :
    Canon.manifoldInterior n M = univ ↔ BoundarylessManifold I M := by
  rw [eq_univ_iff_forall]
  exact ⟨fun h => ⟨fun x => (mem_manifoldInterior_iff hE I x).1 (h x)⟩,
    fun h x => (mem_manifoldInterior_iff hE I x).2 (h.isInteriorPoint' x)⟩

end Interior

variable {M : Type u} [TopologicalSpace M]

/-- Finiteness of the first homology group, read through fundamental groups and through singular
chains. -/
theorem forall_finite_abelianized_iff [PathConnectedSpace M] :
    (∀ x : M, Finite (Canon.AbelianizedFundamentalGroup M x)) ↔
      Finite (AlgebraicTopology.singularHomology ℤ 1 M) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  exact ⟨fun h => have := h x; Finite.of_equiv _ (Canon.abelianizedHomologyEquiv x).toEquiv,
    fun h y => Finite.of_equiv _ (Canon.abelianizedHomologyEquiv y).toEquiv.symm⟩

/-- A closed connected 3-manifold with finite first homology is orientable. -/
theorem isOrientableManifold_of_finite {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (h : Manifold3.IsRationalHomologySphere (𝓡 3) N) : Canon.IsOrientableManifold 3 N := by
  obtain ⟨-, _, _, _, _, -⟩ := id h
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hN : TopManifold.IsTopologicalManifold 3 N := .of_chartedSpace_euclideanSpace
  have hi : TopManifold.manifoldInterior 3 N = univ := eq_univ_of_forall fun x => by
    intro _ hx
    rw [TopManifold.boundary_eq_empty_of_chartedSpace] at hx
    exact hx
  have ho : IsOpen (TopManifold.manifoldInterior 3 N) := hi ▸ isOpen_univ
  obtain ⟨μ⟩ := (Checks.RationalHomologySphere.isRationalHomologySphere_iff_bettiNumber.1 h).1
  obtain ⟨ν, -⟩ := TopManifold.ROrientation.exists_map_eq _ ho.isOpenEmbedding_subtypeVal μ
  refine (Export.isOrientableManifold_iff_orientation (by norm_num)).2 ⟨hN,
    BorderedFloer.SolidTorus.nonempty_orientation_of_rOrientation (fun x => ?_) ν⟩
  have : Nonempty ↥(TopManifold.manifoldInterior 3 N) := ⟨x⟩
  exact ⟨(ho.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans
    (chartAt (EuclideanSpace ℝ (Fin 3)) x.1), by simp⟩

/-- The two notions of a rational homology 3-sphere agree: a space `M` charted over any model with
corners `I` is a rational homology sphere `Canon.IsRationalHomologySphere M`, that is, a closed
connected orientable topological 3-manifold with finite abelianised fundamental groups, exactly
when it is a rational homology sphere `Manifold3.IsRationalHomologySphere I M`, that is, a closed
connected 3-manifold with finite first singular homology group. -/
theorem isRationalHomologySphere_iff {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M] :
    Canon.IsRationalHomologySphere M ↔ Manifold3.IsRationalHomologySphere I M := by
  constructor
  · intro h
    have _ := h.isClosedManifold.compactSpace
    have _ := h.isClosedManifold.t2Space
    have _ := h.connectedSpace
    have := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
    have : FiniteDimensional ℝ E := .of_locallyCompact_manifold M I
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    obtain ⟨e, he⟩ := eq_univ_iff_forall.1 h.isClosedManifold.interior_eq_univ x
    have hE : finrank ℝ E = 3 := by
      simpa using Brouwer.finrank_eq_of_mem_source I (𝓡 3) (chartAt H x) e
        (mem_chart_source H x) he
    exact ⟨hE, inferInstance, inferInstance,
      (manifoldInterior_eq_univ_iff hE I).1 h.isClosedManifold.interior_eq_univ, inferInstance,
      forall_finite_abelianized_iff.1 h.finite_firstHomology⟩
  · rintro ⟨hE, _, _, hI, _, hf⟩
    have := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
    have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
    have := ChartedSpace.secondCountableTopology_of_compactSpace I M
    have hint : Canon.manifoldInterior 3 M = univ := (manifoldInterior_eq_univ_iff hE I).2 hI
    have hπ := forall_finite_abelianized_iff.2 hf
    refine ⟨⟨⟨inferInstance, inferInstance, inferInstance, hint⟩, inferInstance, ?_⟩, hπ⟩
    -- a copy of `M` in the lowest universe, charted over `ℝ³`
    obtain ⟨f, hf⟩ := TopologicalSpace.exists_embedding_l_infty M
    let g : M ≃ₜ range f := hf.toHomeomorph
    choose e he using fun y : range f => eq_univ_iff_forall.1 hint (g.symm y)
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (range f) :=
      { atlas := range fun y => g.symm.toOpenPartialHomeomorph.trans (e y)
        chartAt := fun y => g.symm.toOpenPartialHomeomorph.trans (e y)
        mem_chart_source := fun y => by simpa using he y
        chart_mem_atlas := fun y => mem_range_self y }
    have : CompactSpace (range f) := g.compactSpace
    have : PathConnectedSpace (range f) := g.surjective.pathConnectedSpace g.continuous
    refine (isOrientableManifold_of_finite ⟨by simp, inferInstance, inferInstance, inferInstance,
      inferInstance, forall_finite_abelianized_iff.1 fun y => ?_⟩).of_homeomorph g.symm
    obtain ⟨x, rfl⟩ := g.surjective y
    have := hπ x
    exact Finite.of_equiv (Canon.AbelianizedFundamentalGroup M x)
      (MulEquiv.ofBijective _
        (FundamentalGroup.map_homeomorph_bijective g x)).abelianizationCongr.toEquiv

end Published.Links.RationalHomologySphere
