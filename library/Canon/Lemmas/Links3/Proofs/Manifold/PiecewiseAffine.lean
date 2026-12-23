import Canon.Lemmas.Links3.Proofs.Manifold.PLMap
import Canon.Lemmas.Port.Notions.Manifold.PL.Basic

/-!
# Piecewise affine maps between vector spaces

Some proofs use the piecewise linear maps `Port.IsPiecewiseAffineOn` from a subset of a normed space
to a normed space. A normed space is a piecewise-linear manifold with one chart, and on the subsets
of a finite-dimensional space, such as the polyhedra of the sources, the maps are the official
piecewise-linear maps `PL.IsPLMap` into this manifold. In infinite dimension the two notions differ.
-/

open Set Filter Topology
open scoped Manifold

namespace Published3.Links.PiecewiseAffine

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Piecewise affine maps.** Let `s` be a subset of a finite-dimensional space `E`. A map `f` is
piecewise linear on `s` in the sense of the proofs exactly when its restriction to `s` is an
official piecewise-linear map from `s` to the piecewise-linear manifold `F`. -/
theorem isPiecewiseAffineOn_iff_isPLMap [FiniteDimensional ℝ E] {f : E → F} {s : Set E} :
    Port.IsPiecewiseAffineOn f s ↔ PL.IsPLMap 𝓘(ℝ, F) (s.domRestrict f) := by
  have key := PL.isPiecewiseAffineOn_iff_forall_isAffineSelectionAt (s := s) f
  refine ⟨fun h => ?_, fun h => key.2 ⟨continuousOn_iff_continuous_domRestrict.2 h.1, fun p =>
    h.2 _ (StructureGroupoid.chart_mem_maximalAtlas _ (f p)) p (mem_univ _)⟩⟩
  obtain ⟨hc, hs⟩ := key.1 h
  have hc' := continuousOn_iff_continuous_domRestrict.1 hc
  refine ⟨hc', fun e he p hp => ?_⟩
  have hmem : (chartAt F (f p)).symm ≫ₕ e ∈ PL.plGroupoid 𝓘(ℝ, F) :=
    StructureGroupoid.compatible_of_mem_maximalAtlas
      (StructureGroupoid.chart_mem_maximalAtlas _ (f p)) he
  exact (hmem.1 (f p) ⟨mem_univ _, hp⟩).comp (f' := s.domRestrict f) (hs p) hc'.continuousAt

/-- In a normed space `E` of infinite dimension the two notions differ: some function on a subset is
an official piecewise-linear map to the line but not piecewise linear in the sense of the proofs. -/
theorem exists_isPLMap_not_isPiecewiseAffineOn (hE : ¬ FiniteDimensional ℝ E) :
    ∃ (f : E → ℝ) (s : Set E), PL.IsPLMap 𝓘(ℝ, ℝ) (s.domRestrict f) ∧
      ¬ Port.IsPiecewiseAffineOn f s := by
  obtain ⟨f, s, h, hn⟩ := PLMap.exists_isPLMap_not_isPLMapOn hE
  exact ⟨f, s, h, fun hf => hn ⟨hf.1, fun x _ => hf.mono inter_subset_left⟩⟩

end Published3.Links.PiecewiseAffine
