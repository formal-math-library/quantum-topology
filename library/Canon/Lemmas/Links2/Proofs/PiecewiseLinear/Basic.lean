/-
The piecewise-linear category: the notions of the proofs and the official ones.
-/
import Canon.Bridge.Proofs.PL.Basic
import Canon.Published2.Polyhedra.Ball
import Canon.Published2.Polyhedra.Embedding
import Canon.StatementNotions.PLHomeo

/-!
# Piecewise-linear maps, balls, spheres and embeddings

The basic notions of piecewise-linear topology in the proofs are compared with the official ones.
The maps are defined on subsets of a finite-dimensional space.

## Main results

* `Published2.Links.PLBasic.isPiecewiseAffineOn_iff`: a map is piecewise affine on a set exactly
  when its restriction is a piecewise-linear map `PL.IsPLMap`.
* `Published2.Links.PLBasic.plPregroupoid_property_iff`,
  `Published2.Links.PLBasic.plPregroupoid_groupoid`: the piecewise-linear maps and the
  piecewise-linear homeomorphisms between open sets of a model with corners.
* `Published2.Links.PLBasic.isPLMapOn_iff`, `Published2.Links.PLBasic.isPLEmbeddingOn_iff`: the maps
  and the embeddings of a polyhedron into a piecewise-linear manifold.
* `Published2.Links.PLBasic.plBall_eq`, `Published2.Links.PLBasic.plSphere_eq`: the standard balls
  and spheres.
-/

open Set Topology
open scoped Manifold

namespace Published2.Links.PLBasic

/-- The standard piecewise-linear balls are the same. -/
theorem plBall_eq (n : ℕ) : Canon.plBall n = Published2.Polyhedra.ball n :=
  PL.plBall_eq_Icc n

/-- The standard piecewise-linear spheres are the same. -/
theorem plSphere_eq (n : ℕ) : Canon.plSphere n = Published2.Polyhedra.sphere n :=
  PL.plSphere_eq_frontier n

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The piecewise-linear maps agree.**  A map between real vector spaces is piecewise affine on a
subset `s` exactly when its restriction to `s` is an official piecewise-linear map. -/
theorem isPiecewiseAffineOn_iff {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W}
    {s : Set V} : Canon.IsPiecewiseAffineOn f s ↔ PL.IsPLMap 𝓘(ℝ, W) (s.domRestrict f) := by
  rw [PL.isPiecewiseAffineOn_iff_forall_isAffineSelectionAt,
    continuousOn_iff_continuous_domRestrict]
  refine Iff.trans ?_ (PLBlob.isPL_iff (Q := univ) (f := fun x : s => ⟨f x, trivial⟩)).symm
  exact and_congr ⟨fun h => h.subtype_mk _, fun h => continuous_subtype_val.comp h⟩ Iff.rfl

section Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)

/-- The maps of `Canon.plPregroupoid I` on a set `s` are those whose expression in the vector space
is an official piecewise-linear map. -/
theorem plPregroupoid_property_iff [FiniteDimensional ℝ E] (f : H → H) (s : Set H) :
    (Canon.plPregroupoid I).property f s ↔ PL.IsPLMap 𝓘(ℝ, E)
      ((I.symm ⁻¹' s ∩ range I).domRestrict (I ∘ f ∘ I.symm)) :=
  isPiecewiseAffineOn_iff

/-- The homeomorphisms between open sets of the model that are piecewise linear in both directions
in the sense of `Canon.plPregroupoid` form the official structure groupoid. -/
theorem plPregroupoid_groupoid [FiniteDimensional ℝ E] :
    (Canon.plPregroupoid I).groupoid = PL.plGroupoid I :=
  (PL.plGroupoid_eq I).symm

variable [TopologicalSpace M] [ChartedSpace H M] [HasGroupoid M (PL.plGroupoid I)] {f : V → M}
  {s : Set V}

/-- A map of a polyhedron into a piecewise-linear manifold is piecewise linear in the sense of the
proofs exactly when its restriction is an official piecewise-linear map. -/
theorem isPLMapOn_iff : Canon.IsPLMapOn I f s ↔ PL.IsPLMap I (s.domRestrict f) := by
  refine ⟨PL.isPLMap_domRestrict, fun ⟨hc, h⟩ => ?_⟩
  have hf := continuousOn_iff_continuous_domRestrict.2 hc
  refine ⟨hf, fun x _ => ⟨?_, fun y hy => ?_⟩⟩
  · exact (continuousOn_extChartAt (f x)).comp (hf.mono inter_subset_left) fun y hy => by
      rw [extChartAt_source]
      exact hy.2
  · obtain ⟨U, hU, A, hA, hUA⟩ := (PL.isAffineSelectionAt_val_iff
      (fun v => I (chartAt H (f x) (f v))) ⟨y, hy.1⟩).1
        (h _ (StructureGroupoid.chart_mem_maximalAtlas _ (f x)) ⟨y, hy.1⟩ hy.2)
    exact ⟨U, nhdsWithin_mono y inter_subset_left hU, A, hA, hUA⟩

/-- **The piecewise-linear embeddings agree.**  A map of a polyhedron into a piecewise-linear
manifold is an embedding in the sense of the proofs exactly when its restriction is an official
piecewise-linear embedding. -/
theorem isPLEmbeddingOn_iff :
    Canon.IsPLEmbeddingOn I f s ↔ Published2.Polyhedra.IsEmbedding I (s.domRestrict f) :=
  and_congr (isPLMapOn_iff I) Iff.rfl

end Manifold

end Published2.Links.PLBasic
