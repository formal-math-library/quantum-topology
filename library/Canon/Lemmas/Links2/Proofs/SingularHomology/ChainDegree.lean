/-
The degree of three-chains of space that is one on positive tetrahedra.
-/
import Canon.Lemmas.Links2.Proofs.SingularHomology.EuclideanDegree
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree.Sphere

/-!
# The normalised degree of three-chains of space

`Canon.FieldDegree.chainDegree` is the degree of a three-chain of `ℝ³` at a point, with the sign
for which the tetrahedron with positive edges has degree one.  The official local degree
`Published2.SingularHomology.localDegree` has the same sign, so the two agree in dimension three,
for all chains whose boundary misses the point.
-/

open Published2.SingularHomology Published2.Links.SingularHomology
open Canon.FieldDegree AlgebraicTopology

noncomputable section

namespace Published2.Links.EuclideanDegree

/-- The tetrahedron of the proofs represents the standard orientation of space at the origin. -/
theorem isOrientationCycleAt_tetrahedron :
    IsOrientationCycleAt id (intEquiv _ _ tetrahedron :
      singularChain (EuclideanSpace ℝ (Fin 3)) 3) 0 := by
  let b := basisOfLinearIndependentOfCardEqFinrank linearIndependent_edges_tetrahedronVertices
    (by simp)
  have hb : ⇑b = Canon.simplexEdges tetrahedronVertices :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  rw [tetrahedron, intEquiv_toChain]
  refine ⟨OpenPartialHomeomorph.refl _, tetrahedronVertices, fun _ => trivial,
    stdSimplex.barycenter, b, trivial, fun _ _ => rfl, barycenter_pos,
    straightSimplex_tetrahedronVertices_barycenter, fun i => congrFun hb i, ?_,
    HomologousRel.refl _ _⟩
  rw [hb, det_edges_tetrahedronVertices]
  norm_num

/-- **The normalised degree.**  For every point `a` and every three-chain `z` of space,
`Canon.FieldDegree.chainDegree a z` is the official local degree of `z` at `a` when the boundary of
`z` misses `a`, and `0` when it does not. -/
theorem chainDegree_eq (a : EuclideanSpace ℝ (Fin 3))
    (z : Canon.singularChains (EuclideanSpace ℝ (Fin 3)) 3) :
    (∀ h : intEquiv _ _ z ∈ relativeCycles ℤ {a}ᶜ 3,
      chainDegree a z = localDegree a ⟨intEquiv _ _ z, h⟩) ∧
    (intEquiv _ _ z ∉ relativeCycles ℤ {a}ᶜ 3 → chainDegree a z = 0) := by
  obtain ⟨ε, hε⟩ := exists_degreeAt_eq 2
  have ht := isCycleAway_iff.1 isCycleAway_tetrahedron
  have hr (σ : singularChain (EuclideanSpace ℝ (Fin 3)) 3) :
      HomologousRel {0}ᶜ σ ((1 : ℤ) • σ) := by
    rw [one_smul]
    exact HomologousRel.refl _ _
  have h1 : localDegree 0 ⟨intEquiv _ _ tetrahedron, ht⟩ = 1 :=
    (localDegree_eq_iff_homologousRel isOrientationCycleAt_tetrahedron).2 (hr _)
  have h2 : orientationUnit * ε = 1 := by
    have h := chainDegree_tetrahedron
    rwa [chainDegree, (hε 0 tetrahedron).1 ht, h1, mul_one] at h
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [chainDegree, (hε a z).1 h, ← mul_assoc, h2, one_mul]
  · rw [chainDegree, (hε a z).2 h, mul_zero]

end Published2.Links.EuclideanDegree
