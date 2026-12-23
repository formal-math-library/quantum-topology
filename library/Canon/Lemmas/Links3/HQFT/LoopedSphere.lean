/-
The constant map of the sphere with loops at the vertices.
-/
import Canon.Lemmas.DefectTQFT.HQFT.SphereCobordism
import Canon.Lemmas.DefectTQFT.Orbifold.SphereTriangulation
import Canon.Lemmas.Links3.HQFT.VertexPaths
import Canon.Lemmas.Links3.HQFT.Winding
import Canon.Lemmas.Triangulation.TwistedBoundary

/-!
# The constant map of the sphere with loops at the vertices

The sphere, triangulated as the boundary of a tetrahedron, goes to a point of the circle.  At the
vertex `v` the loop is chosen that runs `v` times round the circle.  The holonomies of the edges are
then the differences of the numbers of their vertices.  The base point is the vertex `0`.

* `Published3.LoopedSphere.sphere p x`: the sphere with the base point `p` and its constant map to
  `x`.
* `Published3.LoopedSphere.edgeHolonomy_const`: the holonomies of a constant map.
* `Published3.LoopedSphere.system`, `Published3.LoopedSphere.circleEquiv_system`: those of the
  sphere with the loops.
* `Published3.LoopedSphere.exists_hasEdgeHolonomy`: a map homotopic to the constant one has them.
-/

namespace Published3.LoopedSphere

open Winding
open scoped Manifold

variable {X : Type*} [TopologicalSpace X]

/-- The 2-sphere with the base point `p` and the constant map. -/
noncomputable def sphere (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (x : X) :
    HQFT.XManifold.{0} X x 2 where
  M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  orientation := DefectTQFT.SphereCobordism.ofOrientation (Manifold.sphereOrientation 2)
  basepoints := {p}
  existsUnique_basepoint m := by
    have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank])
        (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one)
    exact ⟨_, ⟨rfl, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩,
      fun p hp => hp.1⟩
  charMap := ContinuousMap.const _ x
  charMap_basepoint _ _ := rfl

/-- For a constant map with loops at the vertices the holonomy of an edge is the quotient of the
loops at its ends. -/
theorem edgeHolonomy_const {x : X} {G : Type*} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)
    {M : Type*} [TopologicalSpace M] (T : TriangulationB M) (c : Fin T.numVertices → Path x x)
    (e : T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    edgeHolonomy φ T (ContinuousMap.const M x) c e =
      (φ (FundamentalGroup.Concat.mk (c e.1.1)))⁻¹ * φ (FundamentalGroup.Concat.mk (c e.1.2)) := by
  rw [← map_inv, ← map_mul, FundamentalGroup.Concat.inv_mk, FundamentalGroup.Concat.mk_mul_mk]
  exact congrArg (fun q => φ (MulOpposite.op (FundamentalGroup.fromPath q)))
    (Path.Homotopic.Quotient.eq.2 ((Path.Homotopic.trans_refl _).hcomp (.refl _)))

/-- The loop at the vertex `v` runs `v` times round the circle. -/
noncomputable def loops (v : Fin (Manifold.sphereTriangulation 2).numVertices) :
    Path (Circle.exp 0) (Circle.exp 0) :=
  Circle.loop 0 (v : ℕ)

/-- The holonomies of the edges for these loops. -/
noncomputable def system :
    (Manifold.sphereTriangulation 2).complex.toPreAbstractSimplicialComplex.OrdEdge →
      FundamentalGroup.Concat Circle (Circle.exp 0) :=
  edgeHolonomy (MulEquiv.refl _) _ (ContinuousMap.const _ _) loops

/-- The holonomy of the edge `i < j` is `j - i`. -/
theorem circleEquiv_system (e) :
    circleEquiv _ (system e) = Multiplicative.ofAdd ((e.1.2 : ℕ) - (e.1.1 : ℕ) : ℤ) := by
  have h : ∀ v, circleEquiv _ (FundamentalGroup.Concat.mk (loops v)) =
      Multiplicative.ofAdd ((v : ℕ) : ℤ) := fun v => Circle.fundamentalGroupEquiv_loop 0 _
  refine (edgeHolonomy_const (circleEquiv _) _ loops e).trans ?_
  rw [h, h, ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub]

/-- The vertex `0`. -/
noncomputable def origin : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (Manifold.sphereTriangulation 2).vertex (0 : Fin 4)

/-- The constant map is homotopic, relative to the vertex `0`, to a map that takes the edges to
loops of these classes. -/
theorem exists_hasEdgeHolonomy :
    ∃ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Circle),
      (ContinuousMap.const _ (Circle.exp 0)).HomotopicRel f {origin} ∧
        (∀ v, f ((Manifold.sphereTriangulation 2).vertex v) = Circle.exp 0) ∧
          HQFT.HasEdgeHolonomy (Manifold.sphereTriangulation 2) f (MulEquiv.refl _) system := by
  refine (VertexPaths.exists_hasEdgeHolonomy_iff _ _ _ (Set.singleton_subset_iff.2 ⟨_, rfl⟩) _).2
    ⟨loops, fun v hv t => ?_, rfl⟩
  obtain rfl : v = (0 : Fin 4) := TriangulationB.vertex_injective _ hv
  change Circle.exp (0 + ((0 : ℕ) : ℤ) * t * (2 * Real.pi)) = _
  simp

end Published3.LoopedSphere
