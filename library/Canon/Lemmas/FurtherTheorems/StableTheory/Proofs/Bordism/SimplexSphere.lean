/-
The boundary of a singular simplex as a cellular map of a sphere.
-/
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.Manifold.SphereTriangulationClass
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.Triangulated
import Mathlib.Analysis.Convex.Contractible

/-!
# The boundary of a singular simplex

The boundary of a singular simplex of dimension `n + 1` is a cellular map of the sphere of dimension
`n`, which is homotopic to a constant map.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB

noncomputable section

namespace FurtherTheorems.StableTheory

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- The sphere sent to the boundary of a simplex. -/
def sphereToSimplex (n : ℕ) :
    C((ClosedOrientedManifold.sphere n).carrier, stdSimplex ℝ (Fin (n + 1 + 1))) :=
  have h : ∀ y : (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization,
      (y : Fin (n + 2) → ℝ) ∈ stdSimplex ℝ (Fin (n + 1 + 1)) := fun y => by
    obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 y.2
    exact hs.1
  ⟨fun x => ⟨_, h ((Manifold.simplexBoundaryHomeomorphSphere n).symm x)⟩,
    (continuous_subtype_val.comp
      (Manifold.simplexBoundaryHomeomorphSphere n).symm.continuous).subtype_mk _⟩

/-- The triangulation of the sphere by the boundary of a simplex is smooth. -/
theorem isOfClass_sphereTriangulation (n : ℕ) :
    (Manifold.sphereTriangulation n).IsOfClass (𝓡 n) ∞ :=
  ⟨by simp, fun _ hs => ⟨Manifold.sphereTriangulationMap n,
    fun y _ => Manifold.sphereTriangulationMap_eq y,
    Manifold.contMDiffOn_sphereTriangulationMap.mono fun _ hw =>
      Manifold.simplexPoint_ne_zero (Manifold.closedFace_subset_simplexBoundary hs hw),
    fun _ hy _ hL _ hv hsum hLv => Manifold.eq_zero_of_hasMFDerivWithinAt_sphereTriangulation hs
      (fun w _ => Manifold.sphereTriangulationMap_eq w) hy hL hv hsum hLv⟩⟩

/-- The signs of the simplices agree with the orientation of the sphere. -/
theorem isFundamental_sphereTriangulation (n : ℕ) :
    (Manifold.sphereTriangulationOrientation n).IsFundamental (Manifold.sphereOrientation n) :=
  (Manifold.sphereTriangulationOrientation n).isFundamentalCycle_singularChain_iff.1
    (Manifold.isFundamentalCycle_sphereTriangulation n)

/-- The simplices of the sphere are the faces of the simplex. -/
theorem sphereToSimplex_toSingular (a : Fin (n + 2)) (t : stdSimplex ℝ (Fin (n + 1))) :
    sphereToSimplex n (TriangulationB.Simplex.toSingular (T := Manifold.sphereTriangulation n)
      (TriangulationB.simplexBoundaryB.facet a) t) = stdSimplex.map a.succAbove t := by
  refine Subtype.ext ?_
  have h1 : ((TriangulationB.simplexBoundaryB.facet a).vertex : Fin (n + 1) → Fin (n + 2)) =
      a.succAbove := funext (TriangulationB.simplexBoundaryB.facet_vertex a)
  refine Eq.trans ?_ (congrArg (fun φ => (stdSimplex.map φ t).1) h1)
  exact congrArg (fun y : (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization => y.1)
    ((Manifold.simplexBoundaryHomeomorphSphere n).symm_apply_apply _)

/-- The cells of the boundary of a singular simplex. -/
def boundaryCells (u : C(stdSimplex ℝ (Fin (n + 1 + 1 + 1)), X)) :
    CellularMap (ClosedOrientedManifold.sphere (n + 1)) (u.comp (sphereToSimplex (n + 1))) :=
  CellularMap.ofTriangulation (M := ClosedOrientedManifold.sphere (n + 1))
    (isOfClass_sphereTriangulation (n + 1)) (Manifold.sphereTriangulationOrientation (n + 1))
    (isFundamental_sphereTriangulation (n + 1)) _

/-- **The boundary of a singular simplex** is the chain of a cellular map of the sphere. -/
theorem chain_boundaryCells (u : C(stdSimplex ℝ (Fin (n + 1 + 1 + 1)), X)) :
    (boundaryCells u).chain = AlgebraicTopology.singularChainBoundary X (n + 1 + 1)
      (Finsupp.single (SingularSimplex.ofMap u) 1) := by
  rw [AlgebraicTopology.singularChainBoundary_single_eq_sum_single]
  refine (Fintype.sum_equiv (TriangulationB.simplexBoundaryB.facetEquiv (n + 1)) _ _
    fun a => ?_).symm
  have h1 : ((Manifold.sphereTriangulationOrientation (n + 1)).sign
      (TriangulationB.simplexBoundaryB.facet a) : ℤ) = (-1) ^ (a : ℕ) * 1 := by
    rw [show (Manifold.sphereTriangulationOrientation (n + 1)).sign _ = (-1) ^ (a : ℕ) from
      TriangulationB.simplexBoundaryB.orientation_sign_facet a]
    simp
  have h2 : (u.comp (sphereToSimplex (n + 1))).comp (TriangulationB.Simplex.toSingular
      (T := Manifold.sphereTriangulation (n + 1)) (TriangulationB.simplexBoundaryB.facet a)) =
      u.comp ⟨stdSimplex.map a.succAbove, stdSimplex.continuous_map _⟩ :=
    ContinuousMap.ext fun t => congrArg u (sphereToSimplex_toSingular a t)
  exact (congrArg₂ (fun v c => Finsupp.single (SingularSimplex.ofMap v) c) h2 h1).symm

/-- The boundary of a singular simplex is homotopic to a constant map. -/
theorem exists_homotopic_const_sphereToSimplex (u : C(stdSimplex ℝ (Fin (n + 1 + 1)), X)) :
    ∃ x : X, (u.comp (sphereToSimplex n)).Homotopic (ContinuousMap.const _ x) := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1 + 1))) :=
    (convex_stdSimplex ℝ _).contractibleSpace ⟨_, (stdSimplex.barycenter).2⟩
  obtain ⟨y, hy⟩ := id_nullhomotopic (stdSimplex ℝ (Fin (n + 1 + 1)))
  exact ⟨u y, (ContinuousMap.Homotopic.refl u).comp (hy.comp (.refl (sphereToSimplex n)))⟩

end FurtherTheorems.StableTheory
