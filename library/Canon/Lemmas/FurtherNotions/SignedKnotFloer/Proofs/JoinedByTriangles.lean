/-
Lemmas only: marked diagrams joined by triangle maps that are bijective in homology.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Transfer
import Canon.Lemmas.FloerApplications.Signs.Triangle.LevelPassage
import Canon.Lemmas.FloerAnalysis.ISO.DualDiagram
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram

/-!
# Marked diagrams joined by triangles

Every move of rigid marked diagrams is followed by signed triangle maps, up to diffeomorphisms, the
interchange of the two families and stabilisations at a point in the region of a basepoint.  So a
relation that composes and holds for these four kinds of steps, in both directions, holds between
the two ends of every move.  The relation here is the least one, so what two diagrams have in common
over the integers, the groups of the levels or those of the pairs of a degree and a level, need only
be compared along the four steps.

## Main results

* `FurtherNotions.SignedKnotFloer.AreJoinedByTriangles`: the relation.
-/

open Set Finsupp Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.BP FloerAnalysis.Isotopy
open FloerAnalysis.Stab PointedDiagram FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SignedKnotFloer

/-- **Rigid marked diagrams joined by triangles**: the least equivalence of rigid marked diagrams
that holds for diffeomorphic diagrams, for those whose duals are joined, for a model stabilisation
in the region of a basepoint, and for `(a, c)` and `(a, b)` when every two generic sets of paths
hold a pair over which some chain map of the blocked differentials, with entries on triangles
through one generator of `(b, c)` with free jumps, is bijective in homology. -/
inductive AreJoinedByTriangles : MarkedDiagram → MarkedDiagram → Prop
  /-- Diffeomorphic diagrams are joined. -/
  | diffeomorphic {P Q : MarkedDiagram} (hP : IsRigid P.1 P.2) (hQ : IsRigid Q.1 Q.2)
      (h : AreDiffeomorphic P.1 (P.2 : Set P.1.Surface) Q.1 (Q.2 : Set Q.1.Surface)) :
      AreJoinedByTriangles P Q
  /-- Diagrams with a triangle map that is bijective in homology are joined. -/
  | triangles {D : PointedDiagram} {z : Finset D.Surface} {a b c : Fin D.d → Circle → D.Surface}
      (ha : IsDiagramFamily D a) (hb : IsDiagramFamily D b) (hc : IsDiagramFamily D c)
      (hab : CurveFamily.Crosses a b) (hbc : CurveFamily.Crosses b c)
      (hac : CurveFamily.Crosses a c) (hQ : IsRigid (withCircles ha hb hab) z)
      (hP : IsRigid (withCircles ha hc hac) z) {θ : SymmetricProductSpace D.Surface D.d}
      (hθb : θ ∈ torus (range ∘ b)) (hθc : θ ∈ torus (range ∘ c)) (hθ : HasFreeJumps D z b c θ)
      (A : AnalyticData (withCircles ha hc hac)) (A' : AnalyticData (withCircles ha hb hab))
      (hmap : ∀ Good Good', A.HoldsForGenericPath Good → A'.HoldsForGenericPath Good' →
        ∃ J J', Good J ∧ Good' J' ∧
          ∃ (o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ a)) (torus (range ∘ c)))
            (o' : CoherentOrientation {K | A'.IsPath K} (torus (range ∘ a)) (torus (range ∘ b)))
            (F : ((withCircles ha hb hab).Generator →₀ ℤ) →ₗ[ℤ]
              ((withCircles ha hc hac).Generator →₀ ℤ)),
            (∀ x x', F (single x 1) x' ≠ 0 → IsTriangleStep D z a b c θ x.1 x'.1) ∧
            F ∘ₗ blockedDifferential (D := withCircles ha hb hab) z o' J' =
              blockedDifferential (D := withCircles ha hc hac) z o J ∘ₗ F ∧
            (∀ v, blockedDifferential (D := withCircles ha hb hab) z o' J' v = 0 →
              F v ∈ LinearMap.range (blockedDifferential (D := withCircles ha hc hac) z o J) →
                v ∈ LinearMap.range (blockedDifferential (D := withCircles ha hb hab) z o' J')) ∧
            ∀ v, blockedDifferential (D := withCircles ha hc hac) z o J v = 0 →
              ∃ u, blockedDifferential (D := withCircles ha hb hab) z o' J' u = 0 ∧
                v - F u ∈
                  LinearMap.range (blockedDifferential (D := withCircles ha hc hac) z o J)) :
      AreJoinedByTriangles ⟨withCircles ha hc hac, z⟩ ⟨withCircles ha hb hab, z⟩
  /-- Diagrams are joined when those with the two families interchanged are. -/
  | dual {P Q : MarkedDiagram} (hP : IsRigid P.1 P.2) (hQ : IsRigid Q.1 Q.2)
      (h : AreJoinedByTriangles ⟨Duality.dual P.1, P.2⟩ ⟨Duality.dual Q.1, Q.2⟩) :
      AreJoinedByTriangles P Q
  /-- A model stabilisation in the region of a basepoint is joined to the diagram. -/
  | model {D : PointedDiagram} {z : Finset D.Surface} (hR : IsRigid D z)
      (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = Metric.ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
      (hz : Disjoint (c.coord 0).source (z : Set D.Surface))
      (hw : ∃ m, c.point 0 ∈
        connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m))
      (z₁ : Finset (ModelSurface c)) (hz₁ : (z₁ : Set (ModelSurface c)) = oldMap c '' z)
      (hR₁ : IsRigid (modelDiagram D c hc hdis) z₁) :
      AreJoinedByTriangles ⟨D, z⟩ ⟨modelDiagram D c hc hdis, z₁⟩
  /-- Being joined is symmetric. -/
  | symm {P Q : MarkedDiagram} (h : AreJoinedByTriangles P Q) : AreJoinedByTriangles Q P
  /-- Being joined is transitive. -/
  | trans {P Q R : MarkedDiagram} (h : AreJoinedByTriangles P Q) (h' : AreJoinedByTriangles Q R) :
      AreJoinedByTriangles P R

end FurtherNotions.SignedKnotFloer

end
