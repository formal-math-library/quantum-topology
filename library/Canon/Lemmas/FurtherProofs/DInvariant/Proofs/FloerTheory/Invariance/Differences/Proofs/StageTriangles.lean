import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Isotopy.Proofs.AdmittedStages
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Isotopy.Proofs.StageMatched
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Differences.Proofs.MatchingBothOrders

/-!
# Moves of the second system of a stage

Two admitted pairs with one first system are matched once one system for triangles gives, for
each related pair of systems, isomorphic homology over the integers and modulo two at one pair
of regular paths (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Sections 7 to 9).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.stageMatched_of_triangles`: the move on a stage.
-/

open Set Function Canon HeegaardFloer

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

open FurtherProofs.DInvariant

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV FurtherProofs.DInvariant.FloerAnalysis.MOV
  FloerAnalysis.Degeneration _root_.FloerAnalysis.Orientation

open _root_.FloerAnalysis.Isotopy FarFloer.ContactIndependence

open FloerAnalysis.FlavourLevels (IsPlusRegular PlusPath)

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}
  {o : _root_.Manifold.Orientation (𝓡 3) M.carrier} {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
  {a b b' : Fin A.diagram.d → Circle → A.diagram.Surface}

/-- **A move of the second system of an admitted pair**: one system for triangles, and for each
pair of systems related to it with its middle system the isomorphism of the counts, over the
integers and reduced, at one pair of regular paths. -/
theorem stageMatched_of_triangles [ConnectedSpace M.carrier] (g : A.IsSystemPair a b)
    (g' : A.IsSystemPair a b') (hg : g.stage.IsAdmissibleFor o f s)
    (hg' : g'.stage.IsAdmissibleFor o f s) (o₀ : TamedOrientations g.diagram)
    (obc : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin g.diagram.d → ℂ)
      (SymmetricProductSpace g.diagram.Surface g.diagram.d) |
        IsTamedPath (torus (range ∘ g.diagram.upper)) (torus (range ∘ g'.diagram.upper)) J}
      (torus (range ∘ g.diagram.upper)) (torus (range ∘ g'.diagram.upper)))
    (q₀ : TamedOrientations g'.diagram)
    (hone : ∀ (õ : TamedOrientations g.diagram) (q : TamedOrientations g'.diagram),
      (∀ Jab Jbc Jac 𝒦 G₀, Nonempty (TriangleOrientation o₀ obc q₀ Jab Jbc Jac 𝒦 G₀) →
        Nonempty (TriangleOrientation õ obc q Jab Jbc Jac 𝒦 G₀)) →
      ∃ (B : AnalyticData g.diagram) (B' : AnalyticData g'.diagram) (J : PlusPath g.diagram)
        (J' : PlusPath g'.diagram) (m : Fin g.diagram.k) (m' : Fin g'.diagram.k),
        IsPlusRegular B J ∧ IsPlusRegular B' J' ∧
        Nonempty (levelHomology (tamedCount õ m J (g.stage.spinSet s)) f.levels ≃ₗ[ℤ[X]]
          levelHomology (tamedCount q m' J' (g'.stage.spinSet s)) f.levels) ∧
        Nonempty (levelHomology (fun x y n => Int.castRingHom (ZMod 2)
              (tamedCount õ m J (g.stage.spinSet s) x y n)) f.levels ≃ₗ[(ZMod 2)[X]]
          levelHomology (fun x y n => Int.castRingHom (ZMod 2)
              (tamedCount q m' J' (g'.stage.spinSet s) x y n)) f.levels)) :
    StageMatched f s g.stage g'.stage := by
  have hside : IsSide g.stage.side := hg.1
  have hside' : IsSide g'.stage.side := hg'.1
  exact Differences.signedMatched_both_of_triangles
    (_root_.Manifold.Orientation.ofOther M.orientation) (P := stagePlaced g.stage s)
    (c := g'.diagram.upper) g.stage.k_eq_one g.stage.placed.isEmbedding (range_map g.stage)
    (g.stage.isComplexHeegaardDiagram hside).isPointed
    ⟨g'.upper.isSmoothEmbedding, g'.upper.disjoint, fun k h => g'.diagram.w_notMem k (.inr h),
      g'.diagram.upper_component⟩ g'.crosses (G' := g'.stage.spinSet s) o₀ obc q₀
    (fun _ hx _ hy => nonempty_cls_of_mem_spinSet hside hx hy)
    (g'.stage.isComplexHeegaardDiagram hside').isPointed
    (fun _ hx _ hy => nonempty_cls_of_mem_spinSet (A := g'.stage) hside' hx hy)
    (Stage.isClassClosed_spinSet (A := g.stage) hside s)
    (Stage.isClassClosed_spinSet (A := g'.stage) hside' s) (admitsFlavour_spinSet hg)
    (admitsFlavour_spinSet hg') hone

end FurtherProofs.DInvariant.FloerTheory

end
