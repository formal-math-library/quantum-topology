import Canon.Lemmas.FloerTheory.Invariance.MatchingCore
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Isotopy.Proofs.AdmittedStages
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Isotopy.Proofs.StageMatched
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Dual.Proofs.LowerMoves

/-!
# Moves of the first system of a stage

Two admitted pairs with one second system are matched once the triangle maps of the interchanged
diagrams give isomorphic homology of the transposed counts at one pair of regular paths.  The
guards of loops and the closed sets of generators pass to the interchanged diagrams (Ozsváth and
Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, Section 9).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.HasLoopGuard.dual`: guards of loops of the interchanged
  diagram.
* `FurtherProofs.DInvariant.FloerTheory.stageMatched_of_dualTriangles`: the move on a stage.
* `FurtherProofs.DInvariant.FloerTheory.stageMatched_of_dualMatchings`: from matchings of the
  interchanged diagrams. -/

open Set Function Canon HeegaardFloer

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

open _root_.FloerTheory

open FurtherProofs.DInvariant

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV FurtherProofs.DInvariant.FloerAnalysis.MOV
  FloerAnalysis.Degeneration _root_.FloerAnalysis.Orientation

open _root_.FloerAnalysis.Isotopy FarFloer.ContactIndependence

open FloerAnalysis.FlavourLevels (IsPlusRegular PlusPath)

/-- **A guard of loops of a diagram is one of the interchanged diagram.** -/
theorem HasLoopGuard.dual {D : PointedDiagram} {W Q : Set D.Surface} {G : Set D.Generator}
    (h : HasLoopGuard D W Q G) :
    HasLoopGuard (Duality.dual D) W Q (dualSet D G) := by
  have hoff : offCurves (range ∘ D.lower) (range ∘ D.upper) =
      offCurves (range ∘ D.upper) (range ∘ D.lower) := congrArg compl (union_comm _ _)
  intro x hx φ g hμ hg hW hQ v hv
  refine h (Duality.dualGenerator D x) hx (Duality.classEquiv φ) g ?_ (fun p hp n => ?_) hW hQ v
    (hoff ▸ hv)
  · exact (Duality.hasClassMaslovIndex_classEquiv_iff
      (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') D.isCurveFamily_upper
      D.isCurveFamily_lower (Duality.crosses_symm D.crosses) φ 0).2 hμ
  · exact (Duality.hasClassMultiplicity_classEquiv_iff φ n).trans (hg p (hoff ▸ hp) n)

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}
  {o : _root_.Manifold.Orientation (𝓡 3) M.carrier} {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
  {a a' b : Fin A.diagram.d → Circle → A.diagram.Surface}

/-- **A move of the first system of an admitted pair**: one system for triangles of the
interchanged diagrams, and for each pair that carries one with its middle system the isomorphism
of the transposed counts, over the integers and reduced, at one pair of regular paths. -/
theorem stageMatched_of_dualTriangles [ConnectedSpace M.carrier] (g : A.IsSystemPair a b)
    (g' : A.IsSystemPair a' b) (hg : g.stage.IsAdmissibleFor o f s)
    (hg' : g'.stage.IsAdmissibleFor o f s)
    (o₀ : TamedOrientations (Duality.dual g.diagram))
    (obc : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin g.diagram.d → ℂ)
      (SymmetricProductSpace g.diagram.Surface g.diagram.d) |
        IsTamedPath (torus (range ∘ g.diagram.lower)) (torus (range ∘ g'.diagram.lower)) J}
      (torus (range ∘ g.diagram.lower)) (torus (range ∘ g'.diagram.lower)))
    (q₀ : TamedOrientations (Duality.dual g'.diagram))
    (hone : ∀ (õ : TamedOrientations (Duality.dual g.diagram))
      (q : TamedOrientations (Duality.dual g'.diagram)),
      (∀ Jab Jbc Jac 𝒦 G₀, Nonempty (TriangleOrientation o₀ obc q₀ Jab Jbc Jac 𝒦 G₀) →
        Nonempty (TriangleOrientation õ obc q Jab Jbc Jac 𝒦 G₀)) →
      ∃ (B : AnalyticData (Duality.dual g.diagram)) (B' : AnalyticData (Duality.dual g'.diagram))
        (K : PlusPath (Duality.dual g.diagram)) (K' : PlusPath (Duality.dual g'.diagram))
        (m : Fin g.diagram.k) (m' : Fin g'.diagram.k),
        IsPlusRegular B K ∧ IsPlusRegular B' K' ∧
        Nonempty (levelHomology (swap (tamedCount õ m K (dualSet g.diagram (g.stage.spinSet s))))
            f.levels ≃ₗ[ℤ[X]]
          levelHomology (swap (tamedCount q m' K' (dualSet g'.diagram (g'.stage.spinSet s))))
            f.levels) ∧
        Nonempty (levelHomology (fun x y n => Int.castRingHom (ZMod 2)
              (tamedCount õ m K (dualSet g.diagram (g.stage.spinSet s)) y x n))
            f.levels ≃ₗ[(ZMod 2)[X]]
          levelHomology (fun x y n => Int.castRingHom (ZMod 2)
              (tamedCount q m' K' (dualSet g'.diagram (g'.stage.spinSet s)) y x n)) f.levels)) :
    StageMatched f s g.stage g'.stage := by
  have hside : IsSide g.stage.side := hg.1
  have hside' : IsSide g'.stage.side := hg'.1
  exact signedMatched_both_of_dualTriangles (_root_.Manifold.Orientation.ofOther M.orientation)
    (P := stagePlaced g.stage s) (c := g'.diagram.lower) g.stage.k_eq_one
    g.stage.placed.isEmbedding (range_map g.stage)
    (g.stage.isComplexHeegaardDiagram hside).isPointed
    (fun _ hx _ hy => nonempty_cls_of_mem_spinSet hside hx hy)
    ⟨g'.lower.isSmoothEmbedding, g'.lower.disjoint, fun k h => g'.diagram.w_notMem k (.inl h),
      g'.diagram.lower_component⟩ g'.crosses (G' := g'.stage.spinSet s)
    (g'.stage.isComplexHeegaardDiagram hside').isPointed
    (fun _ hx _ hy => nonempty_cls_of_mem_spinSet (A := g'.stage) hside' hx hy)
    (Stage.isClassClosed_spinSet (A := g.stage) hside s)
    (Stage.isClassClosed_spinSet (A := g'.stage) hside' s) (admitsFlavour_spinSet hg)
    (admitsFlavour_spinSet hg') o₀ obc q₀ hone

/-- **A move of the first system from matchings of the interchanged diagrams**: the transposes of
their matchings match the stages. -/
theorem stageMatched_of_dualMatchings [ConnectedSpace M.carrier] (g : A.IsSystemPair a b)
    (g' : A.IsSystemPair a' b) (hg : g.stage.IsAdmissibleFor o f s)
    (hg' : g'.stage.IsAdmissibleFor o f s)
    (o₀ : TamedOrientations (Duality.dual g.diagram))
    (obc : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin g.diagram.d → ℂ)
      (SymmetricProductSpace g.diagram.Surface g.diagram.d) |
        IsTamedPath (torus (range ∘ g.diagram.lower)) (torus (range ∘ g'.diagram.lower)) J}
      (torus (range ∘ g.diagram.lower)) (torus (range ∘ g'.diagram.lower)))
    (q₀ : TamedOrientations (Duality.dual g'.diagram)) (m : Fin g.diagram.k)
    (hmatch : ∀ (õ : TamedOrientations (Duality.dual g.diagram))
      (q : TamedOrientations (Duality.dual g'.diagram)),
      (∀ Jab Jbc Jac 𝒦 G₀, Nonempty (TriangleOrientation o₀ obc q₀ Jab Jbc Jac 𝒦 G₀) →
        Nonempty (TriangleOrientation õ obc q Jab Jbc Jac 𝒦 G₀)) →
      ∃ (B : AnalyticData (Duality.dual g.diagram)) (B' : AnalyticData (Duality.dual g'.diagram))
        (K : PlusPath (Duality.dual g.diagram)) (K' : PlusPath (Duality.dual g'.diagram)),
        IsPlusRegular B K ∧ IsPlusRegular B' K' ∧
        ∃ (E : Type) (_ : Finite E) (e : dualSet g.diagram (g.stage.spinSet s) ⊕ (E ⊕ E) ≃
          dualSet g'.diagram (g'.stage.spinSet s)) (F : _ → _ → ℤ → ℤ),
          IsMatching e (tamedCount õ m K (dualSet g.diagram (g.stage.spinSet s)))
            (tamedCount q m K' (dualSet g'.diagram (g'.stage.spinSet s))) F f) :
    StageMatched f s g.stage g'.stage := by
  refine stageMatched_of_dualTriangles g g' hg hg' o₀ obc q₀ fun õ q h => ?_
  obtain ⟨B, B', K, K', hK, hK', E, _, e, F, hF⟩ := hmatch õ q h
  have : Finite (Duality.dual g.diagram).Generator := (Duality.dual g.diagram).finite_generator
  obtain ⟨e₁⟩ := hF.nonempty_linearEquiv_swap
  obtain ⟨e₂⟩ := (hF.mapped (Int.castRingHom (ZMod 2))).nonempty_linearEquiv_swap
  exact ⟨B, B', K, K', m, m, hK, hK', ⟨e₁.symm⟩, ⟨e₂.symm⟩⟩

end FurtherProofs.DInvariant.FloerTheory

end
