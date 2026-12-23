/-
Lemmas only: matched stages give matched homologies of the diagrams over them.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.CircleSteps
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.PlusTransfer
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.BendStep
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.StageSurface
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.SpinGeneratorsClosed

/-!
# Diagrams over matched stages

A diagram over a stage is the stage carried by a pointed diffeomorphism over the manifold, so its
placed pointed diagram and that of the stage are matched and have isomorphic homology modulo two,
in every flavour that both admit.  So diagrams over matched stages have
matched homologies, in both orders; in particular at circle steps (Ozsváth and Szabó, *Holomorphic
disks and topological invariants for closed three-manifolds*, Theorem 7.1).

## Main results

* `FloerTheory.signedMatched_stageEnds`: a diagram and the stage under it.
* `FloerTheory.haveMatchedHomologies_of_stageMatched`: diagrams over matched stages.
* `FloerTheory.haveMatchedHomologies_of_isCircleStep`: diagrams at a circle step.
-/

open Set Function Canon HeegaardFloer FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Degeneration
open scoped Manifold ContDiff
open FloerAnalysis.FlavourLevels HeegaardFloer.CurveFamily
open FloerAnalysis.AnalyticBridge (pointed)

noncomputable section

namespace FloerTheory

variable {M : Canon.ClosedOrientedManifold 3} {f : Flavour}

/-- The inverse of a diffeomorphism carries the image set back. -/
theorem isImageSet_symm {D D' : PointedDiagram}
    {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} {S : Set D.Generator} {S' : Set D'.Generator}
    (h : IsImageSet e S S') : IsImageSet e.symm S' S := fun hd x y q hx hy => by
  refine (h hd.symm y x (fun i => e.symm (q (Fin.cast hd i))) hy (hx.trans ?_)).symm
  exact congrArg SymmetricProductSpace.mk (funext fun i => by simp)

variable [ConnectedSpace M.carrier] {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
  {X Y : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation)} {A B : Stage M}

/-- The open body of a stage with a diagram over it is that of any other such stage, so a side. -/
theorem isSide_stageUnder (hXA : IsDiagramOverStage X A) : IsSide A.side :=
  let ⟨_, hside, hXB, _⟩ := exists_stage_isDiagramOverStage X hXA.genus_pos
  compl_injective (hXA.2.2.1.symm.trans hXB.2.2.1) ▸ hside

/-- **A diagram and the stage under it** are matched in both orders and have isomorphic homology
modulo two, and the stage has generators of the structure when the diagram has. -/
theorem signedMatched_stageEnds (hX : X.IsAdmissibleFor f s) (hXA : IsDiagramOverStage X A)
    (hd : 0 < X.genus + 1 - 1) :
    SignedMatched f (placedSet X hd (X.spinGenerators s)) (stagePlaced A s) ∧
      SignedMatched f (stagePlaced A s) (placedSet X hd (X.spinGenerators s)) ∧
      AreLevelEquivalentOn f (pointed X hd) (X.spinGenerators s) A.diagram (A.spinSet s) ∧
      ((X.spinGenerators s : Set (pointed X hd).Generator).Nonempty → (A.spinSet s).Nonempty) := by
  have hside := isSide_stageUnder hXA
  have hA := (hXA.isAdmissibleFor_iff hside).1 hX
  obtain ⟨φ, hφ, he⟩ := hXA.exists_pointedDiffeomorphism hside hd
  have himg' := hXA.isImageSet_spinSet (s := s) hd (e := φ.symm) fun a =>
    (he (φ.symm a)).symm.trans (congrArg A.map (φ.apply_symm_apply a))
  have himg : IsImageSet φ (X.spinGenerators s : Set (pointed X hd).Generator) (A.spinSet s) :=
    (show φ.symm.symm = φ from Diffeomorph.ext fun _ => rfl) ▸ isImageSet_symm himg'
  have hXs : IsClassClosed (pointed X hd) (X.spinGenerators s) :=
    isClassClosed_spinGenerators hd s
  have hAs := Stage.isClassClosed_spinSet hA.1 s
  have hXf := admitsFlavour_pointed hX hd
  have hAf := admitsFlavour_spinSet hA
  have hbody : closure A.side = X.lowerBody ∧ A.sideᶜ = X.upperBody :=
    ⟨hXA.2.1.symm, hXA.2.2.1.symm⟩
  refine ⟨signedMatched_of_isPointedDiffeomorphism_of_admitsFlavour (P := placedSet X hd _)
      (Q := stagePlaced A s) φ hφ rfl himg
      X.isDiagram.complexStructure.isEmbedding (funext he) hbody.1 hbody.2 hXs hXf hAs hAf,
    signedMatched_of_isPointedDiffeomorphism_of_admitsFlavour (P := stagePlaced A s)
      (Q := placedSet X hd _) φ.symm (isPointedDiffeomorphism_symm hφ)
      A.k_eq_one himg' A.placed.isEmbedding
      (funext fun a => (he (φ.symm a)).symm.trans (congrArg A.map (φ.apply_symm_apply a)))
      hbody.1.symm hbody.2.symm hAs hAf hXs hXf,
    ModTwo.areLevelEquivalentOn_of_isPointedDiffeomorphism_of_admitsFlavour rfl φ hφ hXs hAs himg
      hXf hAf, fun ⟨x, hx⟩ => ?_⟩
  obtain ⟨x', -, hx', -⟩ := exists_cls_of_isImageSet hφ himg x x
  exact ⟨x', hx'.1 hx⟩

/-- **Diagrams over matched stages have matched homologies**, in both orders. -/
theorem haveMatchedHomologies_of_stageMatched (hX : X.IsAdmissibleFor f s)
    (hY : Y.IsAdmissibleFor f s) (hXA : IsDiagramOverStage X A) (hYB : IsDiagramOverStage Y B)
    (h : StageMatched f s A B) :
    HaveMatchedHomologies X Y f s ∧ HaveMatchedHomologies Y X f s := by
  have hdX : 0 < X.genus + 1 - 1 := by have := hXA.genus_pos; omega
  have hdY : 0 < Y.genus + 1 - 1 := by have := hYB.genus_pos; omega
  obtain ⟨hXA₁, hAX₁, hXA₂, hXne⟩ := signedMatched_stageEnds (s := s) hX hXA hdX
  obtain ⟨hYB₁, hBY₁, hYB₂, hYne⟩ := signedMatched_stageEnds (s := s) hY hYB hdY
  have hkA : 0 < A.diagram.k := A.k_eq_one ▸ one_pos
  have hkB : 0 < B.diagram.k := B.k_eq_one ▸ one_pos
  have hρ := isCountRelation_levelIso f
  have hmod := (hXA₂.trans hρ hkA h.2.2).trans hρ hkB (hYB₂.symm hρ)
  exact ⟨ModTwo.haveMatchedHomologies_of_signedMatched_of_areLevelEquivalentOn hX hY
      ((hXA₁.trans h.1 hkA fun hP _ => hXne hP).trans hBY₁ hkB fun _ hR => hYne hR) hmod,
    ModTwo.haveMatchedHomologies_of_signedMatched_of_areLevelEquivalentOn hY hX
      ((hYB₁.trans h.2.1 hkB fun hP _ => hYne hP).trans hAX₁ hkA fun _ hR => hXne hR)
      (hmod.symm hρ)⟩

/-- **Diagrams at a circle step have matched homologies**, from isotopies and slides on one
surface: the hypothesis of the case analysis of a step. -/
theorem haveMatchedHomologies_of_isCircleStep
    (hiso : ∀ (C : Stage M) (a b a' b' : Fin C.diagram.d → Circle → C.diagram.Surface)
      (g : C.IsSystemPair a b) (g' : C.IsSystemPair a' b'),
      g.stage.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s →
      g'.stage.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s →
      IsSmoothCircleIsotopy (range C.diagram.w) a a' →
      IsSmoothCircleIsotopy (range C.diagram.w) b b' → StageMatched f s g.stage g'.stage)
    (hupper : ∀ (C : Stage M) (a b a' b' : Fin C.diagram.d → Circle → C.diagram.Surface)
      (g : C.IsSystemPair a b) (g' : C.IsSystemPair a' b'),
      g.stage.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s →
      g'.stage.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s →
      range (range ∘ a) = range (range ∘ a') →
      IsSmoothHandleslide (range C.diagram.w) b b' → StageMatched f s g.stage g'.stage)
    (hlower : ∀ (C : Stage M) (a b a' b' : Fin C.diagram.d → Circle → C.diagram.Surface)
      (g : C.IsSystemPair a b) (g' : C.IsSystemPair a' b'),
      g.stage.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s →
      g'.stage.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s →
      range (range ∘ b) = range (range ∘ b') →
      IsSmoothHandleslide (range C.diagram.w) a a' → StageMatched f s g.stage g'.stage)
    (hX : X.IsAdmissibleFor f s) (hY : Y.IsAdmissibleFor f s) (hXA : IsDiagramOverStage X A)
    (hYB : IsDiagramOverStage Y B) (h : Stage.IsCircleStep A B) :
    HaveMatchedHomologies X Y f s ∧ HaveMatchedHomologies Y X f s :=
  haveMatchedHomologies_of_stageMatched hX hY hXA hYB
    (rel_of_isCircleStep .symm .trans (fun hA hB hside e hmap he =>
        stageMatched_of_biholomorph hA hB hside e hmap he.2.1 he.2.2.1 he.2.2.2) hiso hupper hlower
      ((hXA.isAdmissibleFor_iff (isSide_stageUnder hXA)).1 hX)
      ((hYB.isAdmissibleFor_iff (isSide_stageUnder hYB)).1 hY) h)

end FloerTheory

end
