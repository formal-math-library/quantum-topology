/-
The generators of a Spin^c structure on a diagram over a stage and on the stage.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.Proofs.StageClassCarried
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.Invariance.Proofs.StageChain

/-!
# Spin^c generators over a stage

A diagram with analytic data over a stage has the same closed sides, circles and basepoint in the
manifold, so a generator of it has the class of the generator of the stage at the same points.

## Main results

* `HeegaardFloer.IsDiagramOverStage.mem_spinGenerators_iff`: the two sets agree.
-/

open Set Function FloerAnalysis FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.MOV
  FurtherProofs.RationalSurgery.FloerAnalysis.MOV HeegaardFloer.CurveFamily
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.HeegaardFloer

open _root_.HeegaardFloer
open FurtherProofs.RationalSurgery

variable {M : Canon.ClosedOrientedManifold 3}
  {D : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation)} {A : Stage M}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}

/-- **Generators at the same points have the class together.** -/
theorem IsDiagramOverStage.mem_spinGenerators_iff (h : IsDiagramOverStage D A)
    {x : D.Generator} {y : A.diagram.Generator} {p : Fin (D.genus + 1 - 1) → D.Surface}
    {q : Fin A.diagram.d → A.diagram.Surface} (hp : SymmetricProductSpace.mk p = x.1)
    (hq : SymmetricProductSpace.mk q = y.1) (π : Fin A.diagram.d ≃ Fin (D.genus + 1 - 1))
    (hpq : ∀ k, A.map (q k) = D.inclusion (p (π k))) :
    x ∈ D.spinGenerators s ↔ y ∈ A.spinSet s := by
  obtain ⟨-, h1, h2, hl, hu, hw⟩ := h
  have hP := D.isDiagram.isPointed
  have hd : ∀ {n : ℕ} {c : Fin n → Circle → A.diagram.Surface},
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      Pairwise fun i j => Disjoint (range (A.map ∘ c i)) (range (A.map ∘ c j)) :=
    fun hc i j hij => by
      simp only [range_comp]
      exact disjoint_image_of_injective A.placed.isEmbedding.injective (hc hij)
  obtain ⟨σ, hσ⟩ := exists_equiv_of_circles hP.lower_disjoint (hd A.diagram.lower_disjoint) hl.symm
  obtain ⟨τ, hτ⟩ := exists_equiv_of_circles hP.upper_disjoint (hd A.diagram.upper_disjoint) hu.symm
  rw [Stage.mem_spinSet_iff_of_range_eq hq σ τ π (α := fun i => D.inclusion ∘ D.lower i)
    (β := fun i => D.inclusion ∘ D.upper i) (y := D.inclusion ∘ p) hσ hτ hpq
    (Fin.cast A.k_eq_one.symm 0), hw, ← h1, ← h2]
  refine ⟨fun ⟨p', hp', hc⟩ => ?_, fun hc => ⟨p, hp, hc⟩⟩
  obtain ⟨ρ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p' p).1 (hp'.trans hp.symm)
  exact SpinClass.isGeneratorSpinClass_comp_perm ρ hc

end FurtherProofs.RationalSurgery.HeegaardFloer

end
