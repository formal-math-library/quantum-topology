/-
Strong admissibility of a diagram placed in a three-manifold and of the diagram of the splitting.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.StronglyAdmissibleIsotopy

/-!
# Strongly admissible stages

A stage is a diagram with one basepoint together with its place in a closed three-manifold.  The
proofs move stages through those that lie at a side of a splitting, are admissible, and are strongly
admissible for a given `Spin^c` structure.  The last condition is that of the library for the
placed diagram and its one basepoint.

## Main results

* `Published3.Links.StrongStage.isStronglyAdmissibleFor_iff`: the three conditions.
-/

open scoped Manifold

namespace Published3.Links.StrongStage

open FloerAnalysis.MOV (IsSide Stage)
open FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Stage (IsStronglyAdmissibleFor)

variable {M : Canon.ClosedOrientedManifold 3}

/-- A stage is strongly admissible for the class `s` in the sense of the proofs exactly when it lies
at a side, its diagram is admissible, and the diagram of the splitting, with the images of the
circles and of the one basepoint, is strongly admissible for `s`. -/
theorem isStronglyAdmissibleFor_iff (o : Manifold.Orientation (𝓡 3) M.carrier)
    (s : Manifold.VectorFieldClass (𝓡 3) M.carrier) (A : Stage M) (m : Fin A.diagram.k) :
    IsStronglyAdmissibleFor o s A ↔ IsSide A.side ∧ A.diagram.IsAdmissible ∧
      HeegaardFloer.IsStronglyAdmissible o (closure A.side) A.sideᶜ
        (fun i => A.map ∘ A.diagram.lower i) (fun i => A.map ∘ A.diagram.upper i)
        (A.map (A.diagram.w m)) s := by
  have : Subsingleton (Fin A.diagram.k) := by rw [A.k_eq_one]; infer_instance
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => h m, fun h m' => Subsingleton.elim m m' ▸ h⟩

end Published3.Links.StrongStage
