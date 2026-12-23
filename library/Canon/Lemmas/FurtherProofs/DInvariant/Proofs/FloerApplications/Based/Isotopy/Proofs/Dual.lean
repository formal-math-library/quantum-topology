import Canon.Lemmas.FloerApplications.Based.TR.PathSpace.Taming
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Interchanged families and the hat groups

For the reversed path a system of the interchanged based diagram turns into one of the diagram
whose signed hat counts are the transposed ones up to signs of the sources.  As the counts square
to zero on admissible diagrams, the hat groups are the same, so based diagrams whose interchanged
diagrams have the same hat groups have the same hat groups themselves.

## Main results
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Based

open _root_.FarFloer.Based

variable {D : BasedDiagram}

/-- Two generic properties hold together. -/
theorem NearlySymmetricData.HoldsForGenericPath.and {A : FarFloer.Based.NearlySymmetricData D}
    {P Q : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (hP : A.HoldsForGenericPath P) (hQ : A.HoldsForGenericPath Q) :
    A.HoldsForGenericPath fun J => P J ∧ Q J := by
  obtain ⟨U, hU, hd, h⟩ := A.holdsForGenericPath_forall (ι := Bool)
    (P := fun i => cond i P Q) (Bool.forall_bool.2 ⟨hQ, hP⟩)
  exact ⟨U, hU, hd, fun J hJ => ⟨h J hJ true, h J hJ false⟩⟩

end FurtherProofs.DInvariant.FarFloer.Based

end
