import Canon.Lemmas.FloerAnalysis.CONT.JoiningFamily
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Systems for the triangles of a move

On the surface of a pointed diagram let three families of circles form the triple of a move.  Given
systems of the first two pairs for some data there, some systems with the same blocked counts carry
a system for triangles with one of the third pair, as soon as some systems for all tamed paths do.

## Main results
-/

open Set Finsupp HeegaardFloer FloerAnalysis

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Signs

section

variable {D : PointedDiagram} {A : AnalyticData D}

/-- The paths of the data are joined in them. -/
theorem exists_joiningPath_of_isPath
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (h₀ : A.IsPath J₀) (h₁ : A.IsPath J₁) :
    ∃ K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
      (∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ {J | A.IsPath J}) ∧ ContinuousOn K (Icc 0 1) ∧ K 0 = J₀ ∧
        K 1 = J₁ := by
  obtain ⟨K, hK, hK0, hK1, hKs⟩ := A.toNearlySymmetricData.exists_joiningFamily h₀ h₁
  exact ⟨fun τ => K (2 * τ - 1), fun τ _ => hK _,
    (continuousOn_smoothFamily isOpen_univ hKs).comp (by fun_prop) (mapsTo_univ _ _),
    hK0 _ (by norm_num), hK1 _ (by norm_num)⟩

end

end FurtherProofs.DInvariant.FarFloer.Signs

end
