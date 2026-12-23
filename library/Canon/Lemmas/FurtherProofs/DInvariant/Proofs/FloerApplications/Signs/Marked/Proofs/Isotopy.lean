import Canon.FloerAnalysis.Moves
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound

/-!
# Isotopies and the groups of the levels

An isotopy of both families is, up to a diffeomorphism, an isotopy of the upper one: the ambient
isotopy that carries the lower circles is composed with the identification.  An isotopy of the
upper circles against fixed lower ones is a chain of small translates and small fingers.  Every
diagram along it is isotopic to the last, so rigid, and the groups of the levels, which compose,
are the same once they are for one small translate and one small finger.

## Main results
-/

open Set Function Filter HeegaardFloer FloerAnalysis Manifold3 PointedDiagram

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Signs

section Circles

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : ℕ} {A : Set S}

/-- An isotopy whose first family is numbered by an equal number. -/
theorem isSmoothCircleIsotopy_cast_left {m k : ℕ} {γ : Fin n → Circle → S}
    {γ' : Fin m → Circle → S} (h : IsSmoothCircleIsotopy A γ γ') (hkn : k = n) :
    IsSmoothCircleIsotopy A (fun i => γ (Fin.cast hkn i)) γ' := by
  subst hkn
  simpa using h

end Circles

end FurtherProofs.DInvariant.FarFloer.Signs

end
