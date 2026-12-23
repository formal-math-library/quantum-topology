import Canon.FurtherNotions.GeometricCanonicalBasis.GraphCartanDatum
import Mathlib.Data.Set.Piecewise

/-!
# Changing the orientation of a graph

The orientation of a graph is given by the maps `out` and `inn` from arrows to vertices. If the
arrows of a set `S` are turned round, these maps become `S.piecewise inn out` and
`S.piecewise out inn`.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type*} (S : Set Ω) [∀ h, Decidable (h ∈ S)]

/-- Turning round the arrows of a set twice gives the old orientation. -/
theorem piecewise_piecewise_self (f g : Ω → I) :
    S.piecewise (S.piecewise g f) (S.piecewise f g) = g := by
  ext h
  by_cases hS : h ∈ S <;> simp [hS]

variable {out inn : Ω → I} (hloop : ∀ h, out h ≠ inn h)

include hloop in
/-- The graph has no loops after some arrows have been turned round. -/
theorem piecewise_ne (h : Ω) : S.piecewise inn out h ≠ S.piecewise out inn h := by
  by_cases hS : h ∈ S
  · simpa [hS] using (hloop h).symm
  · simpa [hS] using hloop h

/-- The Cartan datum does not depend on the orientation. -/
theorem graphCartanDatum_piecewise :
    graphCartanDatum (S.piecewise inn out) (S.piecewise out inn) (piecewise_ne S hloop) =
      graphCartanDatum out inn hloop := by
  have (h : Ω) : s(S.piecewise inn out h, S.piecewise out inn h) = s(out h, inn h) := by
    by_cases hS : h ∈ S <;> simp [hS]
  simp only [graphCartanDatum, this]

end ComparisonTheorems.GeometricCanonicalBasis
