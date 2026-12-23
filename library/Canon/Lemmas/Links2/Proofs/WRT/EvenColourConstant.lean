import Canon.Other.Proofs.QuantumInvariant.WRT.Basic
import Canon.Topology.ThreeManifold.TuraevViro.Basic

/-!
# The normalising constant of the invariants with even colours

The proofs normalise the invariants of 3-manifolds with even colours at an odd level `r` by the
number `(A² - A⁻²) / √(-r)`, for a root of unity `A`. Officially this is the constant
`TuraevViro.so3Eta` of the state sums on triangulated 3-manifolds, a function of `q = A²`. That it
is also the official constant `Export.levelEta` of the skein theory of level `r` is
`Published2.Links.WRT.levelEta_eq_so3Eta`.

## Main results

* `so3Eta_eq_turaevViro`: the two numbers are equal, for every `r` and `A`.
-/

namespace Published2.Links.WRT

/-- For every level and every non-zero complex number `a` the constant of the proofs is the official
constant of the state sums on triangulated 3-manifolds at `q = a²`. -/
theorem so3Eta_eq_turaevViro (r : ℕ) (a : ℂˣ) :
    Canon.LinkDiagram.so3Eta r a = TuraevViro.so3Eta r (a ^ 2) := by
  simp [Canon.LinkDiagram.so3Eta, TuraevViro.so3Eta]

end Published2.Links.WRT
