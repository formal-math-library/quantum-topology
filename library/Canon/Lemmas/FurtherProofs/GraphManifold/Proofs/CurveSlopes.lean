/-
Closed trees with L-spaces and the lines of the curves of their halves.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.MirrorLines
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.CodeCurves

/-!
# L-spaces and lines

A closed tree is cut at a torus.  Its manifolds are L-spaces exactly when the lines of the curves of
the two halves, in bases that the gluing exchanges, pass over each other with one sign.

## Main results

* `Code.HasCurves.noLSpace_iff_isOneWay`: closed trees with L-spaces.
-/

open scoped MatrixGroups

namespace FurtherProofs.GraphManifold

open Words

/-- **Closed trees with L-spaces**: the lines of the two halves pass with one sign. -/
theorem Code.HasCurves.noLSpace_iff_isOneWay {s t : Code} {A : Gluing} {g g' : SL(2, ℤ)}
    {W W' : SignedCurves} (hs : s.HasCurves g W) (ht : t.HasCurves g' W')
    (hA : A.1 * g'.1 = g.1 * !![0, 1; 1, 0]) (h : ∀ a ∈ W'.lines, ∃ d ≠ 0, IsLine d a) :
    (⟨s, A, t⟩ : ClosedCode).NoLSpace ↔ ¬ ∃ ε, IsOneWay ε (reflect '' W.lines) W'.lines := by
  rw [hs.noLSpace_iff ht hA, W.eq_natAbs_cross_reflect_iff h]

end FurtherProofs.GraphManifold
