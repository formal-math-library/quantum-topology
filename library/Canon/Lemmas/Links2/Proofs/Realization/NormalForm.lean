/-
The normal form of a point of the geometric realisation in the proofs is the official one.
-/
import Canon.Lemmas.CobordismProgram.Realization.Cells
import Canon.Published2.RealizationNormalForm

/-!
# Normal forms of the points of a geometric realisation

A point of the geometric realisation of a simplicial set is given by exactly one pair of a
non-degenerate simplex and an interior point of the topological simplex.  The proofs and the
official library keep these pairs in two forms; both give the same pair for each point of each
simplex.

## Main results

* `Published2.Links.Realization.pointEquiv`: the pairs.
* `Published2.Links.Realization.isNormalForm_iff`: the pair of a point of a simplex.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Published2.Links.Realization

open CobordismProgram.Realization Published2.RealizationNormalForm

variable {X : SSet.{u}}

/-- **Points in normal form.**  The pairs of a non-degenerate simplex and an interior point in the
proofs are the official ones, for every simplicial set. -/
def pointEquiv :
    CobordismProgram.Realization.Point X ≃ Published2.RealizationNormalForm.Point X where
  toFun P := ⟨.mk P.simplex.1 P.simplex.2, P.weight, P.pos⟩
  invFun P := ⟨P.simplex.dim, ⟨P.simplex.simplex, P.simplex.nonDegenerate⟩, P.point, P.pos⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The normal form of a point.**  A pair is the normal form of a point `z` of a simplex `x` in
the sense of the proofs if and only if it is the official one. -/
theorem isNormalForm_iff {n : ℕ} (x : X _⦋n⦌) (z : stdSimplex ℝ (Fin (n + 1)))
    (P : CobordismProgram.Realization.Point X) :
    IsNormalForm x z P ↔ HasNormalForm x z (pointEquiv P) := by
  constructor
  · rintro ⟨k, m, hm, w, e, he, hw, hz, hy, hv⟩
    exact ⟨k, m, e, w, hm, hz, hw, he, hy, hv⟩
  · rintro ⟨k, m, e, w, hm, hz, hw, he, hy, hv⟩
    exact ⟨k, m, hm, w, e, he, hw, hz, hy, hv⟩

end Published2.Links.Realization
