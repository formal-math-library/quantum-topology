/-
The rigid triangles of a based triple modulo two as a matrix.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.TriangleMap

/-!
# Triangle matrices modulo two

The matrix of the numbers of rigid triangles modulo two through a fixed generator of the middle
pair.  At good paths and a regular family of an admissible based multi-diagram it commutes with
the hat differentials of the outer pairs when that generator is a cycle.

## Main definitions

* `FloerTheory.BorderedUniqueness.triangleMatrix`: the numbers of rigid triangles modulo two.

## Main results

* `FloerTheory.BorderedUniqueness.hatMatrix_mul_triangleMatrix`: the chain map.
* `FloerTheory.BorderedUniqueness.nonempty_rigidTriangles_of_triangleMatrix_ne_zero`: its entries.
-/

open Set Finsupp HeegaardFloer FloerAnalysis FarFloer.Based
open scoped Manifold ENNReal

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {n : ℕ} {N : FarFloer.Based.MultiDiagram n} {i j l : Fin n}

/-- The numbers modulo two of the rigid triangles through `θ` that avoid the basepoints. -/
def triangleMatrix (K : N.FamilyOn) (θ : N.Generator j l) :
    Matrix (N.Generator i j) (N.Generator i l) (ZMod 2) := fun x v =>
  (rigidTriangles (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) N.w K
    x.1 θ.1 v.1).ncard

/-- An entry that is not zero comes from a rigid triangle. -/
theorem nonempty_rigidTriangles_of_triangleMatrix_ne_zero {K : N.FamilyOn} {θ : N.Generator j l}
    {x : N.Generator i j} {v : N.Generator i l} (h : triangleMatrix K θ x v ≠ 0) :
    (rigidTriangles (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) N.w K
      x.1 θ.1 v.1).Nonempty :=
  nonempty_of_ncard_ne_zero fun h0 => h (by rw [triangleMatrix, h0, Nat.cast_zero])

/-- **The chain map.**  At good paths and a regular family the triangles through a cycle of the
middle pair commute with the hat differentials of the outer pairs modulo two. -/
theorem hatMatrix_mul_triangleMatrix (Δ : FarFloer.Based.MultiAnalyticData N) (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {J : Fin n → Fin n → N.PathOn} (hJij : Δ.IsGoodPath p i j hij (J i j))
    (hJjl : Δ.IsGoodPath p j l hjl (J j l)) (hJil : Δ.IsGoodPath p i l hil (J i l))
    {K : N.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K) (hadm : N.IsAdmissible)
    [Fintype (N.Generator i j)] [Fintype (N.Generator i l)] {θ : N.Generator j l}
    (hθ : (N.pair j l hjl).hatDifferential (J j l) (single θ 1) = 0) :
    hatMatrix (N.pair i j hij) (J i j) * triangleMatrix K θ =
      triangleMatrix K θ * hatMatrix (N.pair i l hil) (J i l) :=
  hatMatrix_mul_rigidCount Δ hij hjl hil hp hp' hJij hJjl hJil hK hadm hθ

end FloerTheory.BorderedUniqueness

end
