/-
Closed paths that return through the triangle by which they entered a tetrahedron.
-/
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.FurtherNotions.ShapedTriangulation

/-!
# Paths that return are not normal

The parity along a closed normal path is the sum of the parities of the edges that it passes, and a
flattening asks that it be even along all of them.  The paths are understood to leave no tetrahedron
through the triangle by which they entered it.  If they were allowed to do so, passing no edge, the
condition could never hold.

## Main results

* `FurtherNotions.exists_returning_path_parity`
-/

open TuraevViro FlattenedBloch

namespace FurtherNotions

variable {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N}

/-- The closed path `γ` may return: after each passage through a tetrahedron it either goes on from
the other side of the exit triangle, as the normal paths do, or it turns back behind this triangle,
passing no edge there, and goes on from the exit triangle itself. -/
def IsReturningPath (T : GluedTetrahedra N) {m : ℕ}
    (γ : Fin (m + 1) → T.Tet × Equiv.Perm (Fin 4)) : Prop :=
  ∀ k, ((γ (k + 1)).1, (γ (k + 1)).2 2) = T.neighbourSide (γ k).1 ((γ k).2 3) ∨
    ((γ (k + 1)).1, (γ (k + 1)).2 2) = ((γ k).1, (γ k).2 3)

/-- **Paths that return are not normal.**  Whatever the flattenings of the tetrahedra, the parity is
odd along a closed path which runs around a corner of a tetrahedron and turns back behind each of
the three triangles there.  So no flattening would exist if such paths counted as normal. -/
theorem exists_returning_path_parity (F : T.Tet → Flattening) (t : T.Tet) :
    ∃ (m : ℕ) (γ : Fin (m + 1) → T.Tet × Equiv.Perm (Fin 4)), IsReturningPath T γ ∧
      ¬IsNormalPath T γ ∧ ∑ k, (F (γ k).1).parity (leadingEdge (γ k).2).parameterIndex = 1 := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
  have hσ : ∀ k : Fin 3, (σ ^ ((k + 1 : Fin 3) : ℕ)) 2 = (σ ^ (k : ℕ)) 3 := by decide
  have hi : ∀ k : Fin 3, (leadingEdge (σ ^ (k : ℕ))).parameterIndex = k := by decide
  refine ⟨2, fun k => (t, σ ^ (k : ℕ)), fun k => .inr (Prod.ext rfl (hσ k)), fun h =>
    T.neighbourSide_ne t _ ((h 0).symm.trans (Prod.ext rfl (hσ 0))), ?_⟩
  simp only [hi]
  rw [Fin.sum_univ_three]
  show ((F t).p : ZMod 2) + (F t).q + ((F t).p + (F t).q + 1) = 1
  have h : ∀ a b : ZMod 2, a + b + (a + b + 1) = 1 := by decide
  exact h _ _

end FurtherNotions
