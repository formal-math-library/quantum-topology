/-
Laws of the closed trees of pieces whose manifolds are no L-spaces.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.ClosedSlopes
import Canon.Lemmas.FurtherProofs.GraphManifold.Exchange
import Canon.Lemmas.FurtherProofs.GraphManifold.FloerProperty
import Canon.Lemmas.FurtherProofs.GraphManifold.Longitude
import Canon.Lemmas.FurtherProofs.GraphManifold.Moves
import Canon.Lemmas.FurtherProofs.GraphManifold.NoLSpace

/-!
# Moves of closed trees without L-spaces

The manifolds of a closed tree do not change if the tree is read from another torus or if subtrees
are exchanged.  So the lack of an L-space obeys the first laws of `IsFloerProperty`.

## Main results

* `ClosedCode.NoLSpace.symm`, `ClosedCode.NoLSpace.rotate`, `ClosedCode.NoLSpace.swap`,
  `ClosedCode.NoLSpace.exchange`: the moves.
* `Code.longitude_mem_fillingSlopes`: the filling along the rational longitude.
-/

open scoped OnePoint

namespace FurtherProofs.GraphManifold

variable {A B C D : Gluing} {q r s t : Code}

/-- The two trees may be exchanged. -/
theorem ClosedCode.NoLSpace.symm (h : (⟨s, A, t⟩ : ClosedCode).NoLSpace) :
    (⟨t, A.symm, s⟩ : ClosedCode).NoLSpace :=
  fun Y _ _ hY => h Y (A.symm_symm ▸ hY.symm)

/-- The three subtrees at a node may be rotated. -/
theorem ClosedCode.NoLSpace.rotate (h : (⟨.node A s B t, C, r⟩ : ClosedCode).NoLSpace) :
    (⟨.node B t C r, A, s⟩ : ClosedCode).NoLSpace :=
  fun Y _ _ hY => h Y hY.rotate.rotate

/-- Two subtrees at a node may be exchanged. -/
theorem ClosedCode.NoLSpace.swap (h : (⟨.node A s B t, C, r⟩ : ClosedCode).NoLSpace) :
    (⟨.node B t A s, C, r⟩ : ClosedCode).NoLSpace :=
  fun Y _ _ hY => h Y hY.swap

/-- The subtrees at two nodes with common fibre may be exchanged. -/
theorem ClosedCode.NoLSpace.exchange
    (h : (⟨.node A s B t, fibreGluing, .node C r D q⟩ : ClosedCode).NoLSpace) :
    (⟨.node A s C r, fibreGluing, .node B t D q⟩ : ClosedCode).NoLSpace :=
  fun Y _ _ hY => h Y hY.exchange

/-- The filling along the rational longitude is no L-space. -/
theorem Code.longitude_mem_fillingSlopes (c : Code) :
    c.longitude ∈ fillingSlopes ClosedCode.NoLSpace c := by
  obtain ⟨M, _, φ, hM⟩ := c.exists_realises
  obtain ⟨v, -, -, hv, -⟩ := hM.exists_circleMap
  obtain ⟨B, hB⟩ : ∃ B : Gluing, B.toGL • c.longitude = ((0 : ℝ) : OnePoint ℝ) := by
    rw [← hv, slope]
    split_ifs
    · exact ⟨⟨!![0, 1; 1, 0], by simp⟩, Gluing.smul_infty_eq_zero_iff.2 rfl⟩
    · simpa using Gluing.exists_smul_eq_zero (v 0 / v 1)
  exact ⟨B, hB, fun Y _ _ hY hL => hL.1.ne' (firstHomologyOrder_eq_zero_of_longitude hB hY)⟩

end FurtherProofs.GraphManifold
