/-
The right summand of a block sum with its lines renumbered as a block at the left edge.
-/
import Canon.Lemmas.Grid.Torsion.BlockInner
import Canon.Lemmas.GridConcordance.Hat.Basis
import Canon.Lemmas.GridConcordance.Kunneth.BlockGrading
import Canon.Lemmas.GridConcordance.Symmetry.Presentation

/-!
# The right summand as a block at the left edge

`Grid.Diagram.shiftIndex` numbers the lines of a diagram of size `k + 1` by `Fin (0 + 1 + k)`.  It
keeps the knot, the Maslov and the Alexander functions, and it carries the normal form of the
right summand to an insertion at the left edge.

## Main results

* `GridConcordance.presents_shiftIndex_iff`: the presented links.
* `GridConcordance.hatDegree_shiftIndex`, `GridConcordance.hatLevel_shiftIndex`: grading and level
  of a generator of the inner lines.
* `GridConcordance.isInsertion_swapMarks_shiftIndex`: the insertion.
-/

open scoped Manifold

open Fin Equiv

namespace GridConcordance

open Grid

variable {k n m : ℕ}

/-- A diagram transported along an equality of sizes presents the same links. -/
theorem presents_iff_of_finCongr (h : n = m) {G : Diagram n} {G' : Diagram m}
    (hO : G'.O = (finCongr h).permCongr G.O) (hX : G'.X = (finCongr h).permCongr G.X) {l : ℕ}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} :
    G'.Presents K ↔ G.Presents K := by
  subst h
  obtain rfl : G' = G := Diagram.ext (hO.trans (by ext; simp)) (hX.trans (by ext; simp))
  rfl

/-- A diagram transported along an equality of sizes has the same Maslov function and the same
total Alexander function. -/
theorem maslov_totalAlexander_eq_of_finCongr (h : n = m) {G : Diagram n} {G' : Diagram m}
    (hO : G'.O = (finCongr h).permCongr G.O) (hX : G'.X = (finCongr h).permCongr G.X)
    (x : Perm (Fin n)) :
    G'.maslov ((finCongr h).permCongr x) = G.maslov x ∧
      G'.totalAlexander ((finCongr h).permCongr x) = G.totalAlexander x := by
  subst h
  obtain rfl : G' = G := Diagram.ext (hO.trans (by ext; simp)) (hX.trans (by ext; simp))
  rw [show (finCongr (rfl : n = n)).permCongr x = x by ext; simp]
  exact ⟨rfl, rfl⟩

/-- **The renumbered diagram presents the same links.** -/
theorem presents_shiftIndex_iff {G : Diagram (k + 1)} {l : ℕ}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} :
    G.shiftIndex.Presents K ↔ G.Presents K :=
  presents_iff_of_finCongr (show k + 1 = 0 + 1 + k by omega) (G' := G.shiftIndex) rfl rfl

/-- **The right summand is an insertion at the left edge**, for the normal form with `O`s in the
corners. -/
theorem isInsertion_swapMarks_shiftIndex {G : Diagram (k + 1)}
    (h : (swapMarks G).IsBlockRight) : (swapMarks G.shiftIndex).IsInsertion :=
  h.isInsertion_shiftIndex

/-- The renumbered state through the lower left corner is the block state of the identity and
the permutation of the inner lines. -/
theorem permCongr_cornerState (y : Perm (Fin k)) :
    (finCongr (by omega : k + 1 = 0 + 1 + k)).permCongr (cornerState y) =
      Diagram.blockPerm 1 y := by
  ext1 i
  induction i using Fin.addCases with
  | left i =>
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    have h0 : Fin.cast (by omega : 0 + 1 + k = k + 1) (castAdd k (0 : Fin (0 + 1))) = 0 :=
      Fin.ext (by simp)
    ext
    simp [Equiv.permCongr_apply, h0]
  | right j =>
    have hs : Fin.cast (by omega : 0 + 1 + k = k + 1) (natAdd (0 + 1) j) = j.succ :=
      Fin.ext (by simp)
    ext
    simp [Equiv.permCongr_apply, hs, Nat.add_comm]

/-- The Maslov function of a renumbered diagram on a block state. -/
theorem maslov_shiftIndex (G : Diagram (k + 1)) (y : Perm (Fin k)) :
    G.shiftIndex.maslov (Diagram.blockPerm 1 y) = G.maslov (cornerState y) := by
  rw [← permCongr_cornerState]
  exact (maslov_totalAlexander_eq_of_finCongr (show k + 1 = 0 + 1 + k by omega) (G := G)
    (G' := G.shiftIndex) rfl rfl _).1

/-- The total Alexander function of a renumbered diagram on a block state. -/
theorem totalAlexander_shiftIndex (G : Diagram (k + 1)) (y : Perm (Fin k)) :
    G.shiftIndex.totalAlexander (Diagram.blockPerm 1 y) = G.totalAlexander (cornerState y) := by
  rw [← permCongr_cornerState]
  exact (maslov_totalAlexander_eq_of_finCongr (show k + 1 = 0 + 1 + k by omega) (G := G)
    (G' := G.shiftIndex) rfl rfl _).2

/-- The exponents of the inner lines, with zero at the corner, in either numbering. -/
theorem sum_append_zero (a : Fin k → ℕ) :
    ∑ j, ((Fin.append (0 : Fin (0 + 1) → ℕ) a j : ℕ) : ℤ) =
      ∑ j, ((Fin.cons 0 a : Fin (k + 1) → ℕ) j : ℤ) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_succ (n := k)]
  simp

/-- **The grading of a generator of the inner lines** in the renumbered diagram. -/
theorem hatDegree_shiftIndex (G : Diagram (k + 1)) (v : Perm (Fin k) × (Fin k → ℕ)) :
    hatDegree G.shiftIndex (Diagram.blockPerm 1 v.1, Fin.append 0 v.2) =
      hatDegree G (cornerState v.1, Fin.cons 0 v.2) := by
  simp only [hatDegree, maslov_shiftIndex, sum_append_zero]

/-- **The level of a generator of the inner lines** in the renumbered diagram. -/
theorem hatLevel_shiftIndex (G : Diagram (k + 1)) (v : Perm (Fin k) × (Fin k → ℕ)) :
    hatLevel G.shiftIndex (Diagram.blockPerm 1 v.1, Fin.append 0 v.2) =
      hatLevel G (cornerState v.1, Fin.cons 0 v.2) := by
  simp only [hatLevel, totalAlexander_shiftIndex, sum_append_zero]

end GridConcordance
