import Canon.Lemmas.JonesCounting.FourthRootValue
import Canon.Lemmas.Links3.Proofs.LinkPoly.TaitLaplacian

/-!
# The table of the Goeritz matrix

The proofs on the complexity of the Jones polynomial compute a table from the word of an oriented
link diagram.  Its entries are those of the Goeritz matrix
`Published3.LinkDiagram.goeritzMatrix` of the white regions without the region at the first dart, at
the numbers of these regions, and those of the identity matrix elsewhere.

A component without crossings bounds a white disc, which has a row of zeros in the Goeritz matrix
and no number in the table.

## Main results

* `Published2.Links.Diagram.entry_rootedTable_eq_goeritzMatrix`
* `Published2.Links.Diagram.entry_rootedTable_eq_one`
-/

open Function

namespace Published2.Links.Diagram

open _root_.Diagram JonesCounting LinkPoly Complexity
open Published3.LinkDiagram Published3.Links.TaitLaplacian

variable (D : PD)

/-- The entry of a table of pairs, where a pair stands for its difference; a missing entry is
zero. -/
def entry (T : List (List (ℕ × ℕ))) (i j : ℕ) : ℤ :=
  ((T.getD i []).getD j (0, 0)).1 - ((T.getD i []).getD j (0, 0)).2

/-- An entry of a table that lists the values of a function. -/
theorem entry_ofFn {N : ℕ} (T : Fin N → Fin N → ℕ × ℕ) (i j : Fin N) :
    entry (List.ofFn fun i => List.ofFn (T i)) i j = (T i j).1 - (T i j).2 := by
  have h1 : (List.ofFn fun i => List.ofFn (T i)).getD i [] = List.ofFn (T i) := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have h2 : (List.ofFn (T i)).getD j (0, 0) = T i j := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  rw [entry, h1, h2]

/-- The white region at the first dart of a diagram with crossings. -/
noncomputable def firstRegion (hn : 0 < D.numCrossings) : CornerRegion D (colouring D) :=
  cornerAt (colouring D).2 (⟨0, hn⟩, 0)

variable {D} {o : D.Orientation} {p : List ℕ × List Bool} (h : IsRecordOf D o p)
  (hn : 0 < D.numCrossings)

include h

/-- The table computed from the word lists the rooted signed Laplacian of the proofs. -/
theorem entry_rootedTable (i j : Fin (4 * D.numCrossings)) :
    entry (rootedTable p) i j = rootedLaplacian D (index D (firstRegion D hn)) i j := by
  unfold rootedTable
  rw [h.edgeTable_eq_edgeTableOf, h.overTable_eq_overTableOf, h.crossingsOf_eq]
  obtain ⟨T, hT, hT'⟩ := lapRooted_eq (taitEdges (edgeTableOf D) (overTableOf D))
    (circleLabels (edgeTableOf D)) ((circleLabels (edgeTableOf D)).getD 0 0)
    (4 * D.numCrossings)
  have hr : ∀ k : Fin (4 * D.numCrossings), ((k : ℕ) = (circleLabels (edgeTableOf D)).getD 0 0) ↔
      k = index D (firstRegion D hn) := fun k => by
    rw [index, firstRegion,
      circleOf_cornerAt (colouring D).2 (isCircleLabel_circleLabel_colouring D), Fin.ext_iff]
    simp [circleLabel, PD.dartNumber]
  rw [hT, entry_ofFn, hT', rootedLaplacian, Matrix.of_apply]
  simp only [hr]

/-- **The table of the Goeritz matrix.**  For every word of an oriented link diagram with crossings,
the entries of the table at the numbers of two white regions, other than the region at the first
dart, are the entries of the Goeritz matrix. -/
theorem entry_rootedTable_eq_goeritzMatrix (s s' : {s // s ≠ firstRegion D hn}) :
    entry (rootedTable p) (index D s) (index D s') =
      goeritzMatrix D (colouring D) (firstRegion D hn).1 (other _ s) (other _ s') := by
  rw [entry_rootedTable h hn]
  exact congrFun₂ (rootedLaplacian_agrees D (firstRegion D hn)).1 s s'

/-- All other entries of the table are those of the identity matrix. -/
theorem entry_rootedTable_eq_one {i j : Fin (4 * D.numCrossings)}
    (hij : (∀ s, s ≠ firstRegion D hn → index D s ≠ i) ∨
      ∀ s, s ≠ firstRegion D hn → index D s ≠ j) :
    entry (rootedTable p) i j = if i = j then 1 else 0 := by
  rw [entry_rootedTable h hn, ← Matrix.one_apply]
  by_contra hne
  obtain ⟨⟨s, hs⟩, s', hs'⟩ := (rootedLaplacian_agrees D (firstRegion D hn)).2.1 i j hne
  exact hij.elim (fun h => h s s.2 hs) fun h => h s' s'.2 hs'

end Published2.Links.Diagram
