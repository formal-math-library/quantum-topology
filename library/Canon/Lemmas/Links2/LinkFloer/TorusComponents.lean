/-
The components of the torus of a grid diagram without one family of its circles.
-/
import Canon.Lemmas.Links2.TorusArcs
import Canon.Published2.Grid.Torus

/-!
# The annuli of a toroidal grid diagram

The horizontal circles of a toroidal grid diagram cut the torus into the annuli over the rows of the
grid, and the vertical circles cut it into the annuli over the columns.

## Main results

* `Published2.ToroidalGrid.mem_component_horizontal_iff`: two points which lie over the rows `i` and
  `j` are in the same component of the torus without the horizontal circles exactly when `i = j`.
* `Published2.ToroidalGrid.mem_component_vertical_iff`: the same for the columns.
-/

namespace Published2.ToroidalGrid

open HeegaardFloer TorusArcs Set

variable {n : ℕ} {i j : Fin n} {p q : AngleTorus}

/-- Two points of the torus which lie over the rows `i` and `j` of the grid are in the same
component of the torus without the horizontal circles exactly when `i = j`. -/
theorem mem_component_horizontal_iff (hp : p.2 ∈ arc n i) (hq : q.2 ∈ arc n j) :
    q ∈ connectedComponentIn (⋃ l, range (horizontal n l))ᶜ p ↔ i = j := by
  have : NeZero n := ⟨i.pos.ne'⟩
  have hU : ⋃ l, {q : AngleTorus | q.2 ∈ arc n l} = (⋃ l, range (horizontal n l))ᶜ := by
    ext q
    have h := Set.ext_iff.1 (iUnion_arc n) q.2
    simp only [mem_iUnion, mem_compl_iff, mem_range, not_exists, mem_ofPred_eq] at h ⊢
    exact h.trans ⟨fun h l u hu => h l (congrArg Prod.snd hu), fun h l hl =>
      h l q.1 (Prod.ext rfl hl)⟩
  constructor
  · intro h
    by_contra hij
    exact disjoint_left.1 (disjoint_arc n hij) (TorusArcs.connectedComponentIn_subset
      (fun l => (isOpen_arc n l).preimage AngleTorus.continuous_snd)
      (fun l m h => (disjoint_arc n h).preimage _) hU hp h) hq
  · rintro rfl
    exact (isPreconnected_snd_arc n i).subset_connectedComponentIn hp
      (hU ▸ subset_iUnion (fun l => {q : AngleTorus | q.2 ∈ arc n l}) i) hq

/-- Two points of the torus which lie over the columns `i` and `j` of the grid are in the same
component of the torus without the vertical circles exactly when `i = j`. -/
theorem mem_component_vertical_iff (hp : p.1 ∈ arc n i) (hq : q.1 ∈ arc n j) :
    q ∈ connectedComponentIn (⋃ l, range (vertical n l))ᶜ p ↔ i = j := by
  have : NeZero n := ⟨i.pos.ne'⟩
  have hU : ⋃ l, {q : AngleTorus | q.1 ∈ arc n l} = (⋃ l, range (vertical n l))ᶜ := by
    ext q
    have h := Set.ext_iff.1 (iUnion_arc n) q.1
    simp only [mem_iUnion, mem_compl_iff, mem_range, not_exists, mem_ofPred_eq] at h ⊢
    exact h.trans ⟨fun h l u hu => h l (congrArg Prod.fst hu), fun h l hl =>
      h l q.2 (Prod.ext hl rfl)⟩
  constructor
  · intro h
    by_contra hij
    exact disjoint_left.1 (disjoint_arc n hij) (TorusArcs.connectedComponentIn_subset
      (fun l => (isOpen_arc n l).preimage AngleTorus.continuous_fst)
      (fun l m h => (disjoint_arc n h).preimage _) hU hp h) hq
  · rintro rfl
    exact (isPreconnected_fst_arc n i).subset_connectedComponentIn hp
      (hU ▸ subset_iUnion (fun l => {q : AngleTorus | q.1 ∈ arc n l}) i) hq

end Published2.ToroidalGrid
