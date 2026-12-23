/-
Valid labellings of the columns of a grid diagram, and labelled grid moves.
-/
import Canon.Lemmas.Grid.ComponentEquiv
import Canon.Lemmas.Grid.LabelledMoves
import Canon.Lemmas.Grid.SymmetryHomology

/-!
# Valid labellings of grid diagrams

A labelling `lab` of the columns of a grid diagram `G` by `Fin l` is *valid* when it is a
numbering `e` of the components read on the columns: `e (G.comp c) = lab c`.

* `Grid.Diagram.equiv_eq_of_label`: the numbering is determined by the labelling.
* `Grid.Diagram.exists_marking`: a validly labelled diagram has a column of every label.
* `Grid.Diagram.LMove.exists_equiv`: a labelled move carries a valid labelling to a valid
  labelling.
-/

namespace Grid

namespace Diagram

variable {n l : ℕ}

/-! ### Valid labellings -/

/-- The numbering of the components that a valid labelling reads on the columns is determined
by the labelling. -/
theorem equiv_eq_of_label (G : Diagram n) {lab : Fin n → Fin l} {e e' : G.Component ≃ Fin l}
    (he : ∀ c, e (G.comp c) = lab c) (he' : ∀ c, e' (G.comp c) = lab c) : e = e' := by
  ext x
  obtain ⟨c, rfl⟩ := G.comp_surjective x
  rw [he, he']

/-- A valid labelling takes every label: every component has a column. -/
theorem exists_label_eq (G : Diagram n) {lab : Fin n → Fin l} (e : G.Component ≃ Fin l)
    (he : ∀ c, e (G.comp c) = lab c) (i : Fin l) : ∃ c, lab c = i := by
  obtain ⟨c, hc⟩ := G.comp_surjective (e.symm i)
  exact ⟨c, by rw [← he, hc, Equiv.apply_symm_apply]⟩

/-- A validly labelled diagram has a marking: a column of label `i` for every `i`. -/
theorem exists_marking (G : Diagram n) {lab : Fin n → Fin l} (e : G.Component ≃ Fin l)
    (he : ∀ c, e (G.comp c) = lab c) : ∃ m : Fin l → Fin n, ∀ i, lab (m i) = i :=
  ⟨fun i => (G.exists_label_eq e he i).choose, fun i => (G.exists_label_eq e he i).choose_spec⟩

/-- A commutation of two rows does not change the way in which the link runs through the
columns. -/
theorem next_eq_of_mul_left {G G' : Diagram n} (ρ : Equiv.Perm (Fin n)) (hO : G'.O = ρ * G.O)
    (hX : G'.X = ρ * G.X) : G'.next = G.next := by
  unfold next
  rw [hO, hX]
  group

/-- In a stabilization the new column lies on the component of the `O` of the row that is
split. -/
theorem comp_new_of_splitRow {G : Diagram n} {G' : Diagram n.succ} {j : Fin n}
    {p rO : Fin n.succ} (hO : ∀ i : Fin n, G'.O (p.succAbove i) = splitRow j rO (G.O i))
    (hXp : G'.X p = rO) : G'.comp p = G'.comp (p.succAbove (G.O.symm j)) := by
  have h1 : G'.next (p.succAbove (G.O.symm j)) = p := by
    rw [next_apply, Equiv.symm_apply_eq, hO, Equiv.apply_symm_apply, hXp, splitRow, if_pos rfl]
  have h2 := G'.comp_next (p.succAbove (G.O.symm j))
  rwa [h1] at h2

/-- A labelled stabilization carries a valid labelling to a valid labelling, and back. -/
theorem IsLabelledStabilization.exists_equiv {G : Diagram n} {G' : Diagram n.succ}
    {lab : Fin n → Fin l} {lab' : Fin n.succ → Fin l} (h : G.IsLabelledStabilization lab G' lab') :
    (∀ e : G.Component ≃ Fin l, (∀ c, e (G.comp c) = lab c) →
        ∃ e' : G'.Component ≃ Fin l, ∀ c, e' (G'.comp c) = lab' c) ∧
      ∀ e' : G'.Component ≃ Fin l, (∀ c, e' (G'.comp c) = lab' c) →
        ∃ e : G.Component ≃ Fin l, ∀ c, e (G.comp c) = lab c := by
  obtain ⟨j, p, rO, rX, -, -, hO, hX, hOp, hXp, hlab, hlabp⟩ := h
  obtain ⟨ε, hε⟩ := exists_equiv_component_of_splitRow p j rO rX
    (fun r => if r < j then r.castSucc else r.succ) hO hX hOp hXp
  refine ⟨fun e he => ⟨ε.symm.trans e, fun c => ?_⟩, fun e' he' => ⟨ε.trans e', fun c => ?_⟩⟩
  · have hold : ∀ i, (ε.symm.trans e) (G'.comp (p.succAbove i)) = lab' (p.succAbove i) := by
      intro i
      rw [← hε, Equiv.trans_apply, Equiv.symm_apply_apply, he, hlab]
    rcases eq_or_ne c p with rfl | hc
    · rw [comp_new_of_splitRow hO hXp, hold, hlab, hlabp]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hc
      exact hold i
  · rw [Equiv.trans_apply, hε, he', hlab]

/-- A labelled cyclic permutation carries a valid labelling to a valid labelling. -/
theorem IsLabelledCyclicPermutation.exists_equiv {G G' : Diagram n} {lab lab' : Fin n → Fin l}
    (h : G.IsLabelledCyclicPermutation lab G' lab') (e : G.Component ≃ Fin l)
    (he : ∀ c, e (G.comp c) = lab c) :
    ∃ e' : G'.Component ≃ Fin l, ∀ c, e' (G'.comp c) = lab' c := by
  obtain ⟨a, b, hO, hX, hl⟩ := h
  obtain ⟨ε, hε⟩ := exists_equiv_component_of_comp_iff (G := G') (G' := G)
    (finCycle b).surjective fun i j => (comp_eq_comp_iff_of_mul_mul hO hX i j).symm
  exact ⟨ε.trans e, fun c => by rw [Equiv.trans_apply, hε, he, hl]⟩

/-- A labelled commutation carries a valid labelling to a valid labelling. -/
theorem IsLabelledCommutation.exists_equiv {G G' : Diagram n} {lab lab' : Fin n → Fin l}
    (h : G.IsLabelledCommutation lab G' lab') (e : G.Component ≃ Fin l)
    (he : ∀ c, e (G.comp c) = lab c) :
    ∃ e' : G'.Component ≃ Fin l, ∀ c, e' (G'.comp c) = lab' c := by
  rcases h with ⟨i, j, -, -, -, hO, hX, hl⟩ | ⟨i, j, -, -, -, hO, hX, hl⟩
  · obtain ⟨ε, hε⟩ := exists_equiv_component_of_comp_iff (G := G') (G' := G)
      (Equiv.swap i j).surjective
      fun a b => (comp_eq_comp_iff_of_mul_mul (α := 1) (by rw [one_mul, hO])
        (by rw [one_mul, hX]) a b).symm
    refine ⟨ε.trans e, fun c => ?_⟩
    rw [Equiv.trans_apply, hε, he, ← hl, Equiv.swap_apply_self]
  · have hnext : G'.next = G.next := next_eq_of_mul_left _ hO hX
    obtain ⟨ε, hε⟩ := exists_equiv_component_of_comp_iff (G := G') (G' := G) (σ := id)
      Function.surjective_id fun a b => by
        rw [G'.comp_eq_comp_iff, G.comp_eq_comp_iff, hnext]
        rfl
    refine ⟨ε.trans e, fun c => ?_⟩
    rw [Equiv.trans_apply, hε, hl]
    exact he c

/-- A labelled move carries a valid labelling to a valid labelling. -/
theorem LMove.exists_equiv {D D' : (n : ℕ) × Diagram n × (Fin n → Fin l)} (h : LMove l D D')
    (e : D.2.1.Component ≃ Fin l) (he : ∀ c, e (D.2.1.comp c) = D.2.2 c) :
    ∃ e' : D'.2.1.Component ≃ Fin l, ∀ c, e' (D'.2.1.comp c) = D'.2.2 c := by
  rcases h with ⟨n, G, G', lab, lab', rfl, rfl, h | h⟩ | ⟨n, G, G', lab, lab', h, h' | h'⟩
  · exact h.exists_equiv e he
  · exact h.exists_equiv e he
  · obtain ⟨rfl, rfl⟩ := h'
    exact h.exists_equiv.1 e he
  · obtain ⟨rfl, rfl⟩ := h'
    exact h.exists_equiv.2 e he

end Diagram

end Grid
