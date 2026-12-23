/-
Grid moves between grid diagrams whose columns are labelled by the components of a link.
-/
import Canon.Grid.Moves
import Mathlib.Logic.Relation

/-!
# Labelled grid moves

A labelling of a grid diagram of grid number `n` by `l` labels is a function
`lab : Fin n → Fin l` on its columns; it is meant to be constant on the components of the
diagram (`lab (G.next c) = lab c`), the label of a column being the number of the component of
the link on which the `O` (and the `X`) of the column lies.  Every grid move comes with a
correspondence between the columns of the two diagrams, and a labelled move is a move under which
corresponding columns have the same label:

* cyclic permutation `G'.O = finCycle a * G.O * finCycle b`: the column `c` of `G'` is the
  column `finCycle b c` of `G`;
* commutation of the columns `i`, `j`: the column `c` of `G` is the column `Equiv.swap i j c` of
  `G'`;
* commutation of two rows: the column `c` of `G` is the column `c` of `G'`;
* stabilization with the new column `p`: the column `c` of `G` is the column `p.succAbove c` of
  `G'`, and the new column has the label of the columns of the two decorations of the row that
  is split.
-/

namespace Grid

namespace Diagram

variable {n l : ℕ}

/-- The labelled diagram `(G', lab')` arises from `(G, lab)` by a cyclic permutation. -/
def IsLabelledCyclicPermutation (G : Diagram n) (lab : Fin n → Fin l) (G' : Diagram n)
    (lab' : Fin n → Fin l) : Prop :=
  ∃ a b : Fin n, G'.O = finCycle a * G.O * finCycle b ∧ G'.X = finCycle a * G.X * finCycle b ∧
    ∀ c, lab' c = lab (finCycle b c)

/-- The labelled diagram `(G', lab')` arises from `(G, lab)` by a commutation of two adjacent
columns or of two adjacent rows. -/
def IsLabelledCommutation (G : Diagram n) (lab : Fin n → Fin l) (G' : Diagram n)
    (lab' : Fin n → Fin l) : Prop :=
  (∃ i j : Fin n, i < j ∧ (j : ℕ) ≤ i + 1 ∧ OnOneArc (G.O i) (G.X i) (G.O j) (G.X j) ∧
      G'.O = G.O * Equiv.swap i j ∧ G'.X = G.X * Equiv.swap i j ∧
      ∀ c, lab' (Equiv.swap i j c) = lab c) ∨
    ∃ i j : Fin n, i < j ∧ (j : ℕ) ≤ i + 1 ∧
      OnOneArc (G.O.symm i) (G.X.symm i) (G.O.symm j) (G.X.symm j) ∧
      G'.O = Equiv.swap i j * G.O ∧ G'.X = Equiv.swap i j * G.X ∧ lab' = lab

/-- The labelled diagram `(G', lab')`, of grid number `n + 1`, arises from `(G, lab)` by a
stabilization in which the new column `p` stands next to the column of the `O` or of the `X` of
the row `j` that is split: the old columns keep their labels and the new column gets the label
of the column of the `O` of the row `j`. -/
def IsLabelledStabilization (G : Diagram n) (lab : Fin n → Fin l) (G' : Diagram n.succ)
    (lab' : Fin n.succ → Fin l) : Prop :=
  ∃ (j : Fin n) (p rO rX : Fin n.succ),
    ((rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) ∧
      (∃ c : Fin n, (G.O c = j ∨ G.X c = j) ∧
        ((p : ℕ) + 1 = (p.succAbove c : ℕ) ∨ (p.succAbove c : ℕ) + 1 = p)) ∧
      (∀ i : Fin n, G'.O (p.succAbove i) = splitRow j rO (G.O i)) ∧
      (∀ i : Fin n, G'.X (p.succAbove i) = splitRow j rX (G.X i)) ∧
      G'.O p = rX ∧ G'.X p = rO ∧
      (∀ c, lab' (p.succAbove c) = lab c) ∧ lab' p = lab (G.O.symm j)

/-- One labelled grid move between labelled diagrams of any grid numbers: a labelled cyclic
permutation, commutation, stabilization or destabilization. -/
def LMove (l : ℕ) (D D' : (n : ℕ) × Diagram n × (Fin n → Fin l)) : Prop :=
  (∃ (n : ℕ) (G G' : Diagram n) (lab lab' : Fin n → Fin l),
      D = ⟨n, G, lab⟩ ∧ D' = ⟨n, G', lab'⟩ ∧
        (G.IsLabelledCyclicPermutation lab G' lab' ∨ G.IsLabelledCommutation lab G' lab')) ∨
    ∃ (n : ℕ) (G : Diagram n) (G' : Diagram n.succ) (lab : Fin n → Fin l)
      (lab' : Fin n.succ → Fin l), G.IsLabelledStabilization lab G' lab' ∧
        ((D = ⟨n, G, lab⟩ ∧ D' = ⟨n + 1, G', lab'⟩) ∨ (D = ⟨n + 1, G', lab'⟩ ∧ D' = ⟨n, G, lab⟩))

/-- A labelled move is a move. -/
theorem LMove.move {D D' : (n : ℕ) × Diagram n × (Fin n → Fin l)} (h : LMove l D D') :
    Move D.2.1 D'.2.1 := by
  rcases h with ⟨n, G, G', lab, lab', rfl, rfl, h | h⟩ | ⟨n, G, G', lab, lab', h, h' | h'⟩
  · obtain ⟨a, b, hO, hX, -⟩ := h
    exact Move.cyclicPermutation ⟨a, b, hO, hX⟩
  · rcases h with ⟨i, j, h1, h2, h3, h4, h5, -⟩ | ⟨i, j, h1, h2, h3, h4, h5, -⟩
    · exact Move.commutation (Or.inl ⟨i, j, h1, h2, h3, h4, h5⟩)
    · exact Move.commutation (Or.inr ⟨i, j, h1, h2, h3, h4, h5⟩)
  · obtain ⟨rfl, rfl⟩ := h'
    obtain ⟨j, p, rO, rX, h1, -, h3, h4, h5, h6, -⟩ := h
    exact Move.stabilization ⟨j, p, rO, rX, h1, h3, h4, h5, h6⟩
  · obtain ⟨rfl, rfl⟩ := h'
    obtain ⟨j, p, rO, rX, h1, -, h3, h4, h5, h6, -⟩ := h
    exact Move.destabilization ⟨j, p, rO, rX, h1, h3, h4, h5, h6⟩

/-- The labelled diagrams `(G, lab)` and `(G', lab')` are joined by a finite sequence of
labelled grid moves. -/
def LMoveEquiv {n m : ℕ} (G : Diagram n) (lab : Fin n → Fin l) (G' : Diagram m)
    (lab' : Fin m → Fin l) : Prop :=
  Relation.ReflTransGen (LMove l) ⟨n, G, lab⟩ ⟨m, G', lab'⟩

/-- A labelled diagram is joined to itself by the empty sequence of labelled moves. -/
theorem LMoveEquiv.refl (G : Diagram n) (lab : Fin n → Fin l) : G.LMoveEquiv lab G lab :=
  Relation.ReflTransGen.refl

/-- Sequences of labelled grid moves can be put one after the other. -/
theorem LMoveEquiv.trans {n m k : ℕ} {G : Diagram n} {G' : Diagram m} {G'' : Diagram k}
    {lab : Fin n → Fin l} {lab' : Fin m → Fin l} {lab'' : Fin k → Fin l}
    (h : G.LMoveEquiv lab G' lab') (h' : G'.LMoveEquiv lab' G'' lab'') :
    G.LMoveEquiv lab G'' lab'' :=
  Relation.ReflTransGen.trans h h'

/-- A labelled cyclic permutation joins two labelled diagrams. -/
theorem LMoveEquiv.of_cyclicPermutation {G G' : Diagram n} {lab lab' : Fin n → Fin l}
    (h : G.IsLabelledCyclicPermutation lab G' lab') : G.LMoveEquiv lab G' lab' :=
  Relation.ReflTransGen.single (Or.inl ⟨n, G, G', lab, lab', rfl, rfl, Or.inl h⟩)

/-- A labelled commutation joins two labelled diagrams. -/
theorem LMoveEquiv.of_commutation {G G' : Diagram n} {lab lab' : Fin n → Fin l}
    (h : G.IsLabelledCommutation lab G' lab') : G.LMoveEquiv lab G' lab' :=
  Relation.ReflTransGen.single (Or.inl ⟨n, G, G', lab, lab', rfl, rfl, Or.inr h⟩)

/-- A labelled stabilization joins two labelled diagrams. -/
theorem LMoveEquiv.of_stabilization {G : Diagram n} {G' : Diagram n.succ} {lab : Fin n → Fin l}
    {lab' : Fin n.succ → Fin l} (h : G.IsLabelledStabilization lab G' lab') :
    G.LMoveEquiv lab G' lab' :=
  Relation.ReflTransGen.single (Or.inr ⟨n, G, G', lab, lab', h, Or.inl ⟨rfl, rfl⟩⟩)

/-- The inverse of a labelled cyclic permutation is a labelled cyclic permutation. -/
theorem IsLabelledCyclicPermutation.symm {G G' : Diagram n} {lab lab' : Fin n → Fin l}
    (h : G.IsLabelledCyclicPermutation lab G' lab') :
    G'.IsLabelledCyclicPermutation lab' G lab := by
  obtain ⟨a, b, hO, hX, hl⟩ := h
  have hn : NeZero n := ⟨fun h => by subst h; exact a.elim0⟩
  have hinv : ∀ c : Fin n, finCycle (-c) * finCycle c = 1 := fun c => by
    ext i; simp [finCycle_apply, add_assoc]
  have hinv' : ∀ c : Fin n, finCycle c * finCycle (-c) = 1 := fun c => by
    ext i; simp [finCycle_apply, add_assoc]
  refine ⟨-a, -b, ?_, ?_, fun c => ?_⟩
  · rw [hO]
    calc G.O = 1 * G.O * 1 := by simp
      _ = finCycle (-a) * finCycle a * G.O * (finCycle b * finCycle (-b)) := by
        rw [hinv, hinv']
      _ = finCycle (-a) * (finCycle a * G.O * finCycle b) * finCycle (-b) := by group
  · rw [hX]
    calc G.X = 1 * G.X * 1 := by simp
      _ = finCycle (-a) * finCycle a * G.X * (finCycle b * finCycle (-b)) := by
        rw [hinv, hinv']
      _ = finCycle (-a) * (finCycle a * G.X * finCycle b) * finCycle (-b) := by group
  · have h1 : finCycle b (finCycle (-b) c) = c := by
      simp [finCycle_apply, add_assoc]
    rw [hl, h1]

/-- The inverse of a labelled commutation is a labelled commutation. -/
theorem IsLabelledCommutation.symm {G G' : Diagram n} {lab lab' : Fin n → Fin l}
    (h : G.IsLabelledCommutation lab G' lab') : G'.IsLabelledCommutation lab' G lab := by
  have onOneArc_symm : ∀ {a b c d : Fin n}, c ≠ d → OnOneArc a b c d → OnOneArc c d a b := by
    intro a b c d hcd h
    simp only [OnOneArc, InOpenArc, Fin.lt_def, ne_eq, Fin.ext_iff] at *
    omega
  rcases h with ⟨i, j, hij, hji, harc, hO, hX, hl⟩ | ⟨i, j, hij, hji, harc, hO, hX, hl⟩
  · refine Or.inl ⟨i, j, hij, hji, ?_, ?_, ?_, fun c => ?_⟩
    · have := onOneArc_symm (G.O_ne_X j) harc
      simpa [hO, hX] using this
    · rw [hO, mul_assoc, Equiv.swap_mul_self, mul_one]
    · rw [hX, mul_assoc, Equiv.swap_mul_self, mul_one]
    · rw [← hl, Equiv.swap_apply_self]
  · refine Or.inr ⟨i, j, hij, hji, ?_, ?_, ?_, hl.symm⟩
    · have hne : G.O.symm j ≠ G.X.symm j := by
        intro h
        apply G.O_ne_X (G.O.symm j)
        rw [Equiv.apply_symm_apply, h, Equiv.apply_symm_apply]
      have e1 : ∀ (σ : Equiv.Perm (Fin n)) (k : Fin n),
          Equiv.symm (Equiv.swap i j * σ) k = σ.symm (Equiv.swap i j k) := fun σ k => by
        rw [Equiv.symm_apply_eq]; simp
      have := onOneArc_symm hne harc
      simpa [hO, hX, e1] using this
    · rw [hO, ← mul_assoc, Equiv.swap_mul_self, one_mul]
    · rw [hX, ← mul_assoc, Equiv.swap_mul_self, one_mul]

/-- The inverse of a labelled move is a labelled move. -/
theorem LMove.symm {D D' : (n : ℕ) × Diagram n × (Fin n → Fin l)} (h : LMove l D D') :
    LMove l D' D := by
  rcases h with ⟨n, G, G', lab, lab', rfl, rfl, h | h⟩ | ⟨n, G, G', lab, lab', h, h' | h'⟩
  · exact Or.inl ⟨n, G', G, lab', lab, rfl, rfl, Or.inl h.symm⟩
  · exact Or.inl ⟨n, G', G, lab', lab, rfl, rfl, Or.inr h.symm⟩
  · exact Or.inr ⟨n, G, G', lab, lab', h, Or.inr ⟨h'.2, h'.1⟩⟩
  · exact Or.inr ⟨n, G, G', lab, lab', h, Or.inl ⟨h'.2, h'.1⟩⟩

/-- A sequence of labelled grid moves can be run backwards. -/
theorem LMoveEquiv.symm {n m : ℕ} {G : Diagram n} {G' : Diagram m} {lab : Fin n → Fin l}
    {lab' : Fin m → Fin l} (h : G.LMoveEquiv lab G' lab') : G'.LMoveEquiv lab' G lab := by
  have key : ∀ a b : (k : ℕ) × Diagram k × (Fin k → Fin l),
      Relation.ReflTransGen (LMove l) a b → Relation.ReflTransGen (LMove l) b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih
  exact key _ _ h

/-- Forgetting the labels: a sequence of labelled grid moves is a sequence of grid moves. -/
theorem LMoveEquiv.reflTransGen_move {n m : ℕ} {G : Diagram n} {G' : Diagram m}
    {lab : Fin n → Fin l} {lab' : Fin m → Fin l} (h : G.LMoveEquiv lab G' lab') :
    Relation.ReflTransGen (fun D D' : (k : ℕ) × Diagram k => Move D.2 D'.2) ⟨n, G⟩ ⟨m, G'⟩ := by
  have key : ∀ a b : (k : ℕ) × Diagram k × (Fin k → Fin l),
      Relation.ReflTransGen (LMove l) a b →
        Relation.ReflTransGen (fun D D' : (k : ℕ) × Diagram k => Move D.2 D'.2)
          ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩ := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.tail ih hbc.move
  exact key _ _ h

end Diagram

end Grid
