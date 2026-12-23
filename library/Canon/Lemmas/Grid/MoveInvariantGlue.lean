/-
A relation between marked grid diagrams that is invariant under the grid moves holds between
diagrams joined by labelled grid moves.
-/
import Canon.Lemmas.Grid.MoveInvariantStabilization

/-!
# Labelled grid moves and move-invariant relations

A labelling `lab` of the columns of a grid diagram `G` by `Fin l` is valid when it is a numbering
`e` of the components read on the columns: `e (G.comp c) = lab c`.  A relation between marked
grid diagrams that satisfies `Grid.Diagram.IsMoveInvariant` holds between two validly labelled
diagrams joined by labelled grid moves, for all markings that mark the component number `i` by
a column of label `i`:

* `Grid.Diagram.IsMoveInvariant.of_label`: two markings of a validly labelled diagram by columns
  with the labels `0, …, l - 1`;
* `Grid.Diagram.IsMoveInvariant.of_lMove`: one labelled move;
* `Grid.Diagram.IsMoveInvariant.of_lMoveEquiv`: a sequence of labelled moves.
-/

namespace Grid

namespace Diagram

open Equiv

variable {l : ℕ} {k : Type*} [CommRing k] {E : MarkedRel l}

/-! ### Markings -/

/-- **Re-marking a labelled diagram.**  A relation invariant under the grid moves holds between
two markings of a validly labelled diagram that mark the component number `i` by a column of
label `i`. -/
theorem IsMoveInvariant.of_label (hE : IsMoveInvariant k E) {n : ℕ} (G : Diagram n)
    {lab : Fin n → Fin l} (e : G.Component ≃ Fin l) (he : ∀ c, e (G.comp c) = lab c)
    {m m₂ : Fin l → Fin n} (hm : ∀ i, lab (m i) = i) (hm₂ : ∀ i, lab (m₂ i) = i)
    {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S) : E G G m m₂ e e S S :=
  hE.of_comp_eq G e (fun i => by rw [he, hm]) (fun i => by rw [he, hm₂]) hS

/-- A relation invariant under the grid moves may be followed by a change of the marking of the
second diagram. -/
theorem IsMoveInvariant.trans_label (hE : IsMoveInvariant k E) {n n' : ℕ} {G : Diagram n}
    {G' : Diagram n'} {m : Fin l → Fin n} {m₁ m' : Fin l → Fin n'} {e : G.Component ≃ Fin l}
    {e' : G'.Component ≃ Fin l} {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB n' → ℤˣ}
    (h : E G G' m m₁ e e' S S') {lab' : Fin n' → Fin l} (he' : ∀ c, e' (G'.comp c) = lab' c)
    (hm₁ : ∀ i, lab' (m₁ i) = i) (hm' : ∀ i, lab' (m' i) = i) (hS' : IsSignFunction k S') :
    E G G' m m' e e' S S' :=
  hE.trans h (hE.of_label G' e' he' hm₁ hm' hS') (fun i => by rw [he', hm₁]) hS'

/-! ### The moves -/

/-- **A labelled cyclic permutation.** -/
theorem IsMoveInvariant.of_isLabelledCyclicPermutation (hE : IsMoveInvariant k E) {n : ℕ}
    {G G' : Diagram n} {lab lab' : Fin n → Fin l} (h : G.IsLabelledCyclicPermutation lab G' lab')
    (e : G.Component ≃ Fin l) (he : ∀ c, e (G.comp c) = lab c)
    (e' : G'.Component ≃ Fin l) (he' : ∀ c, e' (G'.comp c) = lab' c)
    (m : Fin l → Fin n) (hm : ∀ i, lab (m i) = i) (m' : Fin l → Fin n)
    (hm' : ∀ i, lab' (m' i) = i) {S S' : EmptyRectB n → ℤˣ}
    (hS : IsSignFunction k S) (hS' : IsSignFunction k S') :
    E G G' m m' e e' S S' := by
  obtain ⟨a, b, hO, hX, hl⟩ := h
  refine hE.trans_label (hE.of_finCycle a b hO hX m e e' (fun c => ?_)
    (fun i => by rw [he, hm]) hS hS') he' (fun i => ?_) hm' hS'
  · rw [he', he, hl]
  · rw [hl, Function.comp_apply, Equiv.apply_symm_apply, hm]

/-- **A labelled commutation**, of two columns or of two rows. -/
theorem IsMoveInvariant.of_isLabelledCommutation (hE : IsMoveInvariant k E) {n : ℕ}
    {G G' : Diagram n} {lab lab' : Fin n → Fin l} (h : G.IsLabelledCommutation lab G' lab')
    (e : G.Component ≃ Fin l) (he : ∀ c, e (G.comp c) = lab c)
    (e' : G'.Component ≃ Fin l) (he' : ∀ c, e' (G'.comp c) = lab' c)
    (m : Fin l → Fin n) (hm : ∀ i, lab (m i) = i) (m' : Fin l → Fin n)
    (hm' : ∀ i, lab' (m' i) = i) {S S' : EmptyRectB n → ℤˣ}
    (hS : IsSignFunction k S) (hS' : IsSignFunction k S') :
    E G G' m m' e e' S S' := by
  have hme : ∀ i, e (G.comp (m i)) = i := fun i => by rw [he, hm]
  rcases h with ⟨i, j, hij, hji, harc, hO, hX, hl⟩ | ⟨i, j, hij, hji, harc, hO, hX, hl⟩
  · have hij' : (i : ℕ) + 1 = j := le_antisymm (Nat.succ_le_of_lt hij) hji
    refine hE.trans_label (hE.of_swap hij' harc hO hX e e' (fun c => ?_) hme hS hS') he'
      (fun a => ?_) hm' hS'
    · rw [he', he, hl]
    · rw [Function.comp_apply, hl, hm]
  · have hij' : (i : ℕ) + 1 = j := le_antisymm (Nat.succ_le_of_lt hij) hji
    subst hl
    refine hE.trans_label (hE.of_rowSwap hij' harc hO hX e e' (fun c => ?_) hme hS hS') he'
      hm hm' hS'
    rw [he', he]

/-- **A labelled stabilization.** -/
theorem IsMoveInvariant.of_isLabelledStabilization (hE : IsMoveInvariant k E) {n : ℕ}
    {G : Diagram n} {G' : Diagram n.succ} {lab : Fin n → Fin l} {lab' : Fin n.succ → Fin l}
    (h : G.IsLabelledStabilization lab G' lab')
    (e : G.Component ≃ Fin l) (he : ∀ c, e (G.comp c) = lab c)
    (e' : G'.Component ≃ Fin l) (he' : ∀ c, e' (G'.comp c) = lab' c)
    (m : Fin l → Fin n) (hm : ∀ i, lab (m i) = i) (m' : Fin l → Fin n.succ)
    (hm' : ∀ i, lab' (m' i) = i) {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB n.succ → ℤˣ}
    (hS : IsSignFunction k S) (hS' : IsSignFunction k S') :
    E G G' m m' e e' S S' := by
  obtain ⟨j, p, rO, rX, hr, hc, hO, hX, hOp, hXp, hlab, -⟩ := h
  refine hE.trans_label (hE.of_stabilization hr hc hO hX hOp hXp e e' (fun c => ?_)
    (fun i => by rw [he, hm]) hS hS') he' (fun i => ?_) hm' hS'
  · rw [he', he, hlab]
  · rw [Function.comp_apply, hlab, hm]

/-- **One labelled move.**  A relation invariant under the grid moves holds between two validly
labelled diagrams that differ by a labelled grid move, for all markings of the two diagrams that
mark the component number `i` by a column of label `i`, and all signs that can serve. -/
theorem IsMoveInvariant.of_lMove (hE : IsMoveInvariant k E)
    {D D' : (n : ℕ) × Diagram n × (Fin n → Fin l)} (h : LMove l D D')
    (e : D.2.1.Component ≃ Fin l) (he : ∀ c, e (D.2.1.comp c) = D.2.2 c)
    (e' : D'.2.1.Component ≃ Fin l) (he' : ∀ c, e' (D'.2.1.comp c) = D'.2.2 c)
    (m : Fin l → Fin D.1) (hm : ∀ i, D.2.2 (m i) = i)
    (m' : Fin l → Fin D'.1) (hm' : ∀ i, D'.2.2 (m' i) = i)
    {S : EmptyRectB D.1 → ℤˣ} {S' : EmptyRectB D'.1 → ℤˣ}
    (hS : IsSignFunction k S) (hS' : IsSignFunction k S') :
    E D.2.1 D'.2.1 m m' e e' S S' := by
  rcases h with ⟨n, G, G', lab, lab', rfl, rfl, h | h⟩ | ⟨n, G, G', lab, lab', h, h' | h'⟩
  · exact hE.of_isLabelledCyclicPermutation h e he e' he' m hm m' hm' hS hS'
  · exact hE.of_isLabelledCommutation h e he e' he' m hm m' hm' hS hS'
  · obtain ⟨rfl, rfl⟩ := h'
    exact hE.of_isLabelledStabilization h e he e' he' m hm m' hm' hS hS'
  · obtain ⟨rfl, rfl⟩ := h'
    exact hE.symm (hE.of_isLabelledStabilization h e' he' e he m' hm' m hm hS' hS)

/-- A sequence of labelled moves between labelled diagrams of any grid numbers: a relation
invariant under the grid moves holds between the two diagrams. -/
theorem IsMoveInvariant.of_reflTransGen (hE : IsMoveInvariant k E)
    {D D' : (n : ℕ) × Diagram n × (Fin n → Fin l)} (h : Relation.ReflTransGen (LMove l) D D')
    (e : D.2.1.Component ≃ Fin l) (he : ∀ c, e (D.2.1.comp c) = D.2.2 c)
    (m : Fin l → Fin D.1) (hm : ∀ i, D.2.2 (m i) = i)
    {S : EmptyRectB D.1 → ℤˣ} (hS : IsSignFunction k S)
    (e' : D'.2.1.Component ≃ Fin l) (he' : ∀ c, e' (D'.2.1.comp c) = D'.2.2 c)
    (m' : Fin l → Fin D'.1) (hm' : ∀ i, D'.2.2 (m' i) = i)
    {S' : EmptyRectB D'.1 → ℤˣ} (hS' : IsSignFunction k S') :
    E D.2.1 D'.2.1 m m' e e' S S' := by
  induction h with
  | refl =>
    obtain rfl := D.2.1.equiv_eq_of_label he he'
    have hme' : ∀ i, e (D.2.1.comp (m' i)) = i := fun i => by rw [he, hm']
    exact hE.trans (hE.of_label D.2.1 e he hm hm' hS)
      (hE.of_isSignFunction D.2.1 m' e hme' hS hS') hme' hS
  | @tail B C _ hBC ih =>
    obtain ⟨eB, heB⟩ := hBC.symm.exists_equiv e' he'
    obtain ⟨mB, hmB⟩ := B.2.1.exists_marking eB heB
    obtain ⟨T⟩ := nonempty_signAssignment B.1
    exact hE.trans (ih eB heB mB hmB (T.isSignFunction k))
      (hE.of_lMove hBC eB heB e' he' mB hmB m' hm' (T.isSignFunction k) hS')
      (fun i => by rw [heB, hmB]) (T.isSignFunction k)

/-- **A sequence of labelled moves.**  A relation invariant under the grid moves holds between
two validly labelled diagrams joined by labelled grid moves, for all markings that mark the
component number `i` by a column of label `i`, and all signs that can serve. -/
theorem IsMoveInvariant.of_lMoveEquiv {k : Type*} [CommRing k] {E : MarkedRel l}
    (hE : IsMoveInvariant k E) {n n' : ℕ} {G : Diagram n} {G' : Diagram n'}
    {lab : Fin n → Fin l} {lab' : Fin n' → Fin l} (h : G.LMoveEquiv lab G' lab')
    (e : G.Component ≃ Fin l) (he : ∀ c, e (G.comp c) = lab c)
    (e' : G'.Component ≃ Fin l) (he' : ∀ c, e' (G'.comp c) = lab' c)
    (m : Fin l → Fin n) (hm : ∀ i, lab (m i) = i)
    (m' : Fin l → Fin n') (hm' : ∀ i, lab' (m' i) = i)
    {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB n' → ℤˣ}
    (hS : IsSignFunction k S) (hS' : IsSignFunction k S') :
    E G G' m m' e e' S S' :=
  hE.of_reflTransGen (D := ⟨n, G, lab⟩) (D' := ⟨n', G', lab'⟩) h e he m hm hS e' he' m' hm' hS'

end Diagram

end Grid
