import Canon.Jacobi.SupportSpace
import Canon.Lemmas.Jacobi.SupportDiagrams

/-!
# Diagrams based on a skeleton and a set of labels

A diagram based on a skeleton and a set of labels is a chord diagram with support whose places
are the components of the skeleton and the labels. This file relates such diagrams to the chord
diagrams with support the skeleton alone, which are the diagrams without labelled univalent
vertices, and builds small diagrams from the places of their univalent vertices.
-/

namespace Jacobi

namespace ListedDiagram

variable {X Y : Type}

/-- A chord diagram with support the skeleton, as a diagram based on the skeleton and a set of
labels none of which is used. -/
def based (Y : Type) (D : ListedDiagram X) : ListedDiagram (X ⊕ Y) :=
  .ofNames D.names (graph := D.graph) (legs := Sum.elim D.legs fun _ => [])
    (legs_nodup := by
      rintro (x | y)
      · exact D.legs_nodup x
      · exact List.nodup_nil)
    (legs_disjoint := by
      rintro (x | y) (x' | y') h
      · exact D.legs_disjoint x x' fun e => h (congrArg Sum.inl e)
      · exact List.disjoint_nil_right _
      · exact List.disjoint_nil_left _
      · exact List.disjoint_nil_left _)
    (legs_cover := fun l => by
      obtain ⟨x, hx⟩ := D.legs_cover l
      exact ⟨Sum.inl x, hx⟩)

/-- A diagram based on the skeleton and a set of labels in which no univalent vertex carries a
label, as a chord diagram with support the skeleton. -/
def unbased (D : ListedDiagram (X ⊕ Y)) (h : ∀ y, D.legs (Sum.inr y) = []) :
    ListedDiagram X :=
  .ofNames D.names (graph := D.graph) (legs := fun x => D.legs (Sum.inl x))
    (legs_nodup := fun _ => D.legs_nodup _)
    (legs_disjoint := fun x x' hx => D.legs_disjoint _ _ fun e => hx (Sum.inl.inj e))
    (legs_cover := fun l => by
      obtain ⟨x | y, hs⟩ := D.legs_cover l
      · exact ⟨x, hs⟩
      · rw [h y] at hs
        exact absurd hs List.not_mem_nil)

theorem unbased_based (D : ListedDiagram X) (h : ∀ y : Y, (D.based Y).legs (Sum.inr y) = []) :
    (D.based Y).unbased h = D :=
  rfl

theorem based_unbased (D : ListedDiagram (X ⊕ Y)) (h : ∀ y, D.legs (Sum.inr y) = []) :
    (D.unbased h).based Y = D := by
  obtain ⟨T, G, legs, h1, h2, h3⟩ := D
  have hl : Sum.elim (fun x => legs (Sum.inl x)) (fun _ => []) = legs := by
    funext s
    rcases s with x | y
    · rfl
    · exact (h y).symm
  change ListedDiagram.ofNames T G (Sum.elim (fun x => legs (Sum.inl x)) fun _ => []) _ _ _ =
    ListedDiagram.ofNames T G legs h1 h2 h3
  congr 1

theorem based_fuse (D : ListedDiagram X) (p q : D.L) (hpq : p ≠ q) :
    (D.fuse p q hpq).based Y = (D.based Y).fuse p q hpq := by
  simp only [based, fuse]
  congr 1
  funext s
  rcases s with x | y <;> rfl

theorem based_permLegs (D : ListedDiagram X) (σ : Equiv.Perm D.L) :
    (D.permLegs σ).based Y = (D.based Y).permLegs σ := by
  simp only [based, permLegs]
  congr 1
  funext s
  rcases s with x | y <;> rfl

theorem based_swapSlots (D : ListedDiagram X) (v : D.V) (i j : Fin 3) :
    (D.swapSlots v i j).based Y = (D.based Y).swapSlots v i j :=
  rfl

theorem based_ihxH (D : ListedDiagram X) (v w : D.V) :
    (D.ihxH v w).based Y = (D.based Y).ihxH v w :=
  rfl

theorem based_ihxX (D : ListedDiagram X) (v w : D.V) :
    (D.ihxX v w).based Y = (D.based Y).ihxX v w :=
  rfl

theorem unbased_swapSlots (D : ListedDiagram (X ⊕ Y)) (h : ∀ y, D.legs (Sum.inr y) = [])
    (v : D.V) (i j : Fin 3) :
    (D.swapSlots v i j).unbased h = (D.unbased h).swapSlots v i j :=
  rfl

theorem unbased_ihxH (D : ListedDiagram (X ⊕ Y)) (h : ∀ y, D.legs (Sum.inr y) = [])
    (v w : D.V) : (D.ihxH v w).unbased h = (D.unbased h).ihxH v w :=
  rfl

theorem unbased_ihxX (D : ListedDiagram (X ⊕ Y)) (h : ∀ y, D.legs (Sum.inr y) = [])
    (v w : D.V) : (D.ihxX v w).unbased h = (D.unbased h).ihxX v w :=
  rfl

theorem unbased_fuse (D : ListedDiagram (X ⊕ Y)) (h : ∀ y, D.legs (Sum.inr y) = [])
    (p q : D.L) (hpq : p ≠ q) (h' : ∀ y, (D.fuse p q hpq).legs (Sum.inr y) = []) :
    (D.fuse p q hpq).unbased h' = (D.unbased h).fuse p q hpq :=
  rfl

theorem unbased_permLegs (D : ListedDiagram (X ⊕ Y)) (h : ∀ y, D.legs (Sum.inr y) = [])
    (σ : Equiv.Perm D.L) (h' : ∀ y, (D.permLegs σ).legs (Sum.inr y) = []) :
    (D.permLegs σ).unbased h' = (D.unbased h).permLegs σ :=
  rfl

theorem based_degree (D : ListedDiagram X) : (D.based Y).degree = D.degree :=
  rfl

theorem fuse_legs_eq_nil_iff (D : ListedDiagram (X ⊕ Y)) {x : X} {p q : D.L} (hpq : p ≠ q)
    (hq : q ∈ D.legs (Sum.inl x)) :
    (∀ y, (D.fuse p q hpq).legs (Sum.inr y) = []) ↔ ∀ y, D.legs (Sum.inr y) = [] := by
  refine forall_congr' fun y => ?_
  constructor
  · intro h
    refine List.eq_nil_iff_forall_not_mem.2 fun l hl => ?_
    have hlq : l ≠ q := fun e =>
      D.legs_disjoint (Sum.inl x) (Sum.inr y) (by simp) hq (e ▸ hl)
    have : (⟨l, hlq⟩ : {l : D.L // l ≠ q}) ∈ (D.fuse p q hpq).legs (Sum.inr y) :=
      List.mem_filterMap.2 ⟨l, hl, by simp [hlq]⟩
    rw [h] at this
    exact absurd this List.not_mem_nil
  · intro h
    show (D.legs (Sum.inr y)).filterMap _ = []
    rw [h]
    rfl

/-! ### Small diagrams with given places of the univalent vertices -/

/-- The diagram with dashed graph `G` on the univalent vertices `0, …, n - 1`, the vertex `i`
being put at the place `c i`; the vertices at one place are listed in increasing order. -/
def ofSites {S : Type} [DecidableEq S] {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : Diagram V (Fin n)) (c : Fin n → S) : ListedDiagram S :=
  .mk (V := V) (L := Fin n) (graph := G)
    (legs := fun s => (List.finRange n).filter fun i => c i = s)
    (legs_nodup := fun _ => (List.nodup_finRange n).filter _)
    (legs_disjoint := fun _ _ hst _ ha hb =>
      hst ((of_decide_eq_true (List.mem_filter.1 ha).2).symm.trans
        (of_decide_eq_true (List.mem_filter.1 hb).2)))
    (legs_cover := fun l => ⟨c l, List.mem_filter.2 ⟨List.mem_finRange l, decide_eq_true rfl⟩⟩)

theorem mem_ofSites_legs {S : Type} [DecidableEq S] {V : Type} [Fintype V] [DecidableEq V]
    {n : ℕ} (G : Diagram V (Fin n)) (c : Fin n → S) (i : Fin n) (s : S) :
    i ∈ (ofSites G c).legs s ↔ c i = s := by
  show i ∈ (List.finRange n).filter (fun i => c i = s) ↔ c i = s
  rw [List.mem_filter, decide_eq_true_eq]
  exact and_iff_right (List.mem_finRange i)

/-- One edge whose two ends are put at the places `s` and `t`: a chord when both are components
of the skeleton, a strut when both are labels. -/
def strutAt {S : Type} [DecidableEq S] (s t : S) : ListedDiagram S :=
  ofSites SmallDiagram.strut.graph ![s, t]

/-- One trivalent vertex whose edge in the slot `i` ends at a univalent vertex at the place
`c i`. -/
def tripodAt {S : Type} [DecidableEq S] (c : Fin 3 → S) : ListedDiagram S :=
  ofSites SmallDiagram.tripod.graph c

theorem strutAt_degree {S : Type} [DecidableEq S] (s t : S) : (strutAt s t).degree = 1 := by
  change (Fintype.card Empty + Fintype.card (Fin 2)) / 2 = 1
  simp

theorem tripodAt_degree {S : Type} [DecidableEq S] (c : Fin 3 → S) : (tripodAt c).degree = 2 := by
  change (Fintype.card Unit + Fintype.card (Fin 3)) / 2 = 2
  simp

theorem empty_degree (S : Type) : (ListedDiagram.empty S).degree = 0 := by
  change (Fintype.card Empty + Fintype.card Empty) / 2 = 0
  simp

end ListedDiagram

end Jacobi
