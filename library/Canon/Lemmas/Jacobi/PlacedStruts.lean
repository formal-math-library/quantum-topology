import Canon.Lemmas.Jacobi.GlueStrut

/-!
# Struts with legs placed at chosen sites

The strut, and two struts side by side, with the legs placed at the sites of a skeleton by a
given family of lists. They serve as examples of mixed diagrams: chords between components of a
skeleton, struts with labelled ends, and edges from the skeleton to labelled legs.
-/

namespace Jacobi

namespace SmallDiagram

variable {S : Type}

/-- The strut `0 — 1` with its two legs placed at the sites by the lists `legs`. -/
def strutAt (legs : S → List (Fin 2)) (h1 : ∀ s, (legs s).Nodup)
    (h2 : ∀ s t, s ≠ t → (legs s).Disjoint (legs t)) (h3 : ∀ l, ∃ s, l ∈ legs s) :
    TangleDiagram S where
  V := Empty
  L := Fin 2
  graph := strut.graph
  legs := legs
  legs_nodup := h1
  legs_disjoint := h2
  legs_cover := h3
  linked_leg := fun v => v.elim

/-- The two struts `0 — 1` and `2 — 3` with their four legs placed at the sites by the lists
`legs`. -/
def strutsAt (legs : S → List (Fin 4)) (h1 : ∀ s, (legs s).Nodup)
    (h2 : ∀ s t, s ≠ t → (legs s).Disjoint (legs t)) (h3 : ∀ l, ∃ s, l ∈ legs s) :
    TangleDiagram S where
  V := Empty
  L := Fin 4
  graph := parallelChords.graph
  legs := legs
  legs_nodup := h1
  legs_disjoint := h2
  legs_cover := h3
  linked_leg := fun v => v.elim

/-- The kinds of the sites of the mixed diagrams on one interval with one label: the component
`Sum.inl ()` of the skeleton is an interval, and the label `Sum.inr ()` carries link
relations. -/
def intervalLabelKinds : Unit ⊕ Unit → SiteKind :=
  Sum.elim (fun _ => SiteKind.interval) fun _ => SiteKind.circledAsterisk

/-- The label of the mixed diagrams on one interval with one label carries link relations. -/
theorem intervalLabelKinds_inr (y : Unit) :
    intervalLabelKinds (Sum.inr y) = SiteKind.circledAsterisk :=
  rfl

/-- Two edges from the interval to labelled legs: the legs `0` and `2` lie on the interval, in
this order, and are joined to the labelled legs `1` and `3`. -/
def labelledEdges : TangleDiagram (Unit ⊕ Unit) :=
  strutsAt (Sum.elim (fun _ => [0, 2]) fun _ => [1, 3]) (by decide)
    (fun s t hst a ha hb => (by decide : ∀ (s t : Unit ⊕ Unit), s ≠ t → ∀ a : Fin 4,
      a ∈ (Sum.elim (fun _ => [0, 2]) fun _ => [1, 3] : Unit ⊕ Unit → List (Fin 4)) s →
      a ∈ (Sum.elim (fun _ => [0, 2]) fun _ => [1, 3] : Unit ⊕ Unit → List (Fin 4)) t → False)
      s t hst a ha hb) (by decide)

/-- The strut with both ends labelled, as a mixed diagram on the interval with one label. -/
def labelledStrut : TangleDiagram (Unit ⊕ Unit) :=
  strutAt (Sum.elim (fun _ => []) fun _ => [0, 1]) (by decide)
    (fun s t hst a ha hb => (by decide : ∀ (s t : Unit ⊕ Unit), s ≠ t → ∀ a : Fin 2,
      a ∈ (Sum.elim (fun _ => []) fun _ => [0, 1] : Unit ⊕ Unit → List (Fin 2)) s →
      a ∈ (Sum.elim (fun _ => []) fun _ => [0, 1] : Unit ⊕ Unit → List (Fin 2)) t → False)
      s t hst a ha hb) (by decide)

/-- The chord on the interval, as a mixed diagram without labelled legs. -/
def intervalChord : TangleDiagram (Unit ⊕ Unit) :=
  strutAt (Sum.elim (fun _ => [0, 1]) fun _ => []) (by decide)
    (fun s t hst a ha hb => (by decide : ∀ (s t : Unit ⊕ Unit), s ≠ t → ∀ a : Fin 2,
      a ∈ (Sum.elim (fun _ => [0, 1]) fun _ => [] : Unit ⊕ Unit → List (Fin 2)) s →
      a ∈ (Sum.elim (fun _ => [0, 1]) fun _ => [] : Unit ⊕ Unit → List (Fin 2)) t → False)
      s t hst a ha hb) (by decide)

/-- The kinds of the sites of the mixed diagrams on one interval with two plain labels `true`
and `false`. -/
def intervalTwoLabelKinds : Unit ⊕ Bool → SiteKind :=
  Sum.elim (fun _ => SiteKind.interval) fun _ => SiteKind.asterisk

/-- The two labels of the mixed diagrams on one interval with two labels are plain colours. -/
theorem intervalTwoLabelKinds_inr (y : Bool) :
    intervalTwoLabelKinds (Sum.inr y) = SiteKind.asterisk :=
  rfl

/-- Two edges from the interval to legs with different labels: the legs `0` and `2` lie on the
interval, in this order; the first is joined to the leg `1` with the label `true`, the second to
the leg `3` with the label `false`. -/
def twoLabelEdges : TangleDiagram (Unit ⊕ Bool) :=
  strutsAt (Sum.elim (fun _ => [0, 2]) fun b => if b then [1] else [3]) (by decide)
    (fun s t hst a ha hb => (by decide : ∀ (s t : Unit ⊕ Bool), s ≠ t → ∀ a : Fin 4,
      a ∈ (Sum.elim (fun _ => [0, 2]) fun b => if b then [1] else [3] :
        Unit ⊕ Bool → List (Fin 4)) s →
      a ∈ (Sum.elim (fun _ => [0, 2]) fun b => if b then [1] else [3] :
        Unit ⊕ Bool → List (Fin 4)) t → False) s t hst a ha hb) (by decide)

/-- The strut with one end of each of the two colours: the leg `0` has the colour `true`, the
leg `1` the colour `false`. -/
def bicolouredStrut : TangleDiagram Bool :=
  strutAt (fun b => if b then [0] else [1]) (by decide)
    (fun s t hst a ha hb => (by decide : ∀ (s t : Bool), s ≠ t → ∀ a : Fin 2,
      a ∈ (fun b => if b then [0] else [1] : Bool → List (Fin 2)) s →
      a ∈ (fun b => if b then [0] else [1] : Bool → List (Fin 2)) t → False) s t hst a ha hb)
    (by decide)

/-- The strut with both ends of the colour `true`. -/
def trueStrut : TangleDiagram Bool :=
  strutAt (fun b => if b then [0, 1] else []) (by decide)
    (fun s t hst a ha hb => (by decide : ∀ (s t : Bool), s ≠ t → ∀ a : Fin 2,
      a ∈ (fun b => if b then [0, 1] else [] : Bool → List (Fin 2)) s →
      a ∈ (fun b => if b then [0, 1] else [] : Bool → List (Fin 2)) t → False) s t hst a ha hb)
    (by decide)

end SmallDiagram

end Jacobi
