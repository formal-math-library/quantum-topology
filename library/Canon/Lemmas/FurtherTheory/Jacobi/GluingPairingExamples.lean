import Canon.Jacobi.TangleLift
import Canon.Lemmas.Jacobi.PlacedStruts
import Canon.Lemmas.Jacobi.StrandChordDiagrams
import Canon.Lemmas.Jacobi.VertexFree
import Mathlib.Data.Fintype.Sum

/-!
# Diagrams that exercise the gluing of legs

Small mixed and open diagrams whose pairing needs each part of the gluing: a tripod carried along
three edges, which keeps its cyclic order; a chain of edges through two struts; a component left
without a leg on the skeleton; two components side by side; and four edges whose ends on the
skeleton keep their order. A linear functional sees the strut with both ends at labels.
-/

noncomputable section

namespace FurtherTheory.GluingPairing

open Jacobi Jacobi.SmallDiagram

/-- All sites are plain colours. -/
abbrev plainKinds (S : Type) : S → SiteKind := fun _ => SiteKind.asterisk

/-- A diagram without trivalent vertices, given by the exchange `p` of the two ends of each edge
and by the lists of legs at the sites. -/
abbrev edgesAt {S L : Type} [Fintype L] [DecidableEq L] (p : L → L) (hp : ∀ l, p (p l) = l)
    (hp' : ∀ l, p l ≠ l) (legs : S → List L) (h1 : ∀ s, (legs s).Nodup)
    (h2 : ∀ s t, ∀ a ∈ legs s, a ∈ legs t → s = t) (h3 : ∀ l, ∃ s, l ∈ legs s) :
    TangleDiagram S where
  V := Empty
  L := L
  graph :=
    { pair := Equiv.sumCongr (Equiv.refl _) (Function.Involutive.toPerm p hp)
      pair_pair := by
        rintro (⟨v, _⟩ | l)
        · exact v.elim
        · exact congrArg Sum.inr (hp l)
      pair_ne := by
        rintro (⟨v, _⟩ | l)
        · exact v.elim
        · exact fun e => hp' l (Sum.inr_injective e) }
  legs := legs
  legs_nodup := h1
  legs_disjoint := fun s t hst a ha hb => hst (h2 s t a ha hb)
  legs_cover := h3
  linked_leg := fun v => v.elim

/-- Three edges from three colours to three labels, the colour `i` to the label `i`. -/
abbrev tripodEdges : TangleDiagram (Fin 3 ⊕ Fin 3) :=
  edgesAt Sum.swap Sum.swap_swap (by decide) (fun t => [t]) List.nodup_singleton
    (fun _ _ _ ha hb => (List.mem_singleton.mp ha).symm.trans (List.mem_singleton.mp hb))
    fun l => ⟨l, List.mem_singleton_self l⟩

/-- Two edges from the interval to labelled legs and a strut with both ends at the label. -/
abbrev edgesAndLabelledStrut : TangleDiagram (Unit ⊕ Unit) :=
  edgesAt (![1, 0, 3, 2, 5, 4] : Fin 6 → Fin 6) (by decide) (by decide)
    (Sum.elim (fun _ => [0, 2]) fun _ => [1, 3, 4, 5]) (by decide) (by decide) (by decide)

/-- The four labelled legs of `edgesAndLabelledStrut`. -/
abbrev chainLegs : Fin 4 ↪ Fin 6 :=
  ⟨(![1, 3, 4, 5] : Fin 4 → Fin 6),
    (by decide : Function.Injective (![1, 3, 4, 5] : Fin 4 → Fin 6))⟩

/-- Two edges from one colour to two different labels, beside a strut at that colour. -/
abbrev edgesAndColouredStrut : TangleDiagram (Unit ⊕ Bool) :=
  edgesAt (![1, 0, 3, 2, 5, 4] : Fin 6 → Fin 6) (by decide) (by decide)
    (Sum.elim (fun _ => [0, 2, 4, 5]) fun b => if b then [1] else [3]) (by decide) (by decide)
    (by decide)

/-- The two labelled legs of `edgesAndColouredStrut`, the leg labelled `true` first. -/
abbrev colouredLegs : Fin 2 ↪ Fin 6 :=
  ⟨(![1, 3] : Fin 2 → Fin 6), (by decide : Function.Injective (![1, 3] : Fin 2 → Fin 6))⟩

/-- Four edges from the interval to labels, met along the interval in the order `true`, `false`,
`true`, `false`. -/
abbrev alternatingEdges : TangleDiagram (Unit ⊕ Bool) :=
  edgesAt (![1, 0, 3, 2, 5, 4, 7, 6] : Fin 8 → Fin 8) (by decide) (by decide)
    (Sum.elim (fun _ => [0, 2, 4, 6]) fun b => if b then [1, 5] else [3, 7]) (by decide)
    (by decide) (by decide)

/-- The four labelled legs of `alternatingEdges`, those labelled `true` first. -/
abbrev alternatingLegs : Fin 4 ↪ Fin 8 :=
  ⟨(![1, 5, 3, 7] : Fin 4 → Fin 8),
    (by decide : Function.Injective (![1, 5, 3, 7] : Fin 4 → Fin 8))⟩

/-- Two struts, one with both ends `true` and one with both ends `false`. -/
abbrev sameColourStruts : TangleDiagram Bool :=
  edgesAt (![1, 0, 3, 2] : Fin 4 → Fin 4) (by decide) (by decide)
    (fun b => if b then [0, 1] else [2, 3]) (by decide) (by decide) (by decide)

/-- Two struts of one colour. -/
abbrev openStrutPair : TangleDiagram Unit :=
  edgesAt (![1, 0, 3, 2] : Fin 4 → Fin 4) (by decide) (by decide) (fun _ => [0, 1, 2, 3])
    (by decide) (by decide) (by decide)

/-- The strut with one end of each of two colours. -/
abbrev openBicolouredStrut : TangleDiagram Bool :=
  edgesAt (![1, 0] : Fin 2 → Fin 2) (by decide) (by decide) (fun b => if b then [0] else [1])
    (by decide) (by decide) (by decide)

/-- The tripod of one colour with the leg `i` in slot `i`. -/
abbrev openTripod : TangleDiagram Unit where
  V := Unit
  L := Fin 3
  graph :=
    { pair := (Equiv.sumCongr (Equiv.punitProd (Fin 3)) (Equiv.punitProd (Fin 3)).symm).trans
        (Equiv.sumComm _ _)
      pair_pair := by rintro (⟨v, i⟩ | l) <;> rfl
      pair_ne := by rintro (⟨v, i⟩ | l) <;> simp }
  legs := fun _ => [0, 1, 2]
  legs_nodup := fun _ => by decide
  legs_disjoint := fun s t h => absurd (Subsingleton.elim s t) h
  legs_cover := fun l => ⟨(), by fin_cases l <;> simp⟩
  linked_leg := fun _ => ⟨0, Relation.ReflTransGen.single ⟨Sum.inl ((), 0), rfl, rfl⟩⟩

/-- The graph of a chord `0 — 1` beside a tripod with the legs `2`, `3`, `4` in its slots. -/
abbrev chordAndTripodGraph : Diagram Unit (Fin 5) where
  pair := Function.Involutive.toPerm
    (fun x : HalfEdge Unit (Fin 5) => match x with
      | Sum.inl (_, i) => Sum.inr (Fin.natAdd 2 i)
      | Sum.inr l => ![Sum.inr 1, Sum.inr 0, Sum.inl ((), 0), Sum.inl ((), 1), Sum.inl ((), 2)] l)
    (by unfold Function.Involutive; decide)
  pair_pair := by decide
  pair_ne := by decide

/-- The chord on the interval beside a tripod all three of whose legs are labelled. -/
abbrev chordAndLabelledTripod : TangleDiagram (Unit ⊕ Unit) where
  V := Unit
  L := Fin 5
  graph := chordAndTripodGraph
  legs := Sum.elim (fun _ => [0, 1]) fun _ => [2, 3, 4]
  legs_nodup := by decide
  legs_disjoint := fun s t hst a ha hb => (by decide : ∀ (s t : Unit ⊕ Unit), s ≠ t →
    ∀ a : Fin 5, a ∈ (Sum.elim (fun _ => [0, 1]) fun _ => [2, 3, 4] :
      Unit ⊕ Unit → List (Fin 5)) s →
    a ∈ (Sum.elim (fun _ => [0, 1]) fun _ => [2, 3, 4] : Unit ⊕ Unit → List (Fin 5)) t → False)
    s t hst a ha hb
  legs_cover := by decide
  linked_leg := fun _ => ⟨2, Relation.ReflTransGen.single ⟨Sum.inl ((), 0), rfl, rfl⟩⟩

/-- The three labelled legs of `chordAndLabelledTripod`. -/
abbrev tripodLegs : Fin 3 ↪ Fin 5 :=
  ⟨(![2, 3, 4] : Fin 3 → Fin 5), (by decide : Function.Injective (![2, 3, 4] : Fin 3 → Fin 5))⟩

variable {S Y : Type}

/-- A mixed diagram is one strut with both ends at labels. -/
def IsLabelledStrut (D : TangleDiagram (S ⊕ Y)) : Prop :=
  Fintype.card D.V = 0 ∧ Fintype.card D.L = 2 ∧ ∀ s, D.numLegs (Sum.inl s) = 0

open Classical in
/-- The linear functional that is `1` on a strut with both ends at labels and `0` on every other
diagram. -/
def labelledStrutCoeff (k : Type*) [CommRing k] (κ : S ⊕ Y → SiteKind) :
    TangleSpace k κ →ₗ[k] k :=
  TangleSpace.lift (fun D => if IsLabelledStrut D then 1 else 0)
    (fun D E h => by
      have hn : ∀ t, E.numLegs t = D.numLegs t := fun t => by
        obtain ⟨f, g, -, hl⟩ := h
        exact (SiteKind.SameLegs.perm (hl t)).length_eq.trans (List.length_map _)
      obtain ⟨f, g, -, -⟩ := h
      simp only [IsLabelledStrut, hn, Fintype.card_congr f, Fintype.card_congr g])
    (fun D v i j _ => by
      have hv : Fintype.card D.V ≠ 0 := (Fintype.card_pos_iff.mpr ⟨v⟩).ne'
      have hv' : Fintype.card (D.swapSlots v i j).V ≠ 0 := hv
      rw [if_neg (fun h => hv h.1), if_neg (fun h => hv' h.1), neg_zero])
    (fun D v w hD _ => by
      have hv : Fintype.card D.V ≠ 0 := (Fintype.card_pos_iff.mpr ⟨v⟩).ne'
      have h1 : Fintype.card (D.ihxSwap v w 1 hD (by decide)).V ≠ 0 := hv
      have h2 : Fintype.card (D.ihxSwap v w 2 hD (by decide)).V ≠ 0 := hv
      rw [if_neg (fun h => hv h.1), if_neg (fun h => h1 h.1), if_neg (fun h => h2 h.1), add_zero])
    (fun D s l₁ l₂ p q hpq _ _ => by
      have hv : Fintype.card (D.fuse p q hpq).V ≠ 0 :=
        (Fintype.card_pos_iff.mpr ⟨(none : Option D.V)⟩).ne'
      have e : IsLabelledStrut (D.permLegs (Equiv.swap p q)) ↔ IsLabelledStrut D := by
        refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun s => ?_))
        rw [show (D.permLegs (Equiv.swap p q)).numLegs (Sum.inl s) = D.numLegs (Sum.inl s) from
          List.length_map _]
      rw [if_neg (fun h => hv h.1), if_congr e rfl rfl, sub_self])
    (fun D s ℓ _ _ => by
      refine Finset.sum_eq_zero fun v _ => ?_
      have hv : Fintype.card (D.fuse v.1 ℓ v.2).V ≠ 0 :=
        (Fintype.card_pos_iff.mpr ⟨(none : Option D.V)⟩).ne'
      by_cases hm : v.1 ∈ D.legs s
      · rw [if_pos hm, if_neg (fun h => hv h.1)]
      · rw [if_neg hm])

open Classical in
/-- The value of `labelledStrutCoeff` on the class of a diagram. -/
theorem labelledStrutCoeff_of (k : Type*) [CommRing k] (κ : S ⊕ Y → SiteKind)
    (D : TangleDiagram (S ⊕ Y)) :
    labelledStrutCoeff k κ (TangleSpace.of k κ D) = if IsLabelledStrut D then 1 else 0 :=
  TangleSpace.lift_of _ _ _ _ _ _ D

end FurtherTheory.GluingPairing

end
