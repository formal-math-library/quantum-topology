import Canon.Lemmas.Links3.Proofs.Diagram.SplitUnion
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.SplitDiagram
import Canon.Published3.Diagram.SplitDiagram

/-!
# Split diagrams

The official way to see an oriented link diagram `U` as the disjoint union of two others,
`Published3.SplitDiagram`, matches the ends of strands at the crossings and the circles without
crossings. The proofs match the crossings and count the circles. When the diagrams are written with
the slot `0` of every crossing where the lower strand comes in, the official data are the data of
the proofs together with a matching of the circles that keeps their directions.

## Main results

* `Published3.Links.SplitDiagram.split`: the data of the proofs that official data give.
* `Published3.Links.SplitDiagram.splitEquiv`: official data are data of the proofs with a matching
  of the circles.
* `Published3.Links.SplitDiagram.split_union`: the split union of two diagrams gives their union in
  the proofs, with the same parts.
-/

namespace Published3.Links.SplitDiagram

open Diagram Diagram.PD

section Slots

variable {P Q : PD} (o : P.Orientation) (o' : Q.Orientation)

/-- The dart at the next slot of a crossing is the next dart counterclockwise. -/
theorem slotDart_add_one (x : Fin P.numCrossings × Fin 4) :
    P.slotDart o (x.1, x.2 + 1) = P.rot (P.slotDart o x) := by
  refine Prod.ext rfl ?_
  show P.underInPos o x.1 + (ZMod.finEquiv 4) (x.2 + 1) =
    P.underInPos o x.1 + (ZMod.finEquiv 4) x.2 + 1
  rw [map_add, map_one, add_assoc]

variable {o o'}

/-- A map of the ends of strands that keeps the order at the crossings, the over strands and the
directions sends every slot to the same slot of some crossing. -/
theorem apply_slotDart {f : P.Dart → Q.Dart} (hrot : ∀ d, Q.rot (f d) = f (P.rot d))
    (hover : ∀ d, Q.isOver (f d) = P.isOver d) (hout : ∀ d, o'.out (f d) = o.out d)
    (x : Fin P.numCrossings × Fin 4) :
    f (P.slotDart o x) = Q.slotDart o' ((f (P.slotDart o (x.1, 0))).1, x.2) := by
  obtain ⟨c, t⟩ := x
  have h0 : f (P.slotDart o (c, 0)) = Q.slotDart o' ((f (P.slotDart o (c, 0))).1, 0) := by
    obtain ⟨⟨c', t⟩, ht⟩ := (Q.slotDart o').surjective (f (P.slotDart o (c, 0)))
    have h1 := hout (P.slotDart o (c, 0))
    have h2 := hover (P.slotDart o (c, 0))
    rw [← ht, out_slotDart, out_slotDart] at h1
    rw [← ht, isOver_slotDart, isOver_slotDart] at h2
    obtain rfl : t = 0 := by
      have key : ∀ (u : Fin 4) (p q : Bool),
          ![false, p, true, !p] u = ![false, q, true, !q] 0 →
          decide (u = 1 ∨ u = 3) = decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) → u = 0 := by
        decide
      exact key t _ _ h1 h2
    rw [← ht]
    rfl
  have step : ∀ u : Fin 4, f (P.slotDart o (c, u)) =
      Q.slotDart o' ((f (P.slotDart o (c, 0))).1, u) → f (P.slotDart o (c, u + 1)) =
      Q.slotDart o' ((f (P.slotDart o (c, 0))).1, u + 1) := fun u hu => by
    rw [slotDart_add_one o (c, u), ← hrot, hu, ← slotDart_add_one o' (_, u)]
  fin_cases t
  exacts [h0, step 0 h0, step 1 (step 0 h0), step 2 (step 1 (step 0 h0))]

end Slots

variable {U X Y : Σ D : PD, D.Orientation}

/-- An oriented diagram written with the slot `0` of every crossing where the lower strand comes
in. -/
abbrev code (Z : Σ D : PD, D.Orientation) : Canon.LinkDiagram := Z.1.toLinkDiagram Z.2

variable (s : SplitDiagram U X Y)

/-- The matching of the slots that official data give. -/
def slots : (Fin X.1.numCrossings × Fin 4) ⊕ (Fin Y.1.numCrossings × Fin 4) ≃
    Fin U.1.numCrossings × Fin 4 :=
  (Equiv.sumCongr (X.1.slotDart X.2) (Y.1.slotDart Y.2)).trans
    (s.dart.trans (U.1.slotDart U.2).symm)

/-- Slots of the first part go to the same slots of their crossings. -/
theorem slots_inl (x : Fin X.1.numCrossings × Fin 4) :
    slots s (.inl x) = ((slots s (.inl (x.1, 0))).1, x.2) := by
  refine (U.1.slotDart U.2).injective ?_
  have h := apply_slotDart (o := X.2) (o' := U.2) (f := fun d => s.dart (.inl d))
    (fun d => s.rot_dart (.inl d)) (fun d => s.isOver_dart (.inl d))
    (fun d => s.out_dart (.inl d)) x
  exact ((U.1.slotDart U.2).apply_symm_apply _).trans h

/-- Slots of the second part go to the same slots of their crossings. -/
theorem slots_inr (x : Fin Y.1.numCrossings × Fin 4) :
    slots s (.inr x) = ((slots s (.inr (x.1, 0))).1, x.2) := by
  refine (U.1.slotDart U.2).injective ?_
  have h := apply_slotDart (o := Y.2) (o' := U.2) (f := fun d => s.dart (.inr d))
    (fun d => s.rot_dart (.inr d)) (fun d => s.isOver_dart (.inr d))
    (fun d => s.out_dart (.inr d)) x
  exact ((U.1.slotDart U.2).apply_symm_apply _).trans h

/-- The matching of the crossings that official data give. -/
def crossings : Fin X.1.numCrossings ⊕ Fin Y.1.numCrossings ≃ Fin U.1.numCrossings where
  toFun := Sum.elim (fun c => (slots s (.inl (c, 0))).1) fun c => (slots s (.inr (c, 0))).1
  invFun c := ((slots s).symm (c, 0)).map Prod.fst Prod.fst
  left_inv := by
    rintro (c | c)
    · have h := slots_inl s (c, 0)
      show ((slots s).symm ((slots s (.inl (c, 0))).1, 0)).map Prod.fst Prod.fst = _
      rw [← h, Equiv.symm_apply_apply]
      rfl
    · have h := slots_inr s (c, 0)
      show ((slots s).symm ((slots s (.inr (c, 0))).1, 0)).map Prod.fst Prod.fst = _
      rw [← h, Equiv.symm_apply_apply]
      rfl
  right_inv c := by
    beta_reduce
    obtain ⟨x | x, hx⟩ := (slots s).surjective (c, 0)
    · rw [← hx, Equiv.symm_apply_apply]
      show (slots s (.inl (x.1, 0))).1 = c
      rw [slots_inl] at hx
      exact congrArg Prod.fst hx
    · rw [← hx, Equiv.symm_apply_apply]
      show (slots s (.inr (x.1, 0))).1 = c
      rw [slots_inr] at hx
      exact congrArg Prod.fst hx

/-- The matching of the slots keeps the edges. -/
theorem edge_slots (x) : (code U).edge (slots s x) =
    slots s (Sum.map (code X).edge (code Y).edge x) := by
  refine (U.1.slotDart U.2).injective ?_
  have h₁ := U.1.slotDart_toLinkDiagram_edge U.2 (slots s x)
  have h₂ : ∀ y, U.1.slotDart U.2 (slots s y) =
      s.dart (Sum.map (X.1.slotDart X.2) (Y.1.slotDart Y.2) y) := fun y => by
    refine ((U.1.slotDart U.2).apply_symm_apply _).trans ?_
    cases y <;> rfl
  rw [h₁, h₂, h₂, s.edge_dart]
  rcases x with x | x
  · exact congrArg (fun d => s.dart (.inl d)) (X.1.slotDart_toLinkDiagram_edge X.2 x).symm
  · exact congrArg (fun d => s.dart (.inr d)) (Y.1.slotDart_toLinkDiagram_edge Y.2 x).symm

/-- The matching of the crossings keeps the signs. -/
theorem isPositive_crossings (c) : (code U).isPositive (crossings s c) =
    Sum.elim (code X).isPositive (code Y).isPositive c := by
  have h : ∀ y, U.2.out (U.1.slotDart U.2 (slots s y)) =
      Sum.elim X.2.out Y.2.out (Sum.map (X.1.slotDart X.2) (Y.1.slotDart Y.2) y) := fun y => by
    rw [← s.out_dart]
    refine congrArg U.2.out (((U.1.slotDart U.2).apply_symm_apply _).trans ?_)
    cases y <;> rfl
  rcases c with c | c
  · have h₁ := h (.inl (c, 1))
    rw [out_slotDart, slots_inl] at h₁
    exact h₁.trans (out_slotDart X.1 X.2 (c, 1))
  · have h₁ := h (.inr (c, 1))
    rw [out_slotDart, slots_inr] at h₁
    exact h₁.trans (out_slotDart Y.1 Y.2 (c, 1))

/-- **Split diagrams.**  Official data that show `U` as the disjoint union of `X` and `Y` give data
of the proofs, with the same matching of the crossings. -/
def split : Canon.LinkDiagram.Split (code U) (code X) (code Y) where
  crossingEquiv := crossings s
  numFreeCircles_eq := by
    have h := Fintype.card_congr s.circle
    simpa using h.symm
  left := .of_edge ((crossings s).injective.comp Sum.inl_injective)
    (fun c => isPositive_crossings s (.inl c))
    fun x => (congrArg (code U).edge (slots_inl s x)).symm.trans
      ((edge_slots s (.inl x)).trans (slots_inl s _))
  right := .of_edge ((crossings s).injective.comp Sum.inr_injective)
    (fun c => isPositive_crossings s (.inr c))
    fun x => (congrArg (code U).edge (slots_inr s x)).symm.trans
      ((edge_slots s (.inr x)).trans (slots_inr s _))

/-- The matching of the ends of strands that data of the proofs give. -/
def dartOfSplit (h : Canon.LinkDiagram.Split (code U) (code X) (code Y)) :
    X.1.Dart ⊕ Y.1.Dart ≃ U.1.Dart :=
  (Equiv.sumCongr (X.1.slotDart X.2) (Y.1.slotDart Y.2)).symm.trans
    (h.slotEquiv'.trans (U.1.slotDart U.2))

/-- The matching of the ends of strands sends the ends at the slots to the ends at the matching
slots. -/
theorem dartOfSplit_apply (h : Canon.LinkDiagram.Split (code U) (code X) (code Y)) (x) :
    dartOfSplit h (Sum.map (X.1.slotDart X.2) (Y.1.slotDart Y.2) x) =
      U.1.slotDart U.2 (h.slotEquiv' x) :=
  congrArg (fun y => U.1.slotDart U.2 (h.slotEquiv' y))
    ((Equiv.sumCongr (X.1.slotDart X.2) (Y.1.slotDart Y.2)).symm_apply_apply x)

/-- Data of the proofs and a matching of the circles that keeps their directions give official
data. -/
def ofSplit (h : Canon.LinkDiagram.Split (code U) (code X) (code Y))
    (κ : Fin X.1.loops ⊕ Fin Y.1.loops ≃ Fin U.1.loops)
    (hκ : ∀ k, U.2.loopDir (κ k) = Sum.elim X.2.loopDir Y.2.loopDir k) : SplitDiagram U X Y where
  dart := dartOfSplit h
  circle := κ
  rot_dart d := by
    obtain ⟨x, rfl⟩ := (Equiv.sumCongr (X.1.slotDart X.2) (Y.1.slotDart Y.2)).surjective d
    refine (congrArg U.1.rot (dartOfSplit_apply h x)).trans ((slotDart_add_one U.2 _).symm.trans ?_)
    rcases x with x | x
    · refine (dartOfSplit_apply h (.inl (x.1, x.2 + 1))).symm.trans ?_
      exact congrArg (fun d => dartOfSplit h (.inl d)) (slotDart_add_one X.2 x)
    · refine (dartOfSplit_apply h (.inr (x.1, x.2 + 1))).symm.trans ?_
      exact congrArg (fun d => dartOfSplit h (.inr d)) (slotDart_add_one Y.2 x)
  edge_dart d := by
    obtain ⟨x, rfl⟩ := (Equiv.sumCongr (X.1.slotDart X.2) (Y.1.slotDart Y.2)).surjective d
    refine (congrArg U.1.edge (dartOfSplit_apply h x)).trans ?_
    refine (U.1.slotDart_toLinkDiagram_edge U.2 _).symm.trans ?_
    refine (congrArg (U.1.slotDart U.2) (h.slotEquiv'_edge x).symm).trans ?_
    refine (dartOfSplit_apply h _).symm.trans (congrArg (dartOfSplit h) ?_)
    rcases x with x | x
    · exact congrArg Sum.inl (X.1.slotDart_toLinkDiagram_edge X.2 x)
    · exact congrArg Sum.inr (Y.1.slotDart_toLinkDiagram_edge Y.2 x)
  isOver_dart d := by
    obtain ⟨x, rfl⟩ := (Equiv.sumCongr (X.1.slotDart X.2) (Y.1.slotDart Y.2)).surjective d
    refine (congrArg U.1.isOver (dartOfSplit_apply h x)).trans
      ((U.1.isOver_slotDart U.2 _).trans ?_)
    rcases x with x | x
    · exact (X.1.isOver_slotDart X.2 x).symm
    · exact (Y.1.isOver_slotDart Y.2 x).symm
  out_dart d := by
    obtain ⟨x, rfl⟩ := (Equiv.sumCongr (X.1.slotDart X.2) (Y.1.slotDart Y.2)).surjective d
    refine (congrArg U.2.out (dartOfSplit_apply h x)).trans ((U.1.out_slotDart U.2 _).trans ?_)
    rcases x with x | x
    · refine Eq.trans ?_ (X.1.out_slotDart X.2 x).symm
      exact congrArg (fun b : Bool => (![false, b, true, !b] : Fin 4 → Bool) x.2)
        (h.left.isPositive_eq x.1)
    · refine Eq.trans ?_ (Y.1.out_slotDart Y.2 x).symm
      exact congrArg (fun b : Bool => (![false, b, true, !b] : Fin 4 → Bool) x.2)
        (h.right.isPositive_eq x.1)
  loopDir_circle := hκ

/-- Data of the proofs are determined by the matching of the crossings. -/
theorem split_ext {U D D' : Canon.LinkDiagram} {h h' : Canon.LinkDiagram.Split U D D'}
    (he : h.crossingEquiv = h'.crossingEquiv) : h = h' := by
  cases h
  cases h'
  cases he
  rfl

/-- **Split diagrams.**  The official ways to see `U` as the disjoint union of `X` and `Y` are those
of the proofs together with a matching of the circles without crossings that keeps their
directions. -/
def splitEquiv : SplitDiagram U X Y ≃ Canon.LinkDiagram.Split (code U) (code X) (code Y) ×
    {κ : Fin X.1.loops ⊕ Fin Y.1.loops ≃ Fin U.1.loops //
      ∀ k, U.2.loopDir (κ k) = Sum.elim X.2.loopDir Y.2.loopDir k} where
  toFun s := (split s, ⟨s.circle, s.loopDir_circle⟩)
  invFun p := ofSplit p.1 p.2.1 p.2.2
  left_inv s := by
    refine Published3.SplitDiagram.ext (Equiv.ext fun d => ?_) rfl
    obtain ⟨x, rfl⟩ := (Equiv.sumCongr (X.1.slotDart X.2) (Y.1.slotDart Y.2)).surjective d
    refine (dartOfSplit_apply (split s) x).trans ?_
    have h : (split s).slotEquiv' x = slots s x := by
      rcases x with x | x
      · exact (slots_inl s x).symm
      · exact (slots_inr s x).symm
    rw [h]
    exact (U.1.slotDart U.2).apply_symm_apply _
  right_inv p := by
    refine Prod.ext (split_ext (Equiv.ext fun c => ?_)) rfl
    have h : ∀ x, slots (ofSplit p.1 p.2.1 p.2.2) x = p.1.slotEquiv' x := fun x =>
      ((U.1.slotDart U.2).symm_apply_eq).2 (dartOfSplit_apply p.1 x)
    rcases c with c | c
    · exact congrArg Prod.fst (h (.inl (c, 0)))
    · exact congrArg Prod.fst (h (.inr (c, 0)))

/-- The matching of the crossings does not change with the name of the diagram. -/
theorem crossingEquiv_cast {U U' D D' : Canon.LinkDiagram} (e : U = U')
    (h : Canon.LinkDiagram.Split U D D') (c) :
    ((e ▸ h).crossingEquiv c : ℕ) = h.crossingEquiv c := by
  subst e
  rfl

/-- **Split unions.**  The split union of `X` and `Y` with its two parts gives the union of the
proofs with its two parts, the diagrams being the same. -/
theorem split_union (X Y : Σ D : PD, D.Orientation) :
    SplitUnion.toLinkDiagram_orientedSplitUnion X Y ▸ split (SplitDiagram.union X Y) =
      Canon.LinkDiagram.Split.disjointUnion (code X) (code Y) := by
  refine split_ext (Equiv.ext fun c => Fin.ext ((crossingEquiv_cast _ _ c).trans ?_))
  rcases c with c | c <;> rfl

end Published3.Links.SplitDiagram
