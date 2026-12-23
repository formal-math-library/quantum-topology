import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Lemmas.Links3.Proofs.Diagram.Smoothing
import Canon.Other.Proofs.Lemmas.Knot.SwitchSet
import Canon.Published3.Diagram.SplitUnion

/-!
# Split unions of the two codes of link diagrams

Two codes `Canon.UnorientedDiagram` side by side are the official split union
`Published3.splitUnion`, whichever kind of code is read as the other, and so are the split unions of
oriented diagrams.

## Main results

* `Published3.Links.SplitUnion.ofUnoriented_disjointUnion`, `toUnoriented_splitUnion`: the split
  unions of unoriented diagrams agree.
* `Published3.Links.SplitUnion.toLinkDiagram_orientedSplitUnion`: the split unions of oriented
  diagrams agree.
-/

namespace Published3.Links.SplitUnion

open Diagram Diagram.PD

section Unoriented

variable (D D' : Canon.UnorientedDiagram)

/-- The arcs of two codes side by side are the arcs of their split union. -/
theorem dartEdge_disjointUnion (h : D.IsPlanar) (h' : D'.IsPlanar) :
    (D.disjointUnion D').dartEdge = (splitUnion (ofUnoriented D h) (ofUnoriented D' h')).edge :=
  rfl

variable {D D'}

/-- Two planar codes side by side are planar. -/
theorem isPlanar_disjointUnion (h : D.IsPlanar) (h' : D'.IsPlanar) :
    (D.disjointUnion D').IsPlanar := by
  rw [Canon.UnorientedDiagram.isPlanar_iff_isPlanarPairing, dartEdge_disjointUnion D D' h h']
  exact (splitUnion (ofUnoriented D h) (ofUnoriented D' h')).planar.out

/-- Two codes side by side have the labels of their split union. -/
theorem isOver_disjointUnion (h : D.IsPlanar) (h' : D'.IsPlanar) :
    (ofUnoriented (D.disjointUnion D') (isPlanar_disjointUnion h h')).isOver =
      (splitUnion (ofUnoriented D h) (ofUnoriented D' h')).isOver := by
  funext x
  obtain ⟨x, rfl⟩ := (sumDart (ofUnoriented D h) (ofUnoriented D' h')).surjective x
  refine Eq.trans ?_ (congrArg (Sum.elim (ofUnoriented D h).isOver (ofUnoriented D' h').isOver)
    ((sumDart (ofUnoriented D h) (ofUnoriented D' h')).symm_apply_apply x)).symm
  cases x <;> rfl

/-- **The split unions agree**: two planar codes side by side, read as an official code, are the
official split union of the two codes. -/
theorem ofUnoriented_disjointUnion (h : D.IsPlanar) (h' : D'.IsPlanar) :
    ofUnoriented (D.disjointUnion D') (isPlanar_disjointUnion h h') =
      splitUnion (ofUnoriented D h) (ofUnoriented D' h') :=
  CodeSmoothing.mk_congr rfl (isOver_disjointUnion h h') rfl

/-- The arcs of a split union. -/
theorem edge_splitUnion (P Q : PD) (x : P.Dart ⊕ Q.Dart) :
    (splitUnion P Q).edge (sumDart P Q x) = sumDart P Q (Sum.map P.edge Q.edge x) :=
  congrArg (fun y => sumDart P Q (Sum.map P.edge Q.edge y)) ((sumDart P Q).symm_apply_apply x)

/-- The edges of two codes side by side. -/
theorem edge_disjointUnion (D D' : Canon.UnorientedDiagram) (x) :
    (D.disjointUnion D').edge (D.sumSlots D' x) = D.sumSlots D' (Sum.map D.edge D'.edge x) :=
  congrArg (fun y => D.sumSlots D' (Sum.map D.edge D'.edge y)) ((D.sumSlots D').symm_apply_apply x)

/-- **The split unions agree**: the official split union of two codes, read with the over strands on
the odd slots, is the two codes, read in the same way, side by side. -/
theorem toUnoriented_splitUnion (P Q : PD) :
    (splitUnion P Q).toUnoriented = P.toUnoriented.disjointUnion Q.toUnoriented := by
  have hs : ∀ x : P.Dart ⊕ Q.Dart, (splitUnion P Q).slotMap (sumDart P Q x) =
      sumDart P Q (Sum.map P.slotMap Q.slotMap x) := by
    rintro (⟨c, i⟩ | ⟨c, i⟩)
    · refine Prod.ext rfl ?_
      show i + (if Sum.elim P.isOver Q.isOver ((sumDart P Q).symm (Fin.castAdd _ c, 1)) = true
        then 0 else 1) = i + if P.isOver (c, 1) = true then 0 else 1
      rw [sumDart_symm_castAdd]
      rfl
    · refine Prod.ext rfl ?_
      show i + (if Sum.elim P.isOver Q.isOver ((sumDart P Q).symm (Fin.natAdd _ c, 1)) = true
        then 0 else 1) = i + if Q.isOver (c, 1) = true then 0 else 1
      rw [sumDart_symm_natAdd]
      rfl
  refine Canon.UnorientedDiagram.mk_congr rfl (Equiv.ext fun x => ?_)
  obtain ⟨y, rfl⟩ := (P.toUnoriented.sumSlots Q.toUnoriented).surjective x
  refine (splitUnion P Q).slotMap.injective ?_
  have h₁ : (splitUnion P Q).slotMap ((splitUnion P Q).toUnoriented.edge (sumDart P Q y)) =
      sumDart P Q (Sum.map P.edge Q.edge (Sum.map P.slotMap Q.slotMap y)) :=
    ((splitUnion P Q).slotMap_edge_toUnoriented _).trans
      ((congrArg (splitUnion P Q).edge (hs y)).trans (edge_splitUnion P Q _))
  have h₂ : (splitUnion P Q).slotMap ((P.toUnoriented.disjointUnion Q.toUnoriented).edge
      (P.toUnoriented.sumSlots Q.toUnoriented y)) =
      sumDart P Q (Sum.map P.slotMap Q.slotMap
        (Sum.map P.toUnoriented.edge Q.toUnoriented.edge y)) :=
    (congrArg (splitUnion P Q).slotMap
      (edge_disjointUnion P.toUnoriented Q.toUnoriented y)).trans (hs _)
  refine h₁.trans (Eq.trans (congrArg (sumDart P Q) ?_) h₂.symm)
  rcases y with y | y
  · exact congrArg Sum.inl (P.slotMap_edge_toUnoriented y).symm
  · exact congrArg Sum.inr (Q.slotMap_edge_toUnoriented y).symm

end Unoriented

/-- **The split unions of oriented diagrams agree**: the official split union of two oriented
diagrams, written with the slot `0` of every crossing where the lower strand comes in, is the two
diagrams, written in the same way, side by side. -/
theorem toLinkDiagram_orientedSplitUnion (X Y : Σ D : PD, D.Orientation) :
    (orientedSplitUnion X Y).1.toLinkDiagram (orientedSplitUnion X Y).2 =
      (X.1.toLinkDiagram X.2).disjointUnion (Y.1.toLinkDiagram Y.2) := by
  obtain ⟨P, o⟩ := X
  obtain ⟨Q, o'⟩ := Y
  have hl : ∀ {α : Type} (f : P.Dart → α) (g : Q.Dart → α) (c : P.Crossing) (i : ZMod 4),
      Sum.elim f g ((sumDart P Q).symm (Fin.castAdd _ c, i)) = f (c, i) :=
    fun f g c i => congrArg (Sum.elim f g) (sumDart_symm_castAdd P Q c i)
  have hr : ∀ {α : Type} (f : P.Dart → α) (g : Q.Dart → α) (c : Q.Crossing) (i : ZMod 4),
      Sum.elim f g ((sumDart P Q).symm (Fin.natAdd _ c, i)) = g (c, i) :=
    fun f g c i => congrArg (Sum.elim f g) (sumDart_symm_natAdd P Q c i)
  have hs : ∀ x : P.Dart ⊕ Q.Dart, (splitUnion P Q).slotDart (splitOrientation o o')
      (sumDart P Q x) = sumDart P Q (Sum.map (P.slotDart o) (Q.slotDart o') x) := by
    rintro (⟨c, i⟩ | ⟨c, i⟩)
    · refine Prod.ext rfl (congrArg (· + (ZMod.finEquiv 4) i) ?_)
      simp only [underInPos, oddOver, splitUnion, splitOrientation, sumDart_inl, hl]
    · refine Prod.ext rfl (congrArg (· + (ZMod.finEquiv 4) i) ?_)
      simp only [underInPos, oddOver, splitUnion, splitOrientation, sumDart_inr, hr]
  refine Canon.LinkDiagram.mk_congr rfl (Equiv.ext fun x => ?_) (funext fun c => ?_)
  · obtain ⟨y, rfl⟩ := ((P.toLinkDiagram o).sumSlots
      (Q.toLinkDiagram o').toUnorientedDiagram).surjective x
    refine ((splitUnion P Q).slotDart (splitOrientation o o')).injective ?_
    have h₁ := ((splitUnion P Q).slotDart_toLinkDiagram_edge (splitOrientation o o')
      (sumDart P Q y)).trans ((congrArg (splitUnion P Q).edge (hs y)).trans (edge_splitUnion P Q _))
    have h₂ := (congrArg ((splitUnion P Q).slotDart (splitOrientation o o'))
      (edge_disjointUnion (P.toLinkDiagram o).toUnorientedDiagram
        (Q.toLinkDiagram o').toUnorientedDiagram y)).trans (hs _)
    refine h₁.trans (Eq.trans (congrArg (sumDart P Q) ?_) h₂.symm)
    rcases y with y | y
    · exact congrArg Sum.inl (P.slotDart_toLinkDiagram_edge o y).symm
    · exact congrArg Sum.inr (Q.slotDart_toLinkDiagram_edge o' y).symm
  · revert c
    refine Fin.addCases (fun c => ?_) fun c => ?_
    · refine Eq.trans ?_ (congrArg (Sum.elim (P.isPositiveAt o) (Q.isPositiveAt o'))
        (finSumFinEquiv_symm_apply_castAdd c)).symm
      exact congr (congrArg bne (congr (congrArg BEq.beq (hl o.out o'.out c 0))
        (hl o.out o'.out c 1))) (hl P.isOver Q.isOver c 1)
    · refine Eq.trans ?_ (congrArg (Sum.elim (P.isPositiveAt o) (Q.isPositiveAt o'))
        (finSumFinEquiv_symm_apply_natAdd c)).symm
      exact congr (congrArg bne (congr (congrArg BEq.beq (hr o.out o'.out c 0))
        (hr o.out o'.out c 1))) (hr P.isOver Q.isOver c 1)

/-- **The split unions of oriented diagrams agree**: two planar oriented codes side by side, read as
an official code with directions, are the official split union of the two codes. -/
theorem isoCarrying_disjointUnion {D D' : Canon.LinkDiagram} (h : D.IsPlanar) (h' : D'.IsPlanar) :
    (ofUnoriented (D.disjointUnion D').toUnorientedDiagram
      (isPlanar_disjointUnion h h')).IsoCarrying
        (splitUnion (ofUnoriented D.toUnorientedDiagram h) (ofUnoriented D'.toUnorientedDiagram h'))
        (ofLinkOrientation (D.disjointUnion D') (isPlanar_disjointUnion h h')).out
        (splitOrientation (ofLinkOrientation D h) (ofLinkOrientation D' h')).out := by
  refine ⟨rfl, Equiv.refl _, fun _ => 0, fun c i => ?_, fun c i => ?_, fun c i => ?_⟩
  · rw [add_zero, add_zero]
    rfl
  · rw [add_zero]
    exact congrFun (isOver_disjointUnion h h').symm (c, i)
  · rw [add_zero]
    obtain ⟨x, hx⟩ := (sumDart (ofUnoriented D.toUnorientedDiagram h)
      (ofUnoriented D'.toUnorientedDiagram h')).surjective (c, i)
    have h₁ : (splitOrientation (ofLinkOrientation D h) (ofLinkOrientation D' h')).out (c, i) =
        Sum.elim D.isOutgoing D'.isOutgoing x :=
      congrArg (Sum.elim D.isOutgoing D'.isOutgoing) ((Equiv.symm_apply_eq _).2 hx.symm)
    refine h₁.trans (Eq.trans ?_ (congrArg (D.disjointUnion D').isOutgoing hx))
    rcases x with ⟨c, i⟩ | ⟨c, i⟩
    · exact congrArg (fun b : Bool => (![false, b, true, !b] : Fin 4 → Bool) i)
        (congrArg (Sum.elim D.isPositive D'.isPositive) (finSumFinEquiv_symm_apply_castAdd c)).symm
    · exact congrArg (fun b : Bool => (![false, b, true, !b] : Fin 4 → Bool) i)
        (congrArg (Sum.elim D.isPositive D'.isPositive) (finSumFinEquiv_symm_apply_natAdd c)).symm

end Published3.Links.SplitUnion
