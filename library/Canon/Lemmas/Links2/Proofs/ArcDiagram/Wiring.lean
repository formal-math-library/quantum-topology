import Canon.Lemmas.Links2.Proofs.Tangle.TangleCode
import Canon.Other.Proofs.Knot.Tangle.ArcDiagramAction

/-!
# Codes of arc diagrams and wiring diagrams

In the proofs the code of an arc diagram, `Canon.ArcCode`, is a planar pairing of the marked points
on the holes and on the rim together with the number of closed arcs. Officially it is a wiring
diagram, `BarNatan.ArcDiagram`, with the planarity as a condition, `BarNatan.ArcDiagram.IsDrawable`.

## Main definitions and results

* `wiring`, `wiringEquiv`: codes are the same as wiring diagrams that can be drawn in the disk.
* `wiring_radial`: the radial code corresponds to the radial wiring diagram.
-/

namespace Published2.Links.ArcDiagram

open BarNatan CombinatorialMapB
open Canon.ArcCode (Point turn)

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ}

/-- The marked points of a code as those of a wiring diagram, which lists the rim first. -/
abbrev pointEquiv (k : Fin d → ℕ) (l : ℕ) : Point k l ≃ ArcEnd (Fin d) k l :=
  Equiv.sumComm _ _

/-- The step round a boundary circle is the same for codes and for wiring diagrams. -/
theorem pointEquiv_turn (x : Point k l) :
    pointEquiv k l (turn k l x) = ArcDiagram.rotPerm (Fin d) k l (pointEquiv k l x) := by
  rcases x with x | o <;> rfl

/-- The circles with marked points are the cycles of the step round the circles. -/
theorem numCycles_rotPerm :
    Diagram.numCycles (ArcDiagram.rotPerm (Fin d) k l) = Canon.ArcCode.numVertices k l := by
  let c : ArcEnd (Fin d) k l → {i : Fin d // k i ≠ 0} ⊕ {_u : Unit // l ≠ 0} :=
    Sum.elim (fun o => Sum.inr ⟨(), fun h => (h ▸ o : Fin 0).elim0⟩)
      fun y => Sum.inl ⟨y.1, fun h => (h ▸ y.2 : Fin 0).elim0⟩
  rw [Diagram.numCycles_eq_numOrbits]
  refine (numOrbits_singleton_eq_card_of_classifier _ c ?_ ?_ ?_).trans ?_
  · rintro (o | ⟨i, j⟩) <;> rfl
  · rintro (⟨i, h⟩ | ⟨-, h⟩)
    · exact ⟨Sum.inr ⟨i, ⟨0, Nat.pos_of_ne_zero h⟩⟩, rfl⟩
    · exact ⟨Sum.inl ⟨0, Nat.pos_of_ne_zero h⟩, rfl⟩
  · intro x y h
    refine ArcDiagram.sameCycle_rotPerm_of_circle_eq ?_
    rcases x with o | ⟨i, j⟩ <;> rcases y with o' | ⟨i', j'⟩
    · rfl
    · exact absurd h Sum.inr_ne_inl
    · exact absurd h Sum.inl_ne_inr
    · exact congrArg some (congrArg Subtype.val (Sum.inl_injective h))
  · rw [Nat.card_sum, Nat.card_eq_fintype_card, Fintype.card_subtype, Canon.ArcCode.numVertices]
    split_ifs with h
    · simp [h]
    · simp [h]

section Planarity

variable (A : ArcDiagram (Fin d) k l) {p : Point k l → Point k l}
  (hp : ∀ x, pointEquiv k l (p x) = A.pair (pointEquiv k l x))

include hp

/-- The faces of a pairing of the marked points are those of the wiring diagram with these arcs. -/
theorem numClassesUnder_faces :
    Canon.numClassesUnder (fun x => turn k l (p x)) id = A.numFaces := by
  refine (Canon.numClassesUnder_congr (pointEquiv k l)
    (f' := ArcDiagram.rotPerm (Fin d) k l * A.pairPerm)
    (g' := (1 : Equiv.Perm (ArcEnd (Fin d) k l)))
    (fun x => (pointEquiv_turn _).trans (congrArg _ (hp x))) fun x => rfl).trans ?_
  rw [TangleCode.numClassesUnder_eq_numOrbits, ArcDiagram.numFaces,
    Diagram.numCycles_eq_numOrbits, Set.pair_comm, numOrbits, Subgroup.closure_insert_one]
  rfl

/-- The pieces of a pairing of the marked points are those of the wiring diagram with these
arcs. -/
theorem numClassesUnder_pieces : Canon.numClassesUnder p (turn k l) = A.numPieces := by
  rw [A.numPieces_eq_numOrbits, Set.pair_comm, ← TangleCode.numClassesUnder_eq_numOrbits]
  exact Canon.numClassesUnder_congr (pointEquiv k l) hp pointEquiv_turn

/-- A pairing of the marked points is planar exactly when the wiring diagram with these arcs can be
drawn in the disk. -/
theorem isPlanarPairing_iff : Canon.ArcCode.IsPlanarPairing k l p ↔ A.IsDrawable := by
  have he : 2 * Diagram.numCycles A.pairPerm = Fintype.card (Point k l) :=
    A.two_mul_numCycles_pairPerm.trans (Fintype.card_congr (pointEquiv k l).symm)
  rw [Canon.ArcCode.IsPlanarPairing, ArcDiagram.IsDrawable, numClassesUnder_faces A hp,
    numClassesUnder_pieces A hp, numCycles_rotPerm]
  omega

end Planarity

/-- The wiring diagram of a code. -/
def wiring (D : Canon.ArcCode k l) : ArcDiagram (Fin d) k l where
  pair x := pointEquiv k l (D.arc ((pointEquiv k l).symm x))
  pair_pair x := by rw [Equiv.symm_apply_apply, D.arc_arc, Equiv.apply_symm_apply]
  pair_ne x h := D.arc_ne ((pointEquiv k l).symm x) ((pointEquiv k l).eq_symm_apply.2 h)
  loops := D.numFreeCircles

/-- The arcs of the wiring diagram of a code. -/
theorem pointEquiv_arc (D : Canon.ArcCode k l) (x : Point k l) :
    pointEquiv k l (D.arc x) = (wiring D).pair (pointEquiv k l x) :=
  congrArg (fun y => pointEquiv k l (D.arc y)) ((pointEquiv k l).symm_apply_apply x).symm

/-- **Codes of arc diagrams are wiring diagrams that can be drawn in the disk.** -/
def wiringEquiv (k : Fin d → ℕ) (l : ℕ) :
    Canon.ArcCode k l ≃ {A : ArcDiagram (Fin d) k l // A.IsDrawable} where
  toFun D := ⟨wiring D, (isPlanarPairing_iff (wiring D) (pointEquiv_arc D)).1 D.isPlanar⟩
  invFun A := .mk A.1.loops ((pointEquiv k l).trans (A.1.pairPerm.trans (pointEquiv k l).symm))
    (fun x => by
      show (pointEquiv k l).symm (A.1.pair (pointEquiv k l
        ((pointEquiv k l).symm (A.1.pair (pointEquiv k l x))))) = x
      rw [Equiv.apply_symm_apply, A.1.pair_pair, Equiv.symm_apply_apply])
    (fun x h => A.1.pair_ne (pointEquiv k l x) ((pointEquiv k l).symm_apply_eq.1 h))
    ((isPlanarPairing_iff A.1 fun x => (pointEquiv k l).apply_symm_apply _).2 A.2)
  left_inv D := by
    refine Prod.ext rfl (Subtype.ext (Equiv.ext fun x => ?_))
    show (pointEquiv k l).symm (pointEquiv k l (D.arc ((pointEquiv k l).symm
      (pointEquiv k l x)))) = D.arc x
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  right_inv A := by
    refine Subtype.ext (ArcDiagram.ext (fun x => ?_) rfl)
    show pointEquiv k l ((pointEquiv k l).symm (A.1.pair (pointEquiv k l
      ((pointEquiv k l).symm x)))) = A.1.pair x
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The wiring diagram of a code can be drawn in the disk. -/
theorem isDrawable_wiring (D : Canon.ArcCode k l) : (wiring D).IsDrawable :=
  (wiringEquiv k l D).2

/-- Codes with the same wiring diagram are equal. -/
theorem wiring_injective : Function.Injective (wiring : Canon.ArcCode k l → _) :=
  fun _ _ h => (wiringEquiv k l).injective (Subtype.ext h)

/-- **Radial diagrams agree**: the wiring diagram of the radial code on `n` points is the official
radial diagram, for every `n`. -/
theorem wiring_radial (n : ℕ) : wiring (Canon.ArcCode.radial n) = ArcDiagram.radial n := by
  refine ArcDiagram.ext (fun x => ?_) rfl
  rcases x with o | ⟨i, j⟩ <;> rfl

end Published2.Links.ArcDiagram
