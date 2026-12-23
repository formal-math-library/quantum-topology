import Canon.BarNatan.ArcDiagram
import Canon.Lemmas.BarNatan.ArcDiagramExt
import Canon.Lemmas.BarNatan.RegionExists
import Canon.Lemmas.BarNatan.SubtangleCut
import Canon.Lemmas.Diagram.Iso
import Canon.Other.Proofs.Knot.Tangle.ArcDiagram
import Canon.Other.Proofs.Lemmas.Knot.ClassesTransport
import Canon.Other.Proofs.Lemmas.Knot.StateCircles

/-!
# Codes of arc diagrams and planar wiring diagrams

The arcs of a planar arc diagram pair its marked points. The library records the pairing, together
with the number of closed arcs, in two ways: as a code `Canon.ArcCode`, to which planarity belongs,
and as a wiring diagram `BarNatan.ArcDiagram`, for which planarity is the condition
`BarNatan.ArcDiagram.IsDrawable`. The codes are exactly the planar wiring diagrams.

## Main results

* `Published.Links.PlanarArcDiagram.arcCodeEquiv`: the codes are the planar wiring diagrams.
* `Published.Links.PlanarArcDiagram.numFaces_eq`, `Published.Links.PlanarArcDiagram.numPieces_eq`:
  the two counts of faces and of connected pieces agree.
-/

open Function Canon

namespace Published.Links.PlanarArcDiagram

/-- The number of classes under a permutation is the number of its cycles. -/
theorem numClassesUnder_id {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    numClassesUnder σ id = Diagram.numCycles σ := by
  rw [numClassesUnder_eq_card_quotient σ.injective injective_id,
    Diagram.numCycles_eq_natCard_sameCycle]
  refine Nat.card_congr (Quotient.congr (Equiv.refl _) fun a b => ⟨fun hab => ?_, ?_⟩)
  · change σ.SameCycle a b
    induction hab with
    | rel a b h =>
      rcases h with h | h
      · exact ⟨1, by rw [zpow_one]; exact h⟩
      · exact h ▸ Equiv.Perm.SameCycle.refl σ a
    | refl a => exact Equiv.Perm.SameCycle.refl σ a
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  · intro hab
    obtain ⟨n, -, hn⟩ := Equiv.Perm.SameCycle.exists_pow_eq' (f := σ) hab
    have step : ∀ m : ℕ, generatedSetoid σ id a ((σ ^ m) a) := by
      intro m
      induction m with
      | zero => exact .refl _
      | succ m ih => exact .trans _ _ _ ih (.rel _ _ (Or.inl (by rw [pow_succ']; rfl)))
    exact (congrArg (generatedSetoid σ id a) hn).mp (step n)

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ}

/-- The marked points of a code are those of a wiring diagram. -/
abbrev pointEquiv (k : Fin d → ℕ) (l : ℕ) : ArcCode.Point k l ≃ BarNatan.ArcEnd (Fin d) k l :=
  Equiv.sumComm _ _

/-- The step to the next marked point on a circle is the same. -/
theorem pointEquiv_turn (x : ArcCode.Point k l) :
    pointEquiv k l (ArcCode.turn k l x) =
      BarNatan.ArcDiagram.rotPerm (Fin d) k l (pointEquiv k l x) := by
  rcases x with x | x <;> rfl

/-- The wiring diagram with the arcs and the number of closed arcs of a code. -/
def wiring (D : ArcCode k l) : BarNatan.ArcDiagram (Fin d) k l where
  pair x := pointEquiv k l (D.arc ((pointEquiv k l).symm x))
  pair_pair x := by rw [Equiv.symm_apply_apply, D.arc_arc, Equiv.apply_symm_apply]
  pair_ne x h := D.arc_ne ((pointEquiv k l).symm x) ((Equiv.eq_symm_apply _).2 h)
  loops := D.numFreeCircles

/-- The arcs of the wiring diagram of a code are those of the code. -/
theorem wiring_pair (D : ArcCode k l) (x : ArcCode.Point k l) :
    (wiring D).pair (pointEquiv k l x) = pointEquiv k l (D.arc x) :=
  congrArg (fun y => pointEquiv k l (D.arc y)) (Equiv.symm_apply_apply _ x)

section Counts

variable {p : ArcCode.Point k l → ArcCode.Point k l} {W : BarNatan.ArcDiagram (Fin d) k l}

/-- A pairing has as many faces as its wiring diagram. -/
theorem numFaces_eq (h : ∀ x, W.pair (pointEquiv k l x) = pointEquiv k l (p x)) :
    RegionTree.numFaces p (ArcCode.turn k l) = W.numFaces := by
  rw [BarNatan.ArcDiagram.numFaces, ← numClassesUnder_id]
  refine numClassesUnder_congr (pointEquiv k l) (fun x => ?_) fun _ => rfl
  rw [pointEquiv_turn, ← h]
  rfl

/-- A pairing has as many connected pieces as its wiring diagram. -/
theorem numPieces_eq (h : ∀ x, W.pair (pointEquiv k l x) = pointEquiv k l (p x)) :
    RegionTree.numPieces p (ArcCode.turn k l) = W.numPieces := by
  have h1 : RegionTree.numPieces p (ArcCode.turn k l) =
      numClassesUnder W.pair (BarNatan.ArcDiagram.rotPerm (Fin d) k l) :=
    numClassesUnder_congr (pointEquiv k l) (fun x => (h x).symm) pointEquiv_turn
  have hp : ∀ z, generatedSetoid W.pair (BarNatan.ArcDiagram.rotPerm (Fin d) k l) z (W.pair z) :=
    fun z => .rel _ _ (Or.inl rfl)
  have hr : ∀ z, generatedSetoid W.pair (BarNatan.ArcDiagram.rotPerm (Fin d) k l) z
      (BarNatan.ArcDiagram.rotPerm (Fin d) k l z) := fun z => .rel _ _ (Or.inr rfl)
  rw [h1, numClassesUnder_eq_card_quotient (f := W.pair) W.pairPerm.injective (Equiv.injective _)]
  refine (BarNatan.card_image_eq_natCard_quotient _ _ fun x y =>
    ⟨fun hxy => ?_, fun hxy => ?_⟩).symm
  · exact Quotient.exact (s := generatedSetoid W.pair (BarNatan.ArcDiagram.rotPerm (Fin d) k l))
      (W.apply_eq_of_arcPieceOf_eq (G := Quotient.mk _)
        (fun z => (Quotient.sound (hp z)).symm)
        (fun z => (Quotient.sound (hr z)).symm) (Subtype.ext hxy))
  · refine congrArg Subtype.val (show W.arcPieceOf x = W.arcPieceOf y from ?_)
    induction hxy with
    | rel a b h =>
      rcases h with rfl | rfl
      · exact (W.arcPieceOf_pair a).symm
      · exact (W.arcPieceOf_rotPerm a).symm
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- The circles with marked points are the cycles of the rotation. -/
theorem numVertices_eq (k : Fin d → ℕ) (l : ℕ) :
    ArcCode.numVertices k l = Diagram.numCycles (BarNatan.ArcDiagram.rotPerm (Fin d) k l) := by
  classical
  have h1 : Diagram.numCycles (BarNatan.ArcDiagram.rotPerm (Fin d) k l) =
      (Finset.univ.image (BarNatan.ArcDiagram.circle (ι := Fin d) (ks := k) (k := l))).card := by
    rw [Diagram.numCycles_eq_natCard_sameCycle]
    refine (BarNatan.card_image_eq_natCard_quotient _ _ fun x y =>
      ⟨BarNatan.ArcDiagram.sameCycle_rotPerm_of_circle_eq, fun h => ?_⟩).symm
    exact Equiv.Perm.sameCycle_one.1 (BarNatan.sameCycle_map (g := 1) BarNatan.ArcDiagram.circle
      (fun a => (BarNatan.ArcDiagram.circle_rotPerm a).symm) h)
  have h2 : Finset.univ.image (BarNatan.ArcDiagram.circle (ι := Fin d) (ks := k) (k := l)) =
      ((Finset.univ.filter fun i => k i ≠ 0).map Embedding.some) ∪ if l = 0 then ∅ else {none} := by
    ext c
    rcases c with _ | i
    · by_cases hl : l = 0
      · subst hl
        simp [BarNatan.ArcDiagram.circle]
      · have : Nonempty (Fin l) := ⟨⟨0, Nat.pos_of_ne_zero hl⟩⟩
        simp [BarNatan.ArcDiagram.circle, hl]
    · have hk : Nonempty (Fin (k i)) ↔ k i ≠ 0 := by
        rw [← Fin.pos_iff_nonempty, Nat.pos_iff_ne_zero]
      by_cases hl : l = 0 <;> simpa [BarNatan.ArcDiagram.circle, hl] using hk
  rw [h1, h2, ArcCode.numVertices, Finset.card_union_of_disjoint, Finset.card_map]
  · by_cases hl : l = 0 <;> simp [hl]
  · by_cases hl : l = 0 <;> simp [hl]

/-- A pairing is planar exactly when its wiring diagram is drawable. -/
theorem isPlanarPairing_iff (h : ∀ x, W.pair (pointEquiv k l x) = pointEquiv k l (p x)) :
    ArcCode.IsPlanarPairing k l p ↔ W.IsDrawable := by
  have h1 := numFaces_eq h
  have h2 := numPieces_eq h
  have h3 := W.two_mul_numCycles_pairPerm
  rw [← Fintype.card_congr (pointEquiv k l)] at h3
  rw [RegionTree.numFaces] at h1
  rw [RegionTree.numPieces] at h2
  rw [ArcCode.IsPlanarPairing, BarNatan.ArcDiagram.IsDrawable, numVertices_eq, h1, h2, ← h3]
  omega

end Counts

/-- The codes `Canon.ArcCode` of arc diagrams are the planar wiring diagrams
`BarNatan.ArcDiagram`, with the same arcs and the same number of closed arcs. -/
def arcCodeEquiv : ArcCode k l ≃ {W : BarNatan.ArcDiagram (Fin d) k l // W.IsDrawable} where
  toFun D := ⟨wiring D, (isPlanarPairing_iff (wiring_pair D)).1 D.isPlanar⟩
  invFun W := .mk W.1.loops ((pointEquiv k l).symm.permCongr W.1.pairPerm)
    (fun x => by
      simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      exact (Equiv.symm_apply_eq _).2 (W.1.pair_pair _))
    (fun x h => W.1.pair_ne (pointEquiv k l x) ((Equiv.symm_apply_eq _).1 h))
    ((isPlanarPairing_iff fun x => by
      simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      rfl).2 W.2)
  left_inv D := by
    refine Prod.ext rfl (Subtype.ext (Equiv.ext fun x => ?_))
    exact (Equiv.symm_apply_eq _).2 (wiring_pair D x)
  right_inv W := by
    refine Subtype.ext (BarNatan.ArcDiagram.ext (fun x => ?_) rfl)
    exact (Equiv.apply_symm_apply _ _).trans (congrArg W.1.pair (Equiv.apply_symm_apply _ _))

end Published.Links.PlanarArcDiagram
