import Canon.Lemmas.Links3.Khovanov.IsotopyComposition
import Canon.Lemmas.Links3.Proofs.Diagram.MarkedMoves
import Canon.Lemmas.Links3.Proofs.Khovanov.IsotopyMap
import Canon.Lemmas.Links3.Proofs.Khovanov.OrderedMoves
import Canon.Lemmas.Links3.Proofs.Khovanov.ReversedCode
import Canon.Lemmas.Links3.Proofs.Khovanov.TriangleMap

/-!
# Diagrams with numbered ends of strands

The codes of the proofs number the four ends of strands at a crossing from the incoming end of the
lower strand, and their Reidemeister moves have the crossings of the move last.  An oriented diagram
has such codes, one for every numbering of its crossings, and is isotopic to each of them.

## Main definitions

* `Published3.Links.StandardPositions.slotIsotopy`: the isotopy from such a code to the diagram.

## Main results

* `Published3.Links.StandardPositions.exists_reidemeisterThreeData`: the codes of two diagrams that
  differ by a triangle.
-/

noncomputable section

namespace Published3.Links.StandardPositions

open Diagram Diagram.PD Canon.LinkHomology OrderedMoves OrientedMoves
open Canon (LinkDiagram)
open Published3.Khovanov (CodeIsotopy IsTriangle)

section Isotopy

variable (P : PD) (o : P.Orientation) {m : ℕ} (σ : P.Crossing ≃ Fin m)

/-- The code of an oriented diagram with the ends of strands numbered from the incoming end of the
lower strand, and with the crossings renumbered. -/
abbrev numbered : LinkDiagram := (P.toLinkDiagram o).renumber σ

theorem isPlanar_numbered : (numbered P o σ).IsPlanar :=
  (LinkDiagram.isIso_renumber (D := P.toLinkDiagram o) σ).toUnoriented.isPlanar_iff.1
    (P.toLinkDiagram_isPlanar o)

/-- An end of a strand of the renumbered code. -/
def strandEnd (x : Fin m × Fin 4) : P.Dart := P.slotDart o (σ.symm x.1, x.2)

/-- The arcs of the renumbered code are those of the diagram. -/
theorem edge_strandEnd (x : Fin m × Fin 4) :
    strandEnd P o σ ((numbered P o σ).edge x) = P.edge (strandEnd P o σ x) := by
  refine Eq.trans (congrArg (P.slotDart o) ?_) (P.slotDart_toLinkDiagram_edge o (σ.symm x.1, x.2))
  exact Prod.ext (σ.symm_apply_apply _) rfl

theorem mk_eq_strandEnd (k : Fin m) (i : ZMod 4) :
    (σ.symm k, i + P.underInPos o (σ.symm k)) = strandEnd P o σ (k, i) :=
  Prod.ext rfl (add_comm _ _)

/-- **The isotopy** from the renumbered code to the diagram. -/
def slotIsotopy : CodeIsotopy (ofUnoriented (numbered P o σ).toUnorientedDiagram
    (isPlanar_numbered P o σ)) P where
  crossing := σ.symm
  turn k := P.underInPos o (σ.symm k)
  loop := Equiv.refl _
  edge_eq k i := by
    refine (congrArg P.edge (mk_eq_strandEnd P o σ k i)).trans
      ((edge_strandEnd P o σ (k, i)).symm.trans ?_)
    exact (mk_eq_strandEnd P o σ _ _).symm
  isOver_eq k i := by
    refine (congrArg P.isOver (mk_eq_strandEnd P o σ k i)).trans ((P.isOver_slotDart o _).trans ?_)
    exact (by decide : ∀ i : Fin 4, decide (i = 1 ∨ i = 3) =
      (decide ((i : ZMod 4) = 1 ∨ (i : ZMod 4) = 3) == true)) i

/-- The isotopy carries the directions of the strands. -/
theorem out_slotIsotopy (k : Fin m) (i : ZMod 4) :
    o.out ((slotIsotopy P o σ).crossing k, i + (slotIsotopy P o σ).turn k) =
      (numbered P o σ).isOutgoing (k, i) :=
  (congrArg o.out (mk_eq_strandEnd P o σ k i)).trans (P.out_slotDart o (σ.symm k, i))

/-- The isotopy from the renumbered code with its crossings in the opposite order. -/
def reversedIsotopy : CodeIsotopy (ReversedCode.code _ (isPlanar_numbered P o σ)) P :=
  (IsotopyMap.ofIsIsoVia (ReversedCode.isIsoVia _ (isPlanar_numbered P o σ)).symm).trans
    (slotIsotopy P o σ)

theorem dartEquiv_reversedIsotopy (k : Fin m) (i : ZMod 4) :
    (reversedIsotopy P o σ).isIsoVia.dartEquiv
      (ReversedCode.dart _ (isPlanar_numbered P o σ) (k, i)) = strandEnd P o σ (k, i) := by
  have h : ∀ k', k' = k → ((σ.symm k', i + (-0 + P.underInPos o (σ.symm k'))) : P.Dart) =
      strandEnd P o σ (k, i) := by
    rintro _ rfl
    rw [neg_zero, zero_add]
    exact mk_eq_strandEnd P o σ _ i
  exact h _ (Fin.rev_rev k)

end Isotopy

variable {P P' : PD} {a b c : P.Crossing} {x y z : P.Dart} {e : P.Crossing ≃ P'.Crossing}
  {r : P.Crossing → ZMod 4} {Ψ : P.Dart → P'.Dart}

/-- **The data of a third move** in Khovanov's configuration. -/
theorem exists_reidemeisterThreeData (h : IsTriangle P P' a b c x y z e r Ψ) {o : P.Orientation}
    {o' : P'.Orientation} (hout : ∀ k i, o'.out (e k, i + r k) = o.out (k, i)) :
    ∃ M : ReidemeisterThreeData (P.toLinkDiagram o) (P'.toLinkDiagram o'),
      (M.crossingB, if (M.s : ℕ) % 2 = 1 then M.t else M.t + 3) = (P.slotDart o).symm x := by
  have h3 : 3 ≤ P.numCrossings := h.val_a ▸ Nat.le_add_left 3 _
  have hn : P.numCrossings = P'.numCrossings := by simpa using Fintype.card_congr e
  have e0 : a = lastThreeCrossing h3 0 := Fin.ext (by
    show (a : ℕ) = P.numCrossings - 3 + 0
    have := h.val_a
    omega)
  have e1 : b = lastThreeCrossing h3 1 := Fin.ext (by
    show (b : ℕ) = P.numCrossings - 3 + 1
    have := h.val_b
    omega)
  have e2 : c = lastThreeCrossing h3 2 := Fin.ext (by
    show (c : ℕ) = P.numCrossings - 3 + 2
    have := h.val_c
    omega)
  obtain ⟨hxy, hyz, hxz, h₁, h₂, h₃, -, hover, hΨ, hedge, hloops⟩ := h.isOmega3At
  have he : ∀ k, Fin.cast hn (Equiv.swap a b k) = e k := fun k => Fin.ext (by
    rw [h.val_apply, Fin.val_cast, Equiv.swap_apply_def]
    split_ifs <;> rfl)
  have hs := symm_slotDart_rot P o
  have hm := symm_slotDart_mod_two P o
  have hE := edge_symm_slotDart P o
  have hslide := triangleSlide_symm_slotDart P o hxy hyz hxz
  have hrel : ∀ w : P.Dart, (P'.slotDart o').symm (e w.1, w.2 + r w.1) =
      (e w.1, ((P.slotDart o).symm w).2) := fun w => by
    have h := slotDart_relabel (fun k i => hover (k, i)) hout ((P.slotDart o).symm w)
    rw [Equiv.apply_symm_apply] at h
    exact (Equiv.symm_apply_eq _).2 h
  have build : ∀ s t u : Fin 4, (t : ℕ) % 2 = (s : ℕ) % 2 → (u : ℕ) % 2 ≠ (s : ℕ) % 2 →
      (P.toLinkDiagram o).edge ((a, s) : P.Crossing × Fin 4) = (b, t) →
      (P.toLinkDiagram o).edge ((b, t + cornerTurn s) : P.Crossing × Fin 4) = (c, u) →
      (P.toLinkDiagram o).edge ((c, u + cornerTurn s) : P.Crossing × Fin 4) =
        (a, s - cornerTurn s) →
      (∀ v, (if (s : ℕ) % 2 = 1 then
          (P.toLinkDiagram o).triangleSlide a b c s t u ((P.slotDart o).symm v)
        else (P.toLinkDiagram o).triangleSlide c b a u (t + 3) s ((P.slotDart o).symm v)) =
          (P.slotDart o).symm (P.trianglePerm x y z v)) →
      (b, if (s : ℕ) % 2 = 1 then t else t + 3) = (P.slotDart o).symm x →
      ∃ M : ReidemeisterThreeData (P.toLinkDiagram o) (P'.toLinkDiagram o'),
        (M.crossingB, if (M.s : ℕ) % 2 = 1 then M.t else M.t + 3) = (P.slotDart o).symm x := by
    intro s t u ht hu hab hbc hca hsl hx
    subst e0 e1 e2
    have key : ∀ v, slidSlot (D := (P.toLinkDiagram o).toUnorientedDiagram)
        (D' := (P'.toLinkDiagram o').toUnorientedDiagram) hn h3 s t u ((P.slotDart o).symm v) =
          (P'.slotDart o').symm (Ψ v) := fun v => by
      rw [hΨ, hrel]
      have h := hsl v
      generalize P.trianglePerm x y z v = w at h ⊢
      refine (congrArg (fun w : Fin P.numCrossings × Fin 4 => (Fin.cast hn (Equiv.swap
        (lastThreeCrossing h3 0) (lastThreeCrossing h3 1) w.1), w.2)) h).trans ?_
      exact Prod.ext (he w.1) rfl
    refine ⟨{
      numCrossings_eq := hn
      three_le := h3
      numFreeCircles_eq := hloops.symm
      s := s
      t := t
      u := u
      t_parity := ht
      u_parity := hu
      edge_ab := hab
      edge_bc := hbc
      edge_ca := hca
      edge_eq := fun v => ?_
      isPositive_eq := fun k => (congrArg (P'.toLinkDiagram o').isPositive (he k)).trans
        (isPositiveAt_relabel (fun k i => hover (k, i)) hout k).symm }, hx⟩
    obtain ⟨v, rfl⟩ := (P.slotDart o).symm.surjective v
    have h₄ := key (P.edge v)
    rw [← hE, ← hedge, ← edge_symm_slotDart, ← key] at h₄
    exact h₄
  have add3 : ∀ i : Fin 4, i + 1 + 3 = i ∧ i - 3 = i + 1 ∧ i + 1 - 1 = i := by decide
  have odd : ∀ i : Fin 4, (i : ℕ) % 2 = 0 → ((i + 1 : Fin 4) : ℕ) % 2 = 1 := by decide
  have even : ∀ i : Fin 4, (i : ℕ) % 2 = 1 → ((i + 1 : Fin 4) : ℕ) % 2 = 0 := by decide
  have hmx := hm x
  have hmy := hm y
  have hmz := hm z
  rw [h.isOver_x, if_pos rfl] at hmx
  rw [h.isOver_y, if_neg Bool.false_ne_true] at hmy
  rw [h.isOver_z, if_neg Bool.false_ne_true] at hmz
  have hA : ∀ {v w : P.Dart}, P.edge v = w → (P.toLinkDiagram o).edge
      ((v.1, ((P.slotDart o).symm v).2) : P.Crossing × Fin 4) =
        (w.1, ((P.slotDart o).symm w).2) := fun {v w} hvw => (hE v).trans (congrArg _ hvw)
  have hr : ∀ v : P.Dart, ((P.slotDart o).symm (P.rot v)).2 = ((P.slotDart o).symm v).2 + 1 :=
    fun v => congrArg Prod.snd (hs v)
  have back : ∀ {v w : P.Dart}, P.edge v = w → P.edge w = v := fun h => by rw [← h, P.edge_edge]
  have hx := h.fst_x
  clear e0 e1 e2 he
  rcases h.fst_y_z with ⟨hy, hz⟩ | ⟨hy, hz⟩
  · have h0 : ¬ (((P.slotDart o).symm y).2 : ℕ) % 2 = 1 := by rw [hmy]; exact zero_ne_one
    refine build ((P.slotDart o).symm y).2 (((P.slotDart o).symm x).2 + 1)
      (((P.slotDart o).symm z).2 + 1) ?_ ?_ ?_ ?_ ?_ (fun v => ?_) ?_
    · rw [hmy, even _ hmx]
    · rw [hmy, odd _ hmz]
      exact one_ne_zero
    · rw [← hx, ← hy, ← hr]
      exact hA (back h₁)
    · rw [cornerTurn, if_neg h0, (add3 _).1, ← hx, ← hz, ← hr]
      exact hA (back h₃)
    · rw [cornerTurn, if_neg h0, (add3 _).1, (add3 _).2.1, ← hy, ← hz, ← hr]
      exact hA (back h₂)
    · rw [if_neg h0, (add3 _).1, ← hx, ← hy, ← hz]
      exact hslide v
    · rw [if_neg h0, (add3 _).1, ← hx]
      rfl
  · have h1 : ((((P.slotDart o).symm z).2 + 1 : Fin 4) : ℕ) % 2 = 1 := odd _ hmz
    refine build (((P.slotDart o).symm z).2 + 1) ((P.slotDart o).symm x).2
      ((P.slotDart o).symm y).2 ?_ ?_ ?_ ?_ ?_ (fun v => ?_) ?_
    · rw [hmx, h1]
    · rw [hmy, h1]
      exact zero_ne_one
    · rw [← hx, ← hz, ← hr]
      exact hA h₃
    · rw [cornerTurn, if_pos h1, ← hx, ← hy, ← hr]
      exact hA h₁
    · rw [cornerTurn, if_pos h1, (add3 _).2.2, ← hy, ← hz, ← hr]
      exact hA h₂
    · rw [if_pos h1, ← hx, ← hy, ← hz]
      exact hslide v
    · rw [if_pos h1, ← hx]
      rfl

end Published3.Links.StandardPositions
