import Canon.Lemmas.BarNatan.CodeRecord
import Canon.Lemmas.Diagram.Orientable
import Canon.Lemmas.Links3.Proofs.Diagram.SaddleMoves
import Canon.Lemmas.Links3.Proofs.Khovanov.SaddleSmoothing

/-!
# Saddles of codes are saddles of records

The two codes of a saddle are the two smoothings of a crossing of a third diagram, with the same
directions away from it. Those directions alternate around the crossing, and cutting it open as a
window gives the saddle between records.

## Main results

* `Published3.Links.MovieSteps.isRecordStep_resolve`: the two smoothings of a crossing;
* `Published3.Links.MovieSteps.isRecordStep_saddle`: saddles along bands.
-/

open BarNatan OrientedTangleDiagram SaddleCut
open Canon (LinkDiagram)
open Diagram.PD (skip unskip skip_unskip unskip_skip skip_ne)

namespace Published3.Links.MovieSteps

section Directions

variable {Q : Diagram.PD} {c : Q.Crossing} {o₀ : (Q.resolve c false).Orientation}
  {o₁ : (Q.resolve c true).Orientation}

/-- Directions that both smoothings of a crossing allow alternate around the crossing. -/
theorem exists_alternating_out (ho : o₁.out = o₀.out) : ∃ (out : Q.Dart → Bool) (ε : Bool),
    (∀ d, out (Q.edge d) = !out d) ∧ (∀ i, out (c, i) = (ε != decide (i = 1 ∨ i = 3))) ∧
      ∀ d, out (Q.resolveDart c false d) = o₀.out d := by
  let g : Q.Dart → Bool := fun d => if h : d.1 = c then false else o₀.out (unskip c d.1 h, d.2)
  have hg : ∀ d, g (Q.resolveDart c false d) = o₀.out d := fun d =>
    (dif_neg (skip_ne c _)).trans (congrArg o₀.out (Prod.ext (unskip_skip c _) rfl))
  have hres : ∀ b (d : Q.Dart), d.1 ≠ c → g (Q.resolveEdge c b d) = !g d := fun b d hd => by
    obtain ⟨x, rfl⟩ := Q.exists_resolveDart_eq c false hd
    rw [hg]
    cases b
    · rw [← Q.resolveDart_edge, hg, o₀.out_edge]
    · exact (congrArg g (Q.resolveDart_edge c true x)).symm.trans ((hg _).trans
        ((congrFun ho _).symm.trans ((o₁.out_edge x).trans (congrArg not (congrFun ho x)))))
  have key : ∀ (s f : ZMod 4 → Bool),
      (∀ i, s i = false → s (i + 1) = false ∨ s (i - 1) = false) →
      (∀ i, s i = true → s (i + 1) = true → f (i + 1) = !f i) →
      ∃ ε : Bool, ∀ i, s i = true → f i = (ε != decide (i = 1 ∨ i = 3)) := by decide
  obtain ⟨ε, hε⟩ := key (fun i => decide ((Q.edge (c, i)).1 ≠ c)) (fun i => !g (Q.edge (c, i)))
    (fun i hi => by
      simp only [decide_eq_false_iff_not, not_not] at hi ⊢
      refine (SaddleMoves.edge_eq_of_fst_eq hi).imp (fun h => ?_) fun h => ?_
      all_goals rw [← h, Q.edge_edge])
    (fun i hi hi' => by
      simp only [decide_eq_true_eq] at hi hi'
      refine congrArg not (Eq.trans ?_ (hres (Q.isOver (c, i)) _ hi))
      have hs : Q.smooth (fun _ => Q.isOver (c, i)) (c, i) = (c, i + 1) := if_pos rfl
      rw [Diagram.PD.resolveEdge, if_neg hi, Q.edge_edge, if_neg (not_not.2 rfl), hs, if_pos hi'])
  simp only [decide_eq_true_eq] at hε
  have hstep : ∀ (ε : Bool) (i : ZMod 4), (ε != decide (i + 1 = 1 ∨ i + 1 = 3)) =
      (!(ε != decide (i = 1 ∨ i = 3))) ∧ (ε != decide (i - 1 = 1 ∨ i - 1 = 3)) =
      (!(ε != decide (i = 1 ∨ i = 3))) := by decide
  refine ⟨fun d => if d.1 = c then (ε != decide (d.2 = 1 ∨ d.2 = 3)) else g d, ε, fun d => ?_,
    fun i => if_pos rfl, fun d => (if_neg (skip_ne c _)).trans (hg d)⟩
  have hout : ∀ i, (if (Q.edge (c, i)).1 = c then (ε != decide ((Q.edge (c, i)).2 = 1 ∨
      (Q.edge (c, i)).2 = 3)) else g (Q.edge (c, i))) = !(ε != decide (i = 1 ∨ i = 3)) :=
    fun i => by
    by_cases h : (Q.edge (c, i)).1 = c
    · rw [if_pos h]
      rcases SaddleMoves.edge_eq_of_fst_eq h with h' | h'
      · rw [h', (hstep ε i).1]
      · rw [h', (hstep ε i).2]
    · rw [if_neg h, ← hε i h, Bool.not_not]
  by_cases hd : d.1 = c
  · obtain ⟨_, i⟩ := d
    subst hd
    exact (hout i).trans (congrArg not (if_pos rfl).symm)
  · by_cases h : (Q.edge d).1 = c
    · have e : Q.edge d = (c, (Q.edge d).2) := Prod.ext h rfl
      have h' := hout (Q.edge d).2
      rw [← e, Q.edge_edge] at h'
      exact (if_pos h).trans ((Bool.not_not _).symm.trans (congrArg not h'.symm))
    · have h' := hres false d hd
      rw [Diagram.PD.resolveEdge, if_neg hd, if_pos h] at h'
      simp only [if_neg hd, if_neg h, h']

end Directions

/-- The crossings of a record with a given code. -/
theorem exists_numbering {X : OrientedTangleDiagram []} {P : Diagram.PD} {o : P.Orientation}
    (h : X.toCode = ⟨P, o⟩) : ∃ κ : Fin X.numCrossings ≃ P.Crossing,
      (∀ j, P.oddOver (κ j) = X.oddOver j) ∧
        ∀ j (i : ZMod 4), o.out (κ j, i) = X.start (Sum.inr ⟨j, i⟩) := by
  cases h
  exact ⟨Equiv.refl _, fun _ => Bool.true_beq _, fun _ _ => rfl⟩

/-- The two smoothings of a crossing, with the same directions away from it, are the two sides of a
saddle between records. -/
theorem isRecordStep_resolve {Q : Diagram.PD} {c : Q.Crossing}
    {o₀ : (Q.resolve c false).Orientation} {o₁ : (Q.resolve c true).Orientation}
    (ho : o₁.out = o₀.out) : IsRecordStep .saddle ((Q.resolve c false).toLinkDiagram o₀)
      ((Q.resolve c true).toLinkDiagram o₁) := by
  obtain ⟨R, rfl⟩ : ∃ R : OrientedTangleDiagram [], R.toPD = Q := by
    obtain ⟨o⟩ := Q.nonempty_orientation
    exact (exists_toCode_eq Q o).imp fun _ h => congrArg Sigma.fst h
  obtain ⟨out, ε, hout, hc, hX⟩ := exists_alternating_out ho
  obtain ⟨X, hX'⟩ := exists_toCode_eq (R.toPD.resolve c false) o₀
  obtain ⟨κ, hover, hstart⟩ := exists_numbering hX'
  have key : ∀ (ε v : Bool) (q : Fin 4), (ε != decide (q + (if v then 1 else 0) = 1 ∨
      q + (if v then 1 else 0) = 3)) =
      ![!(ε == v), ε == v, !(ε == v), ε == v] q := by decide
  have hc' : ∀ q, out (windowDart c κ (Sum.inl q)) =
      ![!(ε == R.oddOver c), ε == R.oddOver c, !(ε == R.oddOver c), ε == R.oddOver c] q := fun q =>
    (hc _).trans (key ε (R.oddOver c) q)
  have hX₁ : ∀ d, out (windowDart c κ (Sum.inr d)) = X.start (Sum.inr ⟨d.1, d.2⟩) := fun d =>
    (hX (κ d.1, d.2)).trans (hstart d.1 d.2)
  have hover' : ∀ j, R.oddOver (skip c (κ j)) = X.oddOver j := fun j =>
    (Bool.true_beq _).symm.trans (hover j)
  exact ⟨_, _, (crossingCut c κ hout hc' hX₁).step,
    (isIso_record c κ hout hc' hX₁ (isWindowTangle_flat _) hover' fun d => (hX d).symm).symm,
    (isIso_record c κ hout hc' hX₁ (isWindowTangle_turnback _) hover' fun d =>
      (congrFun ho d).trans (hX d).symm).symm, rfl⟩

/-- Directed codes that are relabellings of one another have isomorphic codes with slots. -/
theorem exists_isIso_of_isoCarrying {P : Diagram.PD} {dir : P.Dart → Bool}
    {Z : Σ D : Diagram.PD, D.Orientation} (h : P.IsoCarrying Z.1 dir Z.2.out) :
    ∃ o : P.Orientation, o.out = dir ∧ (P.toLinkDiagram o).IsIso (Z.1.toLinkDiagram Z.2) := by
  obtain ⟨hl, e, r, he, hov, hd⟩ := h
  refine ⟨⟨dir, fun d => ?_, fun d => ?_, fun _ => false⟩, rfl,
    Diagram.PD.IsIsoVia.isIso_toLinkDiagram ⟨hl, he, hov⟩ fun d => hd d.1 d.2⟩
  · rw [← hd, ← hd, ← he d.1 d.2, Z.2.out_edge]
  · rw [← hd, ← hd, ← Z.2.out_opp]
    exact congrArg _ (Prod.ext rfl (add_right_comm _ _ _))

/-- A saddle along a band of a planar code is a saddle between records. -/
theorem isRecordStep_saddle {D D' : LinkDiagram} (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (h : ∃ b : D.SaddleBand, (D.saddle b).IsIso D') : IsRecordStep .saddle D D' := by
  obtain ⟨Q, c, dir, h₀, h₁⟩ := (SaddleMoves.isSaddleMove_iff hD hD').2 h
  obtain ⟨o₀, ho₀, hi₀⟩ := exists_isIso_of_isoCarrying h₀
  obtain ⟨o₁, ho₁, hi₁⟩ := exists_isIso_of_isoCarrying h₁
  exact (isRecordStep_resolve (ho₁.trans ho₀.symm)).congr
    (hi₀.trans (D.isIso_toLinkDiagram_ofUnoriented hD)).symm
    (hi₁.trans (D'.isIso_toLinkDiagram_ofUnoriented hD')).symm

end Published3.Links.MovieSteps
