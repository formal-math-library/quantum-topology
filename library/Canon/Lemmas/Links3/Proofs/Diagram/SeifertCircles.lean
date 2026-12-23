import Canon.Diagram.ReducedStateGraph
import Canon.Lemmas.Knot.CrowellMurasugi.CrowellCode
import Canon.Lemmas.Knot.CrowellMurasugi.Fibred.KernelFG

/-!
# Seifert circles and their graph

Some proofs record an oriented diagram by the permutation that sends each visit to a crossing to the
next visit along the strand, and take the cycles of the smoothed permutation as Seifert circles.
These are the official circles of the Seifert resolution that meet a crossing, and the graph of the
Seifert circles is the official reduced state graph without its loops.
-/

open Diagram Diagram.PD LinkPoly.Descent Knot.CrowellMurasugi

namespace Published3.Links.SeifertCircles

variable {D : PD} (o : D.Orientation)

/-- Two visits lie on one cycle of the smoothed permutation exactly when the darts at which they
arrive lie on one circle of the Seifert resolution. -/
theorem sameCycle_iff (v w : D.Crossing × Bool) :
    (succ (succPerm o) Finset.univ).SameCycle v w ↔
      D.dartCircle (D.seifertResolution o) (arrival o v) =
        D.dartCircle (D.seifertResolution o) (arrival o w) := by
  set s := D.seifertResolution o
  set P : Equiv.Perm D.Dart := D.smoothPerm s * D.edgePerm
  have hstep : ∀ u, P (arrival o (succ (succPerm o) Finset.univ u)) = arrival o u := fun u => by
    rw [arrival_succ_univ]
    show D.smooth s (D.edge (D.edge (D.smooth s (arrival o u)))) = _
    rw [D.edge_edge, D.smooth_involutive s]
  have hpow : ∀ (n : ℕ) u, (P ^ n) (arrival o ((succ (succPerm o) Finset.univ ^ n) u)) =
      arrival o u := by
    intro n u
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ' (succ _ _), pow_succ P]
      exact (congrArg (P ^ n) (hstep _)).trans ih
  have hout : ∀ d, o.out (P d) = o.out d := fun d => by
    show o.out (D.smooth s (D.edge d)) = _
    rw [out_smooth_seifertResolution', o.out_edge, Bool.not_not]
  rw [D.dartCircle_eq_iff]
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    refine Or.inl (Equiv.Perm.SameCycle.symm ⟨n, ?_⟩)
    rw [zpow_natCast]
    exact hpow n v
  · rintro (h | h)
    · obtain ⟨n, hn⟩ := h.symm.exists_nat_pow_eq
      refine ⟨n, arrival_injective o ((P ^ n).injective ?_)⟩
      rw [zpow_natCast, hpow]
      exact hn.symm
    · obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      have : ∀ n : ℕ, o.out ((P ^ n) (arrival o v)) = o.out (arrival o v) := fun n => by
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hout, ih]
      have h' := this n
      rw [show (P ^ n) (arrival o v) = D.edge (arrival o w) from hn, o.out_edge, out_arrival,
        out_arrival] at h'
      exact absurd h' (by decide)

/-- The official Seifert circle on which the visits of a cycle lie. -/
def toCircle : SeifertCycle (succPerm o) → D.Circle (D.seifertResolution o) :=
  Quotient.lift (fun v => D.dartCircle _ (arrival o v)) fun v w h => (sameCycle_iff o v w).1 h

/-- **Seifert circles.** The cycles of visits, together with the components of the diagram that meet
no crossing, are the circles of the Seifert resolution. -/
theorem seifertCycle_agreement :
    Function.Bijective (Sum.elim (toCircle o) (D.loopCircle (D.seifertResolution o))) := by
  refine ⟨Function.Injective.sumElim (fun a b => ?_) (D.loopCircle_injective _) fun a l => ?_,
    fun K => ?_⟩
  · exact Quotient.inductionOn₂ a b fun v w h => Quotient.sound ((sameCycle_iff o v w).2 h)
  · exact Quotient.inductionOn a fun v => D.dartCircle_ne_loopCircle _ _ _
  · rcases D.exists_eq_dartCircle_or_eq_loopCircle _ K with ⟨d, rfl⟩ | ⟨l, rfl⟩
    · cases hd : o.out d
      · exact ⟨.inl (Quotient.mk _ (toVisit o d)), congrArg (D.dartCircle _) (arrival_toVisit o hd)⟩
      · refine ⟨.inl (Quotient.mk _ (toVisit o (D.edge d))), ?_⟩
        exact (congrArg (D.dartCircle _) (arrival_toVisit o (by rw [o.out_edge, hd]; rfl))).trans
          (D.dartCircle_edge _ d)
    · exact ⟨.inr l, rfl⟩

/-- The edge of a crossing in the state graph joins the circles of its two visits. -/
theorem isLink_stateGraph_iff (x : D.Crossing) (u v : D.Circle (D.seifertResolution o)) :
    (D.stateGraph (D.seifertResolution o)).IsLink x u v ↔
      s(u, v) = s(toCircle o (cycleEnd _ x false), toCircle o (cycleEnd _ x true)) := by
  let s := D.seifertResolution o
  have key : ∀ d : D.Dart, o.out d = false → s(D.dartCircle s d, D.dartCircle s (D.opp d)) =
      s(toCircle o (cycleEnd _ d.1 false), toCircle o (cycleEnd _ d.1 true)) := by
    intro d hd
    have h1 : D.dartCircle s (D.opp d) = D.dartCircle s (arrival o (d.1, !(toVisit o d).2)) := by
      rw [← D.dartCircle_smooth s (arrival o _), smooth_seifertResolution_eq, partner_arrival,
        Bool.not_not]
      exact congrArg (fun e => D.dartCircle s (D.opp e)) (arrival_toVisit o hd).symm
    rw [h1, ← congrArg (D.dartCircle s) (arrival_toVisit o hd)]
    show s(toCircle o (cycleEnd _ d.1 (toVisit o d).2), toCircle o (cycleEnd _ d.1 _)) = _
    cases (toVisit o d).2
    · rfl
    · exact Sym2.eq_swap
  show s(u, v) = s(D.dartCircle s (x, 0), D.dartCircle s (D.opp (x, 0))) ↔ _
  cases h : o.out (x, 0)
  · rw [key (x, 0) h]
  · have h2 := key (D.opp (x, 0)) (by rw [o.out_opp, h]; rfl)
    rw [D.opp_opp] at h2
    rw [Sym2.eq_swap (a := D.dartCircle s (x, 0)), h2]
    rfl

/-- **The graph of the Seifert circles.** Two cycles of visits are adjacent exactly when they are
different and an edge of the reduced state graph of the Seifert resolution joins their circles. -/
theorem circleGraph_agreement (a b : SeifertCycle (succPerm o)) :
    (circleGraph fun v => cycleEnd (succPerm o) v.1 v.2).Adj a b ↔
      a ≠ b ∧ (D.reducedStateGraph (D.seifertResolution o)).Adj (toCircle o a) (toCircle o b) := by
  have hinj : Function.Injective (toCircle o) := fun a b h =>
    Sum.inl_injective ((seifertCycle_agreement o).1 h)
  rw [circleGraph, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
    · exact ⟨_, rfl, x, (isLink_stateGraph_iff o x _ _).2 rfl⟩
    · exact ⟨_, rfl, x, (isLink_stateGraph_iff o x _ _).2 Sym2.eq_swap⟩
  · rintro ⟨-, -, x, h⟩
    rcases Sym2.eq_iff.1 ((isLink_stateGraph_iff o x _ _).1 h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨x, hinj h1.symm, hinj h2.symm⟩
    · exact Or.inr ⟨x, hinj h2.symm, hinj h1.symm⟩

end Published3.Links.SeifertCircles
