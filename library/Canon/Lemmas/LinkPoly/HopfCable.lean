/-
The Kauffman state sum of the cables of the standard diagram of the Hopf link in which one
component is drawn once.
-/
import Canon.Lemmas.WRT.TracePresentation
import Canon.Lemmas.Diagram.Cable
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.StateCircles.HopfCable

/-!
# Cables of the Hopf link

In the blackboard cable of the standard diagram of the Hopf link in which the first component is
drawn `n` times and the second once, every copy of the first component is a circle around the
second component.  The file identifies the arcs of this cable with those of the dart system of
`Canon.Lemmas.StateCircles.HopfCable`, counts the circles of its states, and evaluates its
Kauffman state sum.

## Main results

* `Diagram.PD.cableEdge_zero`, …, `Diagram.PD.cableEntry_three`: the arcs of a cable at each of
  the four darts of a crossing.
* `LinkPoly.HomflyExample.cableEdge_hopf`: the arcs of the cable of the Hopf link.
* `LinkPoly.HomflyExample.numCircles_hopfCable`: the circles of the states of `n + 1` parallel
  circles around a circle.
* `LinkPoly.HomflyExample.exists_equiv_numCircles_hopf_cable`: the circles of the states of the
  cable.
* `LinkPoly.bracketAt_hopf_cable_of_eq_one`: the Kauffman state sum of the cable is
  `δ (-A ^ 4 - A ^ (-4)) ^ n`.
* `LinkPoly.bracketAt_hopf_cable_of_eq_zero`: without the second component it is `δ ^ n`.
* `LinkPoly.multiBracketAt_hopf_of_support_subset_one`,
  `LinkPoly.multiBracketAt_hopf_of_support_subset_zero`: the multi-bracket of the standard code of
  the Hopf link when the colour of the second component is a multiple of the core, or a constant.
-/

open Diagram LinkPoly.HomflyExample

namespace Diagram.PD

variable (D : PD) (m : D.Component → ℕ) (c : D.Crossing) (a b p : ℕ)

/-- The arc of a cable at the dart `0` of the crossing `(c, a, b)`. -/
theorem cableEdge_zero :
    D.cableEdge m ((c, a, b), 0) =
      if 0 < a then ((c, a - 1, b), 2) else D.cableExit m (c, 0) b :=
  rfl

/-- The arc of a cable at the dart `1` of the crossing `(c, a, b)`. -/
theorem cableEdge_one :
    D.cableEdge m ((c, a, b), 1) =
      if b + 1 < D.strandMult m (c, 0) then ((c, a, b + 1), 3) else D.cableExit m (c, 1) a :=
  rfl

/-- The arc of a cable at the dart `2` of the crossing `(c, a, b)`. -/
theorem cableEdge_two :
    D.cableEdge m ((c, a, b), 2) =
      if a + 1 < D.strandMult m (c, 1) then ((c, a + 1, b), 0)
      else D.cableExit m (c, 2) (D.strandMult m (c, 0) - 1 - b) :=
  rfl

/-- The arc of a cable at the dart `3` of the crossing `(c, a, b)`. -/
theorem cableEdge_three :
    D.cableEdge m ((c, a, b), 3) =
      if 0 < b then ((c, a, b - 1), 1)
      else D.cableExit m (c, 3) (D.strandMult m (c, 1) - 1 - a) :=
  rfl

/-- The dart of a cable at the position `p` of the side `0` of the grid of `c`. -/
theorem cableEntry_zero : D.cableEntry m (c, 0) p = ((c, 0, p), 0) := rfl

/-- The dart of a cable at the position `p` of the side `1` of the grid of `c`. -/
theorem cableEntry_one :
    D.cableEntry m (c, 1) p = ((c, p, D.strandMult m (c, 0) - 1), 1) :=
  rfl

/-- The dart of a cable at the position `p` of the side `2` of the grid of `c`. -/
theorem cableEntry_two :
    D.cableEntry m (c, 2) p =
      ((c, D.strandMult m (c, 1) - 1, D.strandMult m (c, 0) - 1 - p), 2) :=
  rfl

/-- The dart of a cable at the position `p` of the side `3` of the grid of `c`. -/
theorem cableEntry_three :
    D.cableEntry m (c, 3) p = ((c, D.strandMult m (c, 1) - 1 - p, 0), 3) :=
  rfl

end Diagram.PD

namespace LinkPoly.HomflyExample

/-- The two crossings of the standard code of the Hopf link, as crossings of the code. -/
def hopfCrossing (i : Fin 2) : hopf.Crossing := i

set_option maxRecDepth 100000 in
/-- The darts of the two components of the standard code of the Hopf link: the first component
passes through the darts `0` and `2` of the first crossing and the darts `1` and `3` of the
second. -/
theorem hopf_componentOf :
    hopf.componentOf (hopfCrossing 0, 2) = hopf.componentOf (hopfCrossing 0, 0) ∧
    hopf.componentOf (hopfCrossing 1, 1) = hopf.componentOf (hopfCrossing 0, 0) ∧
    hopf.componentOf (hopfCrossing 1, 3) = hopf.componentOf (hopfCrossing 0, 0) ∧
    hopf.componentOf (hopfCrossing 0, 3) = hopf.componentOf (hopfCrossing 0, 1) ∧
    hopf.componentOf (hopfCrossing 1, 0) = hopf.componentOf (hopfCrossing 0, 1) ∧
    hopf.componentOf (hopfCrossing 1, 2) = hopf.componentOf (hopfCrossing 0, 1) := by
  decide

section

variable (m : hopf.Component → ℕ) {n k : ℕ}
  (ha : m (hopf.componentOf (hopfCrossing 0, 0)) = n)
  (hb : m (hopf.componentOf (hopfCrossing 0, 1)) = k)

include ha hb in
/-- The numbers of copies of the strands at the eight darts of the Hopf diagram, when the first
component is drawn `n` times and the second `k` times. -/
theorem strandMult_hopf :
    hopf.strandMult m (hopfCrossing 0, 0) = n ∧ hopf.strandMult m (hopfCrossing 0, 1) = k ∧
    hopf.strandMult m (hopfCrossing 0, 2) = n ∧ hopf.strandMult m (hopfCrossing 0, 3) = k ∧
    hopf.strandMult m (hopfCrossing 1, 0) = k ∧ hopf.strandMult m (hopfCrossing 1, 1) = n ∧
    hopf.strandMult m (hopfCrossing 1, 2) = k ∧ hopf.strandMult m (hopfCrossing 1, 3) = n := by
  obtain ⟨h02, h11, h13, h03, h10, h12⟩ := hopf_componentOf
  refine ⟨ha, hb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg m h02).trans ha
  · exact (congrArg m h03).trans hb
  · exact (congrArg m h10).trans hb
  · exact (congrArg m h11).trans ha
  · exact (congrArg m h12).trans hb
  · exact (congrArg m h13).trans ha

end

section

variable (m : hopf.Component → ℕ) {n : ℕ}
  (ha : m (hopf.componentOf (hopfCrossing 0, 0)) = n)
  (hb : m (hopf.componentOf (hopfCrossing 0, 1)) = 1) (hn : 0 < n)

include ha hb hn in
/-- Both crossings of the Hopf diagram are kept in the cable. -/
theorem inCable_hopf (c : hopf.Crossing) : hopf.InCable m c := by
  obtain ⟨s00, s01, s02, s03, s10, s11, s12, s13⟩ := strandMult_hopf m ha hb
  have h0 : hopf.InCable m (hopfCrossing 0) :=
    ⟨by rw [s00]; exact hn, by rw [s01]; exact Nat.one_pos⟩
  have h1 : hopf.InCable m (hopfCrossing 1) :=
    ⟨by rw [s10]; exact Nat.one_pos, by rw [s11]; exact hn⟩
  exact (Fin.forall_fin_two (p := fun c => hopf.InCable m c)).2 ⟨h0, h1⟩ c

include ha hb hn in
/-- In the cable every strand arrives at the next crossing of the Hopf diagram. -/
theorem nextInCable_hopf (d : hopf.Dart) : hopf.nextInCable m d = hopf.edge d :=
  PD.nextInCable_eq_edge hopf m d (inCable_hopf m ha hb hn _)

include ha hb hn in
/-- The arcs of the cable of the Hopf link in which the first component is drawn `n ≥ 1` times
and the second once, at the crossings `(0, 0, y)` and `(1, y, 0)` of the `y`-th copy. -/
theorem cableEdge_hopf (y : ℕ) (hy : y < n) :
    hopf.cableEdge m ((hopfCrossing 0, 0, y), 0) = ((hopfCrossing 1, y, 0), 3) ∧
    hopf.cableEdge m ((hopfCrossing 0, 0, y), 1) =
      (if y + 1 < n then ((hopfCrossing 0, 0, y + 1), 3) else ((hopfCrossing 1, n - 1, 0), 2)) ∧
    hopf.cableEdge m ((hopfCrossing 0, 0, y), 2) = ((hopfCrossing 1, y, 0), 1) ∧
    hopf.cableEdge m ((hopfCrossing 0, 0, y), 3) =
      (if 0 < y then ((hopfCrossing 0, 0, y - 1), 1) else ((hopfCrossing 1, 0, 0), 0)) ∧
    hopf.cableEdge m ((hopfCrossing 1, y, 0), 0) =
      (if 0 < y then ((hopfCrossing 1, y - 1, 0), 2) else ((hopfCrossing 0, 0, 0), 3)) ∧
    hopf.cableEdge m ((hopfCrossing 1, y, 0), 1) = ((hopfCrossing 0, 0, y), 2) ∧
    hopf.cableEdge m ((hopfCrossing 1, y, 0), 2) =
      (if y + 1 < n then ((hopfCrossing 1, y + 1, 0), 0) else ((hopfCrossing 0, 0, n - 1), 1)) ∧
    hopf.cableEdge m ((hopfCrossing 1, y, 0), 3) = ((hopfCrossing 0, 0, y), 0) := by
  obtain ⟨s00, s01, s02, s03, s10, s11, s12, s13⟩ := strandMult_hopf m ha hb
  have e00 : hopf.edge (hopfCrossing 0, 0) = (hopfCrossing 1, 3) := rfl
  have e01 : hopf.edge (hopfCrossing 0, 1) = (hopfCrossing 1, 2) := rfl
  have e02 : hopf.edge (hopfCrossing 0, 2) = (hopfCrossing 1, 1) := rfl
  have e03 : hopf.edge (hopfCrossing 0, 3) = (hopfCrossing 1, 0) := rfl
  have e10 : hopf.edge (hopfCrossing 1, 0) = (hopfCrossing 0, 3) := rfl
  have e11 : hopf.edge (hopfCrossing 1, 1) = (hopfCrossing 0, 2) := rfl
  have e12 : hopf.edge (hopfCrossing 1, 2) = (hopfCrossing 0, 1) := rfl
  have e13 : hopf.edge (hopfCrossing 1, 3) = (hopfCrossing 0, 0) := rfl
  have hnext := nextInCable_hopf m ha hb hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [PD.cableEdge_zero, if_neg (lt_irrefl 0), PD.cableExit, hnext, e00,
      PD.cableEntry_three, s00, s11]
    simp only [Prod.mk.injEq, true_and, and_true]
    omega
  · rw [PD.cableEdge_one, s00]
    split_ifs with h
    · rfl
    · rw [PD.cableExit, hnext, e01, PD.cableEntry_two, s01, s11, s10]
  · rw [PD.cableEdge_two, s01, if_neg (lt_irrefl 1), PD.cableExit, hnext, e02,
      PD.cableEntry_one, s00, s02, s10]
    simp only [Prod.mk.injEq, true_and, and_true]
    omega
  · rw [PD.cableEdge_three]
    split_ifs with h
    · rfl
    · rw [PD.cableExit, hnext, e03, PD.cableEntry_zero, s01, s03]
  · rw [PD.cableEdge_zero]
    split_ifs with h
    · rfl
    · rw [PD.cableExit, hnext, e10, PD.cableEntry_three, s10, s01]
  · rw [PD.cableEdge_one, s10, if_neg (lt_irrefl 1), PD.cableExit, hnext, e11,
      PD.cableEntry_two, s11, s01, s00]
    simp only [Prod.mk.injEq, true_and, and_true]
    omega
  · rw [PD.cableEdge_two, s11]
    split_ifs with h
    · rfl
    · rw [PD.cableExit, hnext, e12, PD.cableEntry_one, s10, s12, s00]
  · rw [PD.cableEdge_three, if_neg (lt_irrefl 0), PD.cableExit, hnext, e13,
      PD.cableEntry_zero, s11, s13]
    simp only [Prod.mk.injEq, true_and, and_true]
    omega

/-- The triple that names, in the cable of the Hopf link in which the second component is drawn
once, the crossing of the `k`-th copy of the first component near the crossing `c`. -/
def hopfTriple (X : Fin 2 × ℕ) : hopf.Crossing × ℕ × ℕ :=
  (hopfCrossing X.1, if X.1 = 0 then 0 else X.2, if X.1 = 0 then X.2 else 0)

/-- Different crossings of the copies have different triples. -/
theorem hopfTriple_injective : Function.Injective hopfTriple := by
  rintro ⟨c, k⟩ ⟨c', k'⟩ h
  have hc : c = c' := congrArg Prod.fst h
  subst hc
  have h1 : (if c = 0 then 0 else k) = if c = 0 then 0 else k' := congrArg (fun T => T.2.1) h
  have h2 : (if c = 0 then k else 0) = if c = 0 then k' else 0 := congrArg (fun T => T.2.2) h
  by_cases h0 : c = 0
  · rw [if_pos h0, if_pos h0] at h2
    rw [h2]
  · rw [if_neg h0, if_neg h0] at h1
    rw [h1]

include ha hb hn in
/-- The arcs of the cable of the Hopf link in which the first component is drawn `n ≥ 1` times
and the second once are the arcs of `StateCircles.HopfCable.edge n`. -/
theorem cableEdge_hopfTriple (k : Fin n) (x : Fin 2 × ZMod 4) :
    hopf.cableEdge m (hopfTriple (x.1, k), x.2) =
      (hopfTriple ((StateCircles.HopfCable.edge n ((x.1, k), x.2)).1.1,
          ((StateCircles.HopfCable.edge n ((x.1, k), x.2)).1.2 : ℕ)),
        (StateCircles.HopfCable.edge n ((x.1, k), x.2)).2) := by
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13⟩ := cableEdge_hopf m ha hb hn k k.2
  have hk := k.2
  revert x
  refine StateCircles.Contraction.forall_fin_two_zmod_four ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact h00
  · show hopf.cableEdge m ((hopfCrossing 0, 0, (k : ℕ)), 1) = _
    rw [h01, StateCircles.HopfCable.edge_zero_one]
    split_ifs with h
    · rfl
    · have hk' : n - 1 = (k : ℕ) := by omega
      rw [hk']
      rfl
  · exact h02
  · show hopf.cableEdge m ((hopfCrossing 0, 0, (k : ℕ)), 3) = _
    rw [h03, StateCircles.HopfCable.edge_zero_three]
    split_ifs with h
    · rfl
    · have hk' : (k : ℕ) = 0 := by omega
      show _ = ((hopfCrossing 1, (k : ℕ), 0), (0 : ZMod 4))
      rw [hk']
  · show hopf.cableEdge m ((hopfCrossing 1, (k : ℕ), 0), 0) = _
    rw [h10, StateCircles.HopfCable.edge_one_zero]
    split_ifs with h
    · rfl
    · have hk' : (k : ℕ) = 0 := by omega
      show _ = ((hopfCrossing 0, 0, (k : ℕ)), (3 : ZMod 4))
      rw [hk']
  · exact h11
  · show hopf.cableEdge m ((hopfCrossing 1, (k : ℕ), 0), 2) = _
    rw [h12, StateCircles.HopfCable.edge_one_two]
    split_ifs with h
    · rfl
    · have hk' : n - 1 = (k : ℕ) := by omega
      rw [hk']
      rfl
  · exact h13

/-- The Hopf diagram has the two crossings `hopfCrossing 0` and `hopfCrossing 1`. -/
theorem hopfCrossing_cases (c : hopf.Crossing) : c = hopfCrossing 0 ∨ c = hopfCrossing 1 :=
  (Fin.forall_fin_two (p := fun c : Fin 2 => c = 0 ∨ c = 1)).2 ⟨Or.inl rfl, Or.inr rfl⟩ c

include ha hb in
/-- The triples that name the crossings of the cable. -/
theorem exists_eq_hopfTriple {T : hopf.Crossing × ℕ × ℕ} (hT : hopf.CableValid m T) :
    ∃ X : Fin 2 × Fin n, T = hopfTriple (X.1, X.2) := by
  obtain ⟨s00, s01, s02, s03, s10, s11, s12, s13⟩ := strandMult_hopf m ha hb
  obtain ⟨c, x, y⟩ := T
  obtain ⟨h1, h2⟩ := hT
  rcases hopfCrossing_cases c with rfl | rfl
  · have h1' : x < hopf.strandMult m (hopfCrossing 0, 1) := h1
    have h2' : y < hopf.strandMult m (hopfCrossing 0, 0) := h2
    rw [s01] at h1'
    rw [s00] at h2'
    have hx : x = 0 := by omega
    subst hx
    exact ⟨(0, ⟨y, h2'⟩), rfl⟩
  · have h1' : x < hopf.strandMult m (hopfCrossing 1, 1) := h1
    have h2' : y < hopf.strandMult m (hopfCrossing 1, 0) := h2
    rw [s11] at h1'
    rw [s10] at h2'
    have hy : y = 0 := by omega
    subst hy
    exact ⟨(1, ⟨x, h1'⟩), rfl⟩

include ha hb in
/-- The cable in which the first component is drawn `n` times and the second once has `2 n`
crossings. -/
theorem numCrossings_hopf_cable : (hopf.cable m).numCrossings = n + n := by
  obtain ⟨s00, s01, s02, s03, s10, s11, s12, s13⟩ := strandMult_hopf m ha hb
  show ∑ c : Fin 2, hopf.strandMult m (hopfCrossing c, 1) * hopf.strandMult m (hopfCrossing c, 0) =
    n + n
  rw [Fin.sum_univ_two, s01, s00, s11, s10, one_mul, mul_one]

set_option maxRecDepth 100000 in
/-- The circles of the four states of the standard code of the Hopf link. -/
theorem hopf_numCircles :
    ∀ p q : Bool, hopf.numCircles (fun c : Fin 2 => if c = 0 then p else q) =
      1 + if p = q then 1 else 0 := by
  decide

open StateCircles in
/-- One circle around a circle: the states of the Hopf diagram. -/
theorem numCircles_hopfCable_one (t : Fin 2 × Fin 1 → Bool) :
    numCircles (HopfCable.edge 1) (HopfCable.smooth t) =
      1 + if t (0, 0) = t (1, 0) then 1 else 0 := by
  have h := hopf.numCircles_eq (fun c : Fin 2 => if c = 0 then t (0, 0) else t (1, 0))
  rw [hopf_numCircles] at h
  have hl : hopf.loops = 0 := rfl
  rw [hl, add_zero] at h
  rw [h]
  let Ψ : (Fin 2 × Fin 1) × ZMod 4 ≃ Fin 2 × ZMod 4 :=
    { toFun := fun x => (x.1.1, x.2)
      invFun := fun d => ((d.1, 0), d.2)
      left_inv := by
        rintro ⟨⟨c, k⟩, i⟩
        have : k = 0 := Subsingleton.elim _ _
        rw [this]
      right_inv := fun d => rfl }
  refine (Contraction.numCircles_congr _ _ _ _ Ψ ?_ ?_).symm
  · rintro ⟨⟨c, k⟩, i⟩
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    fin_cases c <;> fin_cases i <;> rfl
  · rintro ⟨⟨c, k⟩, i⟩
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    have key : ∀ (b : Bool) (i : ZMod 4) (c : Fin 2),
        (c, Contraction.crossingSmooth b i) =
          if hopf.isOver (c, i) = b then (c, i + 1) else (c, i - 1) := by
      decide
    fin_cases c
    · exact key (t (0, 0)) i 0
    · exact key (t (1, 0)) i 1

open StateCircles in
/-- **Parallel circles around a circle.**  In the diagram of `n + 1` parallel circles around a
circle a state has one circle, and one more for every parallel circle whose two crossings are
smoothed in the same way. -/
theorem numCircles_hopfCable (n : ℕ) (t : Fin 2 × Fin (n + 1) → Bool) :
    numCircles (HopfCable.edge (n + 1)) (HopfCable.smooth t) =
      1 + ∑ k : Fin (n + 1), if t (0, k) = t (1, k) then 1 else 0 := by
  induction n with
  | zero => rw [numCircles_hopfCable_one, Fin.sum_univ_one]
  | succ n ih =>
    rw [HopfCable.numCircles_succ, ih]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    rw [← add_assoc]

include ha hb hn in
/-- The cable of the Hopf link in which the first component is drawn `n ≥ 1` times and the second
once has no component without crossings. -/
theorem loops_hopf_cable : (hopf.cable m).loops = 0 := by
  show (∑ i : hopf.Component,
    if ∀ d : hopf.Dart, hopf.componentOf d = i → ¬ hopf.InCable m d.1 then m i else 0) = 0
  refine Finset.sum_eq_zero fun i _ => if_neg fun h => ?_
  rcases hopf_component.2 i with rfl | rfl
  · exact h (hopfCrossing 0, 0) rfl (inCable_hopf m ha hb hn _)
  · exact h (hopfCrossing 0, 1) rfl (inCable_hopf m ha hb hn _)

include ha hb hn in
/-- **The states of the cable of the Hopf link** in which the first component is drawn `n ≥ 1`
times and the second once: the crossings come in `n` pairs, the two crossings of a copy of the
first component, and a state has one circle and one more for every pair smoothed in the same
way. -/
theorem exists_equiv_numCircles_hopf_cable :
    ∃ cr : (hopf.cable m).Crossing ≃ Fin 2 × Fin n, ∀ s : (hopf.cable m).State,
      (hopf.cable m).numCircles s =
        1 + ∑ k : Fin n, if s (cr.symm (0, k)) = s (cr.symm (1, k)) then 1 else 0 := by
  choose crN hcrN using fun z => exists_eq_hopfTriple m ha hb (hopf.cableTriple_valid m z)
  have hinj : Function.Injective crN := by
    intro z z' h
    apply hopf.cableTriple_injective m
    rw [hcrN z, hcrN z', h]
  have hcard : Fintype.card (hopf.cable m).Crossing = Fintype.card (Fin 2 × Fin n) := by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      numCrossings_hopf_cable m ha hb, two_mul]
  let cr : (hopf.cable m).Crossing ≃ Fin 2 × Fin n :=
    Equiv.ofBijective crN ((Fintype.bijective_iff_injective_and_card crN).2 ⟨hinj, hcard⟩)
  have hcr : ∀ z, cr z = crN z := fun z => rfl
  refine ⟨cr, fun s => ?_⟩
  rw [PD.numCircles_eq, loops_hopf_cable m ha hb hn, add_zero]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [← numCircles_hopfCable n fun X => s (cr.symm X)]
  let Ψ : (hopf.cable m).Dart ≃ (Fin 2 × Fin (n + 1)) × ZMod 4 :=
    { toFun := fun d => (crN d.1, d.2)
      invFun := fun x => (cr.symm x.1, x.2)
      left_inv := fun d => Prod.ext (cr.symm_apply_apply d.1) rfl
      right_inv := fun x => Prod.ext (cr.apply_symm_apply x.1) rfl }
  refine (StateCircles.Contraction.numCircles_congr _ _ _ _ Ψ ?_ ?_).symm
  · -- the arcs
    rintro ⟨z, i⟩
    have h := hopf.cableTriple_edge_eq m (z, i)
    rw [hcrN z, cableEdge_hopfTriple m ha hb hn (crN z).2 ((crN z).1, i)] at h
    have h1 := (Prod.mk.inj h).1
    have h2 : ((hopf.cable m).edge (z, i)).2 =
        (StateCircles.HopfCable.edge (n + 1) (crN z, i)).2 := (Prod.mk.inj h).2
    have h3 := hopfTriple_injective ((hcrN _).symm.trans h1)
    have h4 : crN ((hopf.cable m).edge (z, i)).1 =
        (StateCircles.HopfCable.edge (n + 1) (crN z, i)).1 :=
      Prod.ext (Prod.mk.inj h3).1 (Fin.ext (Prod.mk.inj h3).2)
    exact Prod.ext h4 h2
  · -- the smoothings
    rintro ⟨z, i⟩
    have hover : (hopf.cable m).isOver (z, i) = decide (i = 1 ∨ i = 3) := by
      show PD.overOfOdd (fun _ => true) ((hopf.cableTriple m z).1, i) = _
      unfold PD.overOfOdd
      simp
    have hs : s (cr.symm (crN z)) = s z := congrArg s (cr.symm_apply_apply z)
    show (crN ((hopf.cable m).smooth s (z, i)).1, ((hopf.cable m).smooth s (z, i)).2) =
      (crN z, StateCircles.Contraction.crossingSmooth (s (cr.symm (crN z))) i)
    rw [hs]
    unfold PD.smooth StateCircles.Contraction.crossingSmooth
    rw [hover]
    split_ifs <;> rfl

end

section

variable (m : hopf.Component → ℕ) {n k : ℕ}
  (ha : m (hopf.componentOf (hopfCrossing 0, 0)) = n)
  (hb : m (hopf.componentOf (hopfCrossing 0, 1)) = k)

include ha hb in
/-- A cable of the Hopf link from which one component is removed has no crossings. -/
theorem numCrossings_hopf_cable_of_mul_eq_zero (h : n * k = 0) :
    (hopf.cable m).numCrossings = 0 := by
  obtain ⟨s00, s01, s02, s03, s10, s11, s12, s13⟩ := strandMult_hopf m ha hb
  show ∑ c : Fin 2, hopf.strandMult m (hopfCrossing c, 1) * hopf.strandMult m (hopfCrossing c, 0) =
    0
  rw [Fin.sum_univ_two, s01, s00, s11, s10, h, mul_comm, h]

include ha hb in
/-- A cable of the Hopf link from which one component is removed consists of the copies of the
other component, without crossings. -/
theorem loops_hopf_cable_of_mul_eq_zero (h : n * k = 0) : (hopf.cable m).loops = n + k := by
  obtain ⟨s00, s01, s02, s03, s10, s11, s12, s13⟩ := strandMult_hopf m ha hb
  have h0 : ¬ hopf.InCable m (hopfCrossing 0) := by
    rintro ⟨h1, h2⟩
    rw [s00] at h1
    rw [s01] at h2
    exact absurd h (Nat.mul_pos h1 h2).ne'
  have h1 : ¬ hopf.InCable m (hopfCrossing 1) := by
    rintro ⟨h1, h2⟩
    rw [s10] at h1
    rw [s11] at h2
    exact absurd h (Nat.mul_pos h2 h1).ne'
  have hall : ∀ c : hopf.Crossing, ¬ hopf.InCable m c := fun c => by
    rcases hopfCrossing_cases c with rfl | rfl
    · exact h0
    · exact h1
  show (∑ i : hopf.Component,
    if ∀ d : hopf.Dart, hopf.componentOf d = i → ¬ hopf.InCable m d.1 then m i else 0) = n + k
  have hsum : ∀ i : hopf.Component,
      (if ∀ d : hopf.Dart, hopf.componentOf d = i → ¬ hopf.InCable m d.1 then m i else 0) =
        m i :=
    fun i => if_pos fun (d : hopf.Dart) _ => hall d.1
  rw [Finset.sum_congr rfl fun i _ => hsum i,
    Fintype.sum_eq_add _ _ hopf_component.1 fun x hx =>
      absurd (hopf_component.2 x) (not_or.2 hx)]
  exact congrArg₂ (· + ·) ha hb

end

end LinkPoly.HomflyExample

namespace LinkPoly

open Finset

/-- A sum over the states of `2 n` crossings that come in `n` pairs, in which every crossing
contributes `x` or `y` according to its smoothing, and a state has one circle and one more for
every pair smoothed in the same way. -/
theorem sum_states_pairs {R : Type*} [CommRing R] (x y δ : R) (n : ℕ) {C : Type*} [Fintype C]
    [DecidableEq C] (cr : C ≃ Fin 2 × Fin n) :
    ∑ s : C → Bool, x ^ (univ.filter fun c => s c = false).card *
        y ^ (univ.filter fun c => s c = true).card *
        δ ^ (1 + ∑ k : Fin n, if s (cr.symm (0, k)) = s (cr.symm (1, k)) then 1 else 0) =
      δ * (x ^ 2 * δ + 2 * (x * y) + y ^ 2 * δ) ^ n := by
  classical
  let w : Bool → R := fun p => if p = true then y else x
  let F : Bool × Bool → R := fun pq => w pq.1 * w pq.2 * δ ^ (if pq.1 = pq.2 then 1 else 0)
  -- the weight of a state as a product over the crossings
  have h1 : ∀ s : C → Bool, x ^ (univ.filter fun c => s c = false).card *
      y ^ (univ.filter fun c => s c = true).card = ∏ c, w (s c) := by
    intro s
    have hf : (univ.filter fun c => ¬ s c = true) = univ.filter fun c => s c = false :=
      Finset.filter_congr fun c _ => by simp
    show _ = ∏ c, if s c = true then y else x
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hf, mul_comm]
  have h2 : ∀ s : C → Bool, ∏ c, w (s c) =
      ∏ k : Fin n, w (s (cr.symm (0, k))) * w (s (cr.symm (1, k))) := by
    intro s
    rw [← Equiv.prod_comp cr.symm, Fintype.prod_prod_type_right]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fin.prod_univ_two]
  have h3 : ∀ s : C → Bool, x ^ (univ.filter fun c => s c = false).card *
      y ^ (univ.filter fun c => s c = true).card *
      δ ^ (1 + ∑ k : Fin n, if s (cr.symm (0, k)) = s (cr.symm (1, k)) then 1 else 0) =
      δ * ∏ k : Fin n, F (s (cr.symm (0, k)), s (cr.symm (1, k))) := by
    intro s
    rw [h1, h2, pow_add, pow_one, ← Finset.prod_pow_eq_pow_sum]
    have hF : ∏ k : Fin n, F (s (cr.symm (0, k)), s (cr.symm (1, k))) =
        (∏ k : Fin n, w (s (cr.symm (0, k))) * w (s (cr.symm (1, k)))) *
          ∏ k : Fin n, δ ^ (if s (cr.symm (0, k)) = s (cr.symm (1, k)) then 1 else 0) :=
      Finset.prod_mul_distrib
    rw [hF]
    ring
  simp_rw [h3]
  rw [← Finset.mul_sum]
  congr 1
  -- the states are the families of pairs of smoothings
  let Φ : (C → Bool) ≃ (Fin n → Bool × Bool) :=
    { toFun := fun s k => (s (cr.symm (0, k)), s (cr.symm (1, k)))
      invFun := fun g c => if (cr c).1 = 0 then (g (cr c).2).1 else (g (cr c).2).2
      left_inv := by
        intro s
        funext c
        have hc : cr.symm ((cr c).1, (cr c).2) = c := by simp
        rcases Fin.exists_fin_two.1 ⟨(cr c).1, rfl⟩ with h | h
        · simp only [h, if_true]
          rw [← h, hc]
        · have h0 : (cr c).1 ≠ 0 := by rw [h]; decide
          simp only [h0, if_false]
          rw [← h, hc]
      right_inv := by
        intro g
        funext k
        simp }
  have h4 : ∑ s : C → Bool, ∏ k : Fin n, F (s (cr.symm (0, k)), s (cr.symm (1, k))) =
      ∑ g : Fin n → Bool × Bool, ∏ k, F (g k) :=
    Equiv.sum_comp Φ fun g => ∏ k, F (g k)
  rw [h4]
  have h5 := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Bool × Bool)))
    (fun _ pq => F pq)
  rw [Fintype.piFinset_univ] at h5
  rw [← h5, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [F, w]
  simp
  ring

open HomflyExample

variable {R : Type*} [CommRing R]

/-- **The Kauffman state sum of the cables of the Hopf link** in which one component is drawn
once: when the other component is drawn `n` times the sum is `δ (-A ^ 4 - A ^ (-4)) ^ n`, with
the value `δ = -A ^ 2 - A ^ (-2)` of a circle.  Each copy encircles the component drawn once, and
a circle around a strand multiplies the bracket by `-A ^ 4 - A ^ (-4)`. -/
theorem bracketAt_hopf_cable_of_eq_one (A : Rˣ) (m : hopf.Component → ℕ)
    (hb : m (hopf.componentOf (hopfCrossing 0, 1)) = 1) :
    bracketAt A (hopf.cable m) = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) *
      (-(A : R) ^ 4 - ((A⁻¹ : Rˣ) : R) ^ 4) ^ m (hopf.componentOf (hopfCrossing 0, 0)) := by
  have hxy : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  rcases Nat.eq_zero_or_pos (m (hopf.componentOf (hopfCrossing 0, 0))) with h0 | hn
  · rw [bracketAt_of_numCrossings_eq_zero A _
      (numCrossings_hopf_cable_of_mul_eq_zero m h0 hb (Nat.zero_mul 1)),
      loops_hopf_cable_of_mul_eq_zero m h0 hb (Nat.zero_mul 1), h0, pow_zero, mul_one, zero_add,
      pow_one]
  · obtain ⟨cr, hcr⟩ := exists_equiv_numCircles_hopf_cable m rfl hb hn
    unfold bracketAt
    rw [Finset.sum_congr rfl fun s _ => by rw [hcr s]]
    rw [sum_states_pairs (A : R) ((A⁻¹ : Rˣ) : R) (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) _ cr]
    congr 2
    linear_combination (-2 * (A : R) * ((A⁻¹ : Rˣ) : R)) * hxy

/-- The Kauffman state sum of the cables of the Hopf link from which one component is removed:
the copies of the other component are circles without crossings. -/
theorem bracketAt_hopf_cable_of_eq_zero (A : Rˣ) (m : hopf.Component → ℕ)
    (hb : m (hopf.componentOf (hopfCrossing 0, 1)) = 0) :
    bracketAt A (hopf.cable m) = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^
      m (hopf.componentOf (hopfCrossing 0, 0)) := by
  rw [bracketAt_of_numCrossings_eq_zero A _
    (numCrossings_hopf_cable_of_mul_eq_zero m rfl hb (Nat.mul_zero _)),
    loops_hopf_cable_of_mul_eq_zero m rfl hb (Nat.mul_zero _), add_zero]

open Polynomial in
/-- The multi-bracket of the standard code of the Hopf link when the colour of the second
component is a multiple of the core `z`: the first colour is evaluated at `-A ^ 4 - A ^ (-4)`,
the value of a circle around a strand, and the second at the value of a circle. -/
theorem multiBracketAt_hopf_of_support_subset_one (A : Rˣ) (p : hopf.Component → R[X])
    (h : (p (hopf.componentOf (hopfCrossing 0, 1))).support ⊆ {1}) :
    multiBracketAt A hopf p =
      (p (hopf.componentOf (hopfCrossing 0, 0))).eval (-(A : R) ^ 4 - ((A⁻¹ : Rˣ) : R) ^ 4) *
        (p (hopf.componentOf (hopfCrossing 0, 1))).eval (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) := by
  classical
  have hab : hopf.componentOf (hopfCrossing 0, 0) ≠ hopf.componentOf (hopfCrossing 0, 1) :=
    hopf_component.1
  have hall : ∀ x : hopf.Component, x ≠ hopf.componentOf (hopfCrossing 0, 0) ∧
      x ≠ hopf.componentOf (hopfCrossing 0, 1) → False := fun x hx =>
    absurd (hopf_component.2 x) (not_or.2 hx)
  let g : hopf.Component → R := fun i =>
    if i = hopf.componentOf (hopfCrossing 0, 0) then -(A : R) ^ 4 - ((A⁻¹ : Rˣ) : R) ^ 4
    else -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2
  have hga : g (hopf.componentOf (hopfCrossing 0, 0)) = -(A : R) ^ 4 - ((A⁻¹ : Rˣ) : R) ^ 4 :=
    if_pos rfl
  have hgb : g (hopf.componentOf (hopfCrossing 0, 1)) = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 :=
    if_neg hab.symm
  have key : ∀ m ∈ Fintype.piFinset fun i => (p i).support,
      bracketAt A (hopf.cable m) = ∏ i, g i ^ m i := by
    intro m hm
    have hmb : m (hopf.componentOf (hopfCrossing 0, 1)) = 1 :=
      Finset.mem_singleton.1 (h (Fintype.mem_piFinset.1 hm _))
    rw [bracketAt_hopf_cable_of_eq_one A m hmb,
      Fintype.prod_eq_mul _ _ hab fun x hx => (hall x hx).elim, hga, hgb, hmb, pow_one, mul_comm]
  unfold multiBracketAt
  rw [Finset.sum_congr rfl fun m hm => by rw [key m hm],
    sum_piFinset_prod_coeff_mul_prod_pow p g,
    Fintype.prod_eq_mul _ _ hab fun x hx => (hall x hx).elim, hga, hgb]

open Polynomial in
/-- The multi-bracket of the standard code of the Hopf link when the colour of the second
component is a constant: the second component is removed, and both colours are evaluated at the
value of a circle. -/
theorem multiBracketAt_hopf_of_support_subset_zero (A : Rˣ) (p : hopf.Component → R[X])
    (h : (p (hopf.componentOf (hopfCrossing 0, 1))).support ⊆ {0}) :
    multiBracketAt A hopf p =
      (p (hopf.componentOf (hopfCrossing 0, 0))).eval (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) *
        (p (hopf.componentOf (hopfCrossing 0, 1))).eval (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) := by
  classical
  have hab : hopf.componentOf (hopfCrossing 0, 0) ≠ hopf.componentOf (hopfCrossing 0, 1) :=
    hopf_component.1
  have hall : ∀ x : hopf.Component, x ≠ hopf.componentOf (hopfCrossing 0, 0) ∧
      x ≠ hopf.componentOf (hopfCrossing 0, 1) → False := fun x hx =>
    absurd (hopf_component.2 x) (not_or.2 hx)
  have key : ∀ m ∈ Fintype.piFinset fun i => (p i).support,
      bracketAt A (hopf.cable m) =
        ∏ i : hopf.Component, (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ m i := by
    intro m hm
    have hmb : m (hopf.componentOf (hopfCrossing 0, 1)) = 0 :=
      Finset.mem_singleton.1 (h (Fintype.mem_piFinset.1 hm _))
    rw [bracketAt_hopf_cable_of_eq_zero A m hmb,
      Fintype.prod_eq_mul _ _ hab fun x hx => (hall x hx).elim, hmb, pow_zero, mul_one]
  unfold multiBracketAt
  rw [Finset.sum_congr rfl fun m hm => by rw [key m hm],
    sum_piFinset_prod_coeff_mul_prod_pow p fun _ => -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2,
    Fintype.prod_eq_mul _ _ hab fun x hx => (hall x hx).elim]

end LinkPoly
