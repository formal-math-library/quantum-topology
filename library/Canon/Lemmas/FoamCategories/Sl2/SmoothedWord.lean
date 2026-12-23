/-
Two-valued functions alternating along the circles of a smoothed sliced link diagram.
-/
import Canon.Diagram.Circle
import Canon.Lemmas.Diagram.SlicedPlanar
import Canon.Lemmas.FoamCategories.Sl2.SmoothedStrands
import Mathlib.Data.List.GetD

/-!
# Alternating functions on a smoothed word

With its crossings smoothed a sliced link diagram is a family of circles.  A function on the ends
of its pieces that changes at every line and along every piece is given by its value at one end
of each circle, which may be chosen freely.

## Main definitions

* `FoamCat.smoothThrough`: the strands of a piece after smoothing.
* `FoamCat.IsFlipping`: the alternating functions.
* `FoamCat.circleEnd`: an end on each circle of a state.
* `FoamCat.IsArcAt`: the arc of the code at an end of a piece.

## Main results

* `FoamCat.exists_isFlipping`: the values on the circles are free.
* `FoamCat.exists_isArcAt`, `FoamCat.exists_end_of_edge`: the arcs and the ends.
* `FoamCat.IsArcAt.xor_circle`: the values on the circles determine the values at all ends, up to
  changes that do not depend on the function.
-/

namespace FoamCat

open Diagram Sliced Function
open BorderedKnot.StateSum (Reaches)

/-- The strands of a piece when a crossing is smoothed: `t` tells whether it gets the
`1`-smoothing, which is horizontal at `crossPos` and vertical at `crossNeg`. -/
def smoothThrough (t : Bool) : Elementary → Bool × ℕ → Bool × ℕ
  | .crossPos, x => if t then (x.1, 1 - x.2) else (!x.1, x.2)
  | .crossNeg, x => if t then (!x.1, x.2) else (x.1, 1 - x.2)
  | e, x => e.through x

variable {w : List (List Elementary)}

/-- A function that changes at every line and along every piece of the word with its crossings
smoothed by `σ`, the crossings numbered in reading order. -/
structure IsFlipping (w : List (List Elementary)) (σ : ℕ → Bool) (β : ℕ × Bool × ℕ → Bool) :
    Prop where
  cross : ∀ g, IsEnd w g → β (Sliced.cross g) = !β g
  piece : ∀ j s₁ e s₂, w[j]? = some (s₁ ++ e :: s₂) → ∀ side, ∀ loc < e.ends side,
    β (j, (smoothThrough (σ (crossingsBefore w j s₁)) e (side, loc)).1,
        simpleEnds s₁ (smoothThrough (σ (crossingsBefore w j s₁)) e (side, loc)).1 +
          (smoothThrough (σ (crossingsBefore w j s₁)) e (side, loc)).2) =
      !β (j, side, simpleEnds s₁ side + loc)

variable {σ : ℕ → Bool} {β β' : ℕ × Bool × ℕ → Bool} {g h : ℕ × Bool × ℕ}

/-- Along a piece without crossing it changes. -/
theorem IsFlipping.exit (hβ : IsFlipping w σ β) (hg : IsEnd w g)
    (hc : isCrossEnd w g = false) : β (Sliced.exit w g) = !β g := by
  obtain ⟨s₁, e, s₂, loc, hrow, hloc, ha⟩ := hg.exists_piece
  obtain ⟨j, side, a⟩ := g
  obtain rfl : a = simpleEnds s₁ side + loc := ha
  rw [isCrossEnd_of_piece hrow side hloc] at hc
  have h := hβ.piece j s₁ e s₂ hrow side loc hloc
  rw [exit_eq w j s₁ s₂ e hrow side loc hloc]
  cases e <;> simp [Elementary.isCross] at hc <;> exact h

/-- Along a strand it is constant up to the next crossing. -/
theorem IsFlipping.next (hβ : IsFlipping w σ β) (hg : IsEnd w g)
    (hc : isCrossEnd w g = false) : β (Sliced.next w g) = β g := by
  rw [Sliced.next, hβ.cross _ hg.exit, hβ.exit hg hc, Bool.not_not]

/-- It is constant along the steps of a strand before a crossing. -/
theorem IsFlipping.iterate_next (hw : IsSliced w 0 0) (hβ : IsFlipping w σ β) (hg : IsEnd w g) :
    ∀ k, (∀ i < k, isCrossEnd w ((Sliced.next w)^[i] g) = false) →
      β ((Sliced.next w)^[k] g) = β g
  | 0, _ => rfl
  | k + 1, hk => by
    rw [iterate_succ_apply', hβ.next (hg.iterate_next hw k) (hk k (by omega)),
      hβ.iterate_next hw hg k fun i hi => hk i (by omega)]

/-- It takes the same value at an end and at its first crossing. -/
theorem IsFlipping.firstCross (hw : IsSliced w 0 0) (hβ : IsFlipping w σ β) (hg : IsEnd w g)
    (h₁ : FirstCross w g h) : β h = β g := by
  obtain ⟨k, hlt, -, rfl⟩ := h₁
  exact hβ.iterate_next hw hg k hlt

/-- It is constant along a strand without crossings. -/
theorem IsFlipping.leads (hw : IsSliced w 0 0) (hβ : IsFlipping w σ β) (hg : IsEnd w g)
    (hfree : ¬ Reaches w g) (h₁ : Leads w g h) : β h = β g := by
  obtain ⟨k, rfl⟩ := h₁
  exact hβ.iterate_next hw hg k fun i _ =>
    Bool.eq_false_iff.2 fun hc => hfree ⟨i, hc⟩

/-- The smoothing of a dart, read on the word. -/
def turnDart (w : List (List Elementary)) (s : Fin ((dartEnds w).length / 4) → Bool)
    (d : Fin ((dartEnds w).length / 4) × ZMod 4) : Fin ((dartEnds w).length / 4) × ZMod 4 :=
  if PD.overOfOdd (fun c => isNegEnd w ((dartEnds w).getD (4 * c.val) (0, false, 0))) d = s d.1
  then (d.1, d.2 + 1) else (d.1, d.2 - 1)

/-- A state as a function of the numbers of the crossings. -/
def stateBit {D : PD} (s : D.State) (n : ℕ) : Bool :=
  if h : n < D.numCrossings then s ⟨n, h⟩ else false

/-- An end of the word on each circle of a state of its code: of the first dart of the circle,
or the leader of the circle. -/
def circleEnd (w : List (List Elementary)) {D : PD} {s : D.State} : D.Circle s → ℕ × Bool × ℕ :=
  Sum.elim (fun d => (dartEnds w).getD (4 * d.1.1.val + d.1.2.val) (0, false, 0))
    (fun l => (freeLeaders w).getD l.val (0, false, 0))

/-- **The smoothed ends of a crossing are the darts that the smoothing joins.** -/
theorem exists_dartEnd_turnDart {j : ℕ} {s₁ s₂ : List Elementary} {e : Elementary}
    (hrow : w[j]? = some (s₁ ++ e :: s₂)) (he : e.isCross = true)
    (s : Fin ((dartEnds w).length / 4) → Bool) {t : Bool}
    (ht : ∀ c : Fin ((dartEnds w).length / 4), c.val = crossingsBefore w j s₁ → s c = t)
    (side : Bool) {loc : ℕ} (hloc : loc < 2) :
    ∃ d, dartEnd w d = (j, side, simpleEnds s₁ side + loc) ∧
      dartEnd w (turnDart w s d) = (j, (smoothThrough t e (side, loc)).1,
        simpleEnds s₁ (smoothThrough t e (side, loc)).1 + (smoothThrough t e (side, loc)).2) := by
  obtain ⟨c, h0, h1, h2, h3⟩ := exists_crossing_dartEnd hrow he
  have hc : c.val = crossingsBefore w j s₁ := by
    have h := idxOf_dartEnds_div_four w j s₁ s₂ e hrow he false 0 (Nat.succ_pos 1)
    rw [Nat.add_zero, ← h0, dartEnd_eq_getElem, (dartEnds_nodup w).idxOf_getElem] at h
    rw [← h]
    show c.val = (4 * c.val + (0 : ZMod 4).val) / 4
    rw [show (0 : ZMod 4).val = 0 from rfl]
    omega
  have hneg : isNegEnd w ((dartEnds w).getD (4 * c.val) (0, false, 0)) =
      decide (e = Elementary.crossNeg) := by
    rw [hc]
    exact isNegEnd_getD_dartEnds w j s₁ s₂ e hrow he
  have hturn : ∀ i, turnDart w s (c, i) =
      if (decide (i = 1 ∨ i = 3) == decide (e = Elementary.crossNeg)) = t then (c, i + 1)
      else (c, i - 1) := fun i => by
    simp only [turnDart, PD.overOfOdd, hneg, ht c hc]
  obtain ⟨a₀₁, a₁₂, a₂₃, a₃₀, -, b₂₁, b₃₂, b₀₃⟩ :
      (0 : ZMod 4) + 1 = 1 ∧ (1 : ZMod 4) + 1 = 2 ∧ (2 : ZMod 4) + 1 = 3 ∧ (3 : ZMod 4) + 1 = 0 ∧
      (1 : ZMod 4) - 1 = 0 ∧ (2 : ZMod 4) - 1 = 1 ∧ (3 : ZMod 4) - 1 = 2 ∧
        (0 : ZMod 4) - 1 = 3 := by decide
  obtain ⟨n₀₁, n₀₃, n₂₁, n₂₃⟩ :
      (0 : ZMod 4) ≠ 1 ∧ (0 : ZMod 4) ≠ 3 ∧ (2 : ZMod 4) ≠ 1 ∧ (2 : ZMod 4) ≠ 3 := by decide
  rcases (show loc = 0 ∨ loc = 1 by omega) with rfl | rfl <;> cases side <;>
    [refine ⟨(c, 0), by simpa using h0, ?_⟩; refine ⟨(c, 3), by simpa using h3, ?_⟩;
     refine ⟨(c, 1), by simpa using h1, ?_⟩; refine ⟨(c, 2), by simpa using h2, ?_⟩]
  all_goals
    rw [hturn]
    cases e <;> simp [Elementary.isCross] at he <;> cases t <;>
      simp [smoothThrough, n₀₁, n₀₃, n₂₁, n₂₃, a₀₁, a₁₂, a₂₃, a₃₀, b₂₁, b₃₂, b₀₃, h0, h1,
        h2, h3]

/-- A function changes from a dart to the one that the smoothing joins with it. -/
theorem IsFlipping.turn (hβ : IsFlipping w σ β) (s : Fin ((dartEnds w).length / 4) → Bool)
    (hσ : ∀ c, σ c.val = s c) (d : Fin ((dartEnds w).length / 4) × ZMod 4) :
    β (dartEnd w (turnDart w s d)) = !β (dartEnd w d) := by
  obtain ⟨c, i⟩ := d
  obtain ⟨j, s₁, e, s₂, hrow, he, h0, h1, h2, h3⟩ := exists_piece_dartEnd c
  have key : ∀ side, ∀ loc < 2, dartEnd w (c, i) = (j, side, simpleEnds s₁ side + loc) →
      β (dartEnd w (turnDart w s (c, i))) = !β (dartEnd w (c, i)) := by
    intro side loc hloc heq
    obtain ⟨d, hd, hd'⟩ := exists_dartEnd_turnDart hrow he s
      (t := σ (crossingsBefore w j s₁)) (fun c' hc' => by rw [← hc', hσ]) side hloc
    obtain rfl : d = (c, i) := dartEnd_injective (hd.trans heq.symm)
    rw [hd', heq]
    exact hβ.piece j s₁ e s₂ hrow side loc (by
      cases e <;> cases side <;> simp_all [Elementary.ends, Elementary.isCross])
  have h : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases h i with rfl | rfl | rfl | rfl
  · exact key false 0 (by omega) (by simpa using h0)
  · exact key false 1 (by omega) (by simpa using h1)
  · exact key true 1 (by omega) (by simpa using h2)
  · exact key true 0 (by omega) (by simpa using h3)

open InvolutionPair in
/-- Two fixed point free involutions: no point is joined to its partner by their composite. -/
theorem not_sameCycle_apply {X : Type*} {e a : Equiv.Perm X} (he : ∀ d, e (e d) = d)
    (ha : ∀ d, a (a d) = d) (he' : ∀ d, e d ≠ d) (ha' : ∀ d, a d ≠ d) (d : X) :
    ¬ (a * e).SameCycle d (e d) := by
  rintro ⟨k, hk⟩
  rcases Int.even_or_odd' k with ⟨i, rfl | rfl⟩
  · refine he' (((a * e) ^ i) d) ?_
    rw [apply_zpow_mul he ha, ← hk, ← Equiv.Perm.mul_apply, ← zpow_add,
      show -i + 2 * i = i by ring]
  · refine ha' (e (((a * e) ^ i) d)) ?_
    rw [show a (e (((a * e) ^ i) d)) = (a * e) (((a * e) ^ i) d) from rfl,
      apply_zpow_mul he ha, ← hk, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
      ← zpow_add, ← zpow_one_add, show -i + (2 * i + 1) = 1 + i by ring]

/-- The code of a sliced link diagram, without the case distinction. -/
abbrev wordPD (w : List (List Elementary)) (hw : IsSliced w 0 0) : PD :=
  haveI : Fact (IsPlanarPairing (edgeFun w)) :=
    ⟨⟨(edgeFun_pairing hw).1,
      faceCount_edgeFun hw (edgeFun_pairing hw).1 (edgeFun_pairing hw).2⟩⟩
  { numCrossings := (dartEnds w).length / 4
    edge := edgeFun w
    edge_edge := (edgeFun_pairing hw).1
    edge_ne := (edgeFun_pairing hw).2
    isOver := PD.overOfOdd fun c => isNegEnd w ((dartEnds w).getD (4 * c.val) (0, false, 0))
    isOver_rot := PD.overOfOdd_rot _
    loops := (freeLeaders w).length }

/-- A sliced link diagram has this code. -/
theorem toPD_eq_wordPD (hw : IsSliced w 0 0) : toPD w = wordPD w hw := by
  rw [toPD_eq]
  exact dif_pos (And.intro hw (edgeFun_pairing hw))

variable {D : PD} {s : D.State}

/-- **The values on the circles are free.** -/
theorem exists_isFlipping (hw : IsSliced w 0 0) (hD : toPD w = D) (v : D.Circle s → Bool) :
    ∃ β, IsFlipping w (stateBit s) β ∧ ∀ c, β (circleEnd w c) = v c := by
  classical
  obtain rfl : D = wordPD w hw := hD.symm.trans (toPD_eq_wordPD hw)
  let D := wordPD w hw
  have he : ∀ d, D.edgePerm (D.edgePerm d) = d := D.edge_edge
  have ha : ∀ d, D.smoothPerm s (D.smoothPerm s d) = d := D.smooth_involutive s
  have he' : ∀ d, D.edgePerm d ≠ d := D.edge_ne
  have ha' : ∀ d, D.smoothPerm s d ≠ d := fun d h => by
    have h₁ : ∀ i : ZMod 4, i + 1 ≠ i ∧ i - 1 ≠ i := by decide
    replace h : D.smooth s d = d := h
    rw [PD.smooth] at h
    split at h <;> simp only [Prod.ext_iff] at h
    exacts [(h₁ d.2).1 h.2, (h₁ d.2).2 h.2]
  set P := D.smoothPerm s * D.edgePerm with hP
  let χ : D.Dart → Bool := fun d => decide (¬ P.SameCycle (D.circleRoot s d) d)
  have hχe : ∀ d, χ (D.edgePerm d) = !χ d := fun d => by
    have hr : D.circleRoot s (D.edgePerm d) = D.circleRoot s d :=
      (D.circleRoot_eq_of_circleRel (InvolutionPair.circleRel_apply_left he d)).symm
    have hne := not_sameCycle_apply he ha he' ha' d
    have hor := D.circleRel_circleRoot s d
    simp only [χ, hr]
    rcases hor with h | h
    · have h₁ : P.SameCycle (D.circleRoot s d) d := h.symm
      have h₂ : ¬ P.SameCycle (D.circleRoot s d) (D.edgePerm d) := fun h' => hne (h.trans h')
      rw [decide_eq_true h₂, decide_eq_false (not_not_intro h₁)]
      rfl
    · have h' := InvolutionPair.sameCycle_apply_apply he ha h
      rw [he] at h'
      have h₁ : P.SameCycle (D.circleRoot s d) (D.edgePerm d) := h'.symm
      have h₂ : ¬ P.SameCycle (D.circleRoot s d) d := fun h'' => hne (h''.symm.trans h₁)
      rw [decide_eq_false (not_not_intro h₁), decide_eq_true h₂]
      rfl
  have hχa : ∀ d, χ (D.smoothPerm s d) = !χ d := fun d => by
    have hr : D.circleRoot s (D.smoothPerm s d) = D.circleRoot s d :=
      (D.circleRoot_eq_of_circleRel (InvolutionPair.circleRel_apply_right he ha d)).symm
    have hs : P.SameCycle (D.edgePerm d) (D.smoothPerm s d) := ⟨1, by simp [hP, he]⟩
    rw [← hχe d]
    simp only [χ, hr, D.circleRoot_eq_of_circleRel (InvolutionPair.circleRel_apply_left he d)]
    exact decide_eq_decide.2 (not_congr ⟨fun h => h.trans hs.symm, fun h => h.trans hs⟩)
  let f : D.Dart → Bool := fun d => xor (v (D.dartCircle s d)) (χ d)
  let β : ℕ × Bool × ℕ → Bool := fun g =>
    if h : ∃ d : D.Dart, FirstCross w g (dartEnd w d) then f h.choose
    else if h : ∃ p : Fin D.loops × Bool, Leads w
      ((freeLeaders w).getD p.1.val (0, false, 0)) (dirEnd p.2 g) then
      xor h.choose.2 (v (D.loopCircle s h.choose.1))
    else false
  have hmeet : ∀ g d, FirstCross w g (dartEnd w d) → β g = f d := fun g d hd => by
    have h : ∃ d : D.Dart, FirstCross w g (dartEnd w d) := ⟨d, hd⟩
    simp only [β, dif_pos h]
    rw [show h.choose = d from dartEnd_injective (h.choose_spec.unique hd)]
  have hdart : ∀ g, IsEnd w g → Reaches w g →
      ∃ d : D.Dart, FirstCross w g (dartEnd w d) := fun g hg hm => by
    obtain ⟨D', hD'⟩ := (exists_firstCross_of_reaches hm)
    obtain ⟨d, hd⟩ := exists_dartEnd_eq
      (mem_dartEnds_iff.2 ⟨hD'.isEnd hw hg, hD'.isCrossEnd_eq⟩)
    exact ⟨d, by rwa [hd]⟩
  have hlead : ∀ l : Fin D.loops, (freeLeaders w).getD l.val (0, false, 0) =
      (freeLeaders w)[l.1]'l.2 := fun l => List.getD_eq_getElem _ _ l.2
  have hnone : ∀ g, ¬ Reaches w g → ¬ ∃ d : D.Dart, FirstCross w g (dartEnd w d) :=
    fun g hm h => hm (meets_of_firstCross h.choose_spec)
  have hfree : ∀ g, IsEnd w g → ¬ Reaches w g → ∀ l e,
      Leads w ((freeLeaders w).getD l (0, false, 0)) (dirEnd e g) → ∀ hl : l < D.loops,
      β g = xor e (v (D.loopCircle s ⟨l, hl⟩)) := fun g hg hm l e h hl => by
    have hex : ∃ p : Fin D.loops × Bool, Leads w
        ((freeLeaders w).getD p.1.val (0, false, 0)) (dirEnd p.2 g) := ⟨(⟨l, hl⟩, e), h⟩
    simp only [β, dif_neg (hnone g hm), dif_pos hex]
    have h₁ := hex.choose_spec
    rw [hlead] at h₁
    rw [hlead ⟨l, hl⟩] at h
    obtain ⟨h₂, h₃⟩ := freeLeader_unique hw hg (i := hex.choose.1) (i' := ⟨l, hl⟩) h₁ h
    rw [h₃, show hex.choose.1 = ⟨l, hl⟩ from h₂]
  have hcross : ∀ g, IsEnd w g → β (Sliced.cross g) = !β g := fun g hg => by
    by_cases hm : Reaches w g
    · obtain ⟨d, hd⟩ := hdart _ (hg.cross hw) (reaches_of_cross hw (hg.cross hw)
        (by rwa [hg.cross_cross hw]))
      rw [hmeet _ _ hd, hmeet g (D.edgePerm d)
        ((hd.reverse hw hg _).1 (firstCross_edgeFun hw d))]
      simp [f, hχe d, show D.dartCircle s (D.edgePerm d) = D.dartCircle s d from
        D.dartCircle_edge s d]
    · obtain ⟨i, e, hi⟩ := exists_freeLeader hw hg hm
      have hi' := hi
      rw [← hlead i] at hi'
      rw [hfree g hg hm i e hi' i.2,
        hfree _ (hg.cross hw) (fun h => hm (reaches_of_cross hw hg h)) i (!e)
        (by cases e <;> simpa [dirEnd, hg.cross_cross hw, -List.getD_eq_getElem?_getD]
          using hi') i.2]
      cases e <;> simp
  have hnext : ∀ g, IsEnd w g → isCrossEnd w g = false → β (Sliced.next w g) = β g :=
    fun g hg hc => by
    by_cases hm : Reaches w g
    · obtain ⟨d, hd⟩ := hdart g hg hm
      rw [hmeet g d hd, hmeet _ d ((firstCross_next_iff hc).2 hd)]
    · obtain ⟨i, e, hi⟩ := exists_freeLeader hw hg hm
      have hgn : Leads w g (Sliced.next w g) := ⟨1, rfl⟩
      have hne : Leads w (freeLeaders w)[i.1] (dirEnd e (Sliced.next w g)) := by
        cases e
        · exact hi.trans hgn
        · exact hi.trans ((hgn.cross hw hg).symm hw ((hg.next hw).cross hw))
      rw [← hlead i] at hi hne
      rw [hfree g hg hm i e hi i.2,
        hfree _ (hg.next hw) (fun h => hm (hgn.meets h)) i e hne i.2]
  refine ⟨β, ⟨hcross, ?_⟩, ?_⟩
  · intro j s₁ e s₂ hrow side loc hloc
    by_cases he₁ : e.isCross = true
    · obtain ⟨d, hd, hd'⟩ := exists_dartEnd_turnDart hrow he₁ s
        (t := stateBit s (crossingsBefore w j s₁))
        (fun c hc => by rw [stateBit, dif_pos (hc ▸ c.2)]; exact congrArg s (Fin.ext hc)) side
        (show loc < 2 by cases e <;> cases side <;> simp_all [Elementary.ends, Elementary.isCross])
      have hself : ∀ d : D.Dart, β (dartEnd w d) = f d := fun d =>
        hmeet _ d (firstCross_self (mem_dartEnds_iff.1 (dartEnd_mem d)).2)
      rw [← hd, ← hd', hself, hself, show turnDart w s d = D.smoothPerm s d from rfl]
      simp [f, hχa d, show D.dartCircle s (D.smoothPerm s d) = D.dartCircle s d from
        D.dartCircle_smooth s d]
    · have hg := isEnd_of_piece hrow side hloc
      have hcg := (isCrossEnd_of_piece hrow side hloc).trans (Bool.eq_false_iff.2 he₁)
      have hthrough : smoothThrough (stateBit s (crossingsBefore w j s₁)) e (side, loc) =
          e.through (side, loc) := by
        cases e <;> simp [Elementary.isCross] at he₁ <;> rfl
      rw [hthrough, ← exit_eq w j s₁ s₂ e hrow side loc hloc, ← hnext _ hg hcg,
        Sliced.next, hcross _ hg.exit, Bool.not_not]
  · rintro (⟨d, hd⟩ | l)
    · have hr : D.circleRoot s d = d := (D.circleRoot_eq_self_iff s d).2 hd
      show β (dartEnd w d) = _
      rw [hmeet _ d (firstCross_self (mem_dartEnds_iff.1 (dartEnd_mem d)).2)]
      simp only [f, χ, hr, Equiv.Perm.SameCycle.refl, not_true, decide_false, Bool.xor_false]
      exact congrArg v (congrArg Sum.inl (Subtype.ext hr))
    · have hl := mem_freeLeaders hw (List.getElem_mem (l := freeLeaders w) l.2)
      show β ((freeLeaders w).getD l.val (0, false, 0)) = _
      rw [hlead l, hfree _ hl.1 hl.2.2 l false (by rw [hlead l]; exact Leads.refl _) l.2,
        Bool.false_xor]
      rfl

/-- The arc of the code on which an end of the word lies: that of the first dart along its
strand, or a component without crossings. -/
def IsArcAt (w : List (List Elementary)) {D : PD} (g : ℕ × Bool × ℕ) (e : D.Edge) : Prop :=
  (∃ d : D.Dart, FirstCross w g ((dartEnds w).getD (4 * d.1.val + d.2.val) (0, false, 0)) ∧
      e = D.edgeOf d) ∨
    ¬ Reaches w g ∧ ∃ (l : Fin D.loops) (b : Bool),
      Leads w ((freeLeaders w).getD l.val (0, false, 0)) (dirEnd b g) ∧ e = Sum.inr l

/-- Every end lies on an arc. -/
theorem exists_isArcAt (hw : IsSliced w 0 0) (hD : toPD w = D) (hg : IsEnd w g) :
    ∃ e : D.Edge, IsArcAt w g e := by
  obtain rfl : D = wordPD w hw := hD.symm.trans (toPD_eq_wordPD hw)
  by_cases hm : Reaches w g
  · obtain ⟨D', hD'⟩ := (exists_firstCross_of_reaches hm)
    obtain ⟨d, rfl⟩ := exists_dartEnd_eq
      (mem_dartEnds_iff.2 ⟨hD'.isEnd hw hg, hD'.isCrossEnd_eq⟩)
    exact ⟨_, Or.inl ⟨d, hD', rfl⟩⟩
  · obtain ⟨i, b, hi⟩ := exists_freeLeader hw hg hm
    refine ⟨_, Or.inr ⟨hm, i, b, ?_, rfl⟩⟩
    rwa [List.getD_eq_getElem _ _ i.2]

/-- An end lies on one arc only. -/
theorem IsArcAt.unique (hw : IsSliced w 0 0) (hD : toPD w = D) (hg : IsEnd w g) {e e' : D.Edge}
    (h : IsArcAt w g e) (h' : IsArcAt w g e') : e = e' := by
  obtain rfl : D = wordPD w hw := hD.symm.trans (toPD_eq_wordPD hw)
  rcases h with ⟨d, hd, rfl⟩ | ⟨hm, l, b, hl, rfl⟩ <;>
    rcases h' with ⟨d', hd', rfl⟩ | ⟨hm', l', b', hl', rfl⟩
  · exact congrArg _ (dartEnd_injective (w := w) (hd.unique hd'))
  · exact absurd (meets_of_firstCross hd) hm'
  · exact absurd (meets_of_firstCross hd') hm
  · rw [List.getD_eq_getElem _ _ l.2] at hl
    rw [List.getD_eq_getElem _ _ l'.2] at hl'
    exact congrArg Sum.inr (freeLeader_unique hw hg hl hl').1

/-- The two sides of a line lie on one arc. -/
theorem IsArcAt.cross (hw : IsSliced w 0 0) (hD : toPD w = D) (hg : IsEnd w g) {e : D.Edge}
    (h : IsArcAt w g e) : IsArcAt w (Sliced.cross g) e := by
  obtain rfl : D = wordPD w hw := hD.symm.trans (toPD_eq_wordPD hw)
  rcases h with ⟨d, hd, rfl⟩ | ⟨hm, l, b, hl, rfl⟩
  · refine Or.inl ⟨(wordPD w hw).edge d, ?_,
      congrArg Sum.inl (Quotient.sound (s := (wordPD w hw).edgeSetoid) (Or.inr rfl))⟩
    have hd' : FirstCross w (Sliced.cross (Sliced.cross g)) (dartEnd w d) := by
      rw [hg.cross_cross hw]
      exact hd
    exact (hd'.reverse hw (hg.cross hw) _).1 (firstCross_edgeFun hw d)
  · refine Or.inr ⟨fun hm' => hm (reaches_of_cross hw hg hm'), l, !b, ?_, rfl⟩
    cases b <;> simpa [dirEnd, hg.cross_cross hw, -List.getD_eq_getElem?_getD] using hl

/-- The end of a dart lies on the arc of the dart. -/
theorem isArcAt_dart (hw : IsSliced w 0 0) (hD : toPD w = D) (d : D.Dart) :
    IsArcAt w ((dartEnds w).getD (4 * d.1.val + d.2.val) (0, false, 0)) (D.edgeOf d) := by
  obtain rfl : D = wordPD w hw := hD.symm.trans (toPD_eq_wordPD hw)
  exact Or.inl ⟨d, firstCross_self (mem_dartEnds_iff.1 (dartEnd_mem (w := w) d)).2, rfl⟩

/-- Every arc passes a line. -/
theorem exists_end_of_edge (hw : IsSliced w 0 0) (hD : toPD w = D) (e : D.Edge) :
    ∃ g, IsEnd w g ∧ g.2.1 = true ∧ IsArcAt w g e := by
  suffices h : ∃ g, IsEnd w g ∧ IsArcAt w g e by
    obtain ⟨g, hg, he⟩ := h
    cases hs : g.2.1
    · refine ⟨Sliced.cross g, hg.cross hw, ?_, he.cross hw hD hg⟩
      simp [Sliced.cross, hs]
    · exact ⟨g, hg, hs, he⟩
  obtain rfl : D = wordPD w hw := hD.symm.trans (toPD_eq_wordPD hw)
  rcases e with q | l
  · induction q using Quotient.inductionOn with
    | h d => exact ⟨_, (mem_dartEnds_iff.1 (dartEnd_mem (w := w) d)).1, isArcAt_dart hw hD d⟩
  · have hl := mem_freeLeaders hw (List.getElem_mem (l := freeLeaders w) l.2)
    refine ⟨(freeLeaders w).getD l.val (0, false, 0), ?_, Or.inr ⟨?_, l, false, Leads.refl _, rfl⟩⟩
    · rw [List.getD_eq_getElem _ _ l.2]
      exact hl.1
    · rw [List.getD_eq_getElem _ _ l.2]
      exact hl.2.2

/-- The ends of the circles are ends of pieces. -/
theorem isEnd_circleEnd (hw : IsSliced w 0 0) (hD : toPD w = D) (c : D.Circle s) :
    IsEnd w (circleEnd w c) := by
  obtain rfl : D = wordPD w hw := hD.symm.trans (toPD_eq_wordPD hw)
  rcases c with ⟨d, hd⟩ | l
  · exact (mem_dartEnds_iff.1 (dartEnd_mem (w := w) d)).1
  · show IsEnd w ((freeLeaders w).getD l.val (0, false, 0))
    rw [List.getD_eq_getElem _ _ l.2]
    exact (mem_freeLeaders hw (List.getElem_mem (l := freeLeaders w) l.2)).1

/-- **The values on the circles determine all values**, up to changes that do not depend on the
function. -/
theorem IsArcAt.xor_circle (hw : IsSliced w 0 0) (hD : toPD w = D) (hg : IsEnd w g) {e : D.Edge}
    (h : IsArcAt w g e) (hβ : IsFlipping w (stateBit s) β)
    (hβ' : IsFlipping w (stateBit s) β') :
    xor (β g) (β' g) =
      xor (β (circleEnd w (D.circleOf s e))) (β' (circleEnd w (D.circleOf s e))) := by
  obtain rfl : D = wordPD w hw := hD.symm.trans (toPD_eq_wordPD hw)
  let D := wordPD w hw
  rcases h with ⟨d, hd, rfl⟩ | ⟨hm, l, b, hl, rfl⟩
  · rw [← hβ.firstCross hw hg hd, ← hβ'.firstCross hw hg hd]
    let δ : D.Dart → Bool := fun d => xor (β (dartEnd w d)) (β' (dartEnd w d))
    have he : ∀ x, δ (D.edgePerm x) = δ x := fun x => by
      have hx := (mem_dartEnds_iff.1 (dartEnd_mem x)).1
      show xor (β (dartEnd w (edgeFun w x))) (β' (dartEnd w (edgeFun w x))) = _
      rw [hβ.firstCross hw (hx.cross hw) (firstCross_edgeFun hw x),
        hβ'.firstCross hw (hx.cross hw) (firstCross_edgeFun hw x), hβ.cross _ hx, hβ'.cross _ hx,
        Bool.not_xor_not]
    have ha : ∀ x, δ (D.smoothPerm s x) = δ x := fun x => by
      have hσ : ∀ c : D.Crossing, stateBit s c.val = s c := fun c => dif_pos c.2
      show xor (β (dartEnd w (turnDart w s x))) (β' (dartEnd w (turnDart w s x))) = _
      rw [hβ.turn s hσ, hβ'.turn s hσ, Bool.not_xor_not]
    have hrel : ∀ x y, (D.smoothPerm s * D.edgePerm).SameCycle x y → δ x = δ y := fun x y h =>
      Equiv.Perm.SameCycle.rel_of_forall_rel_apply (r := fun x y => δ x = δ y)
        ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩
        (fun z => by rw [Equiv.Perm.mul_apply, ha, he]) h
    show δ d = δ (D.circleRoot s d)
    rcases D.circleRel_circleRoot s d with h | h
    · exact hrel _ _ h
    · rw [hrel _ _ h, he]
  · rw [List.getD_eq_getElem _ _ l.2] at hl
    have hlead := mem_freeLeaders hw (List.getElem_mem (l := freeLeaders w) l.2)
    show _ = xor (β ((freeLeaders w).getD l.val (0, false, 0)))
      (β' ((freeLeaders w).getD l.val (0, false, 0)))
    rw [List.getD_eq_getElem _ _ l.2, ← hβ.leads hw hlead.1 hlead.2.2 hl,
      ← hβ'.leads hw hlead.1 hlead.2.2 hl]
    cases b
    · rfl
    · show _ = xor (β (Sliced.cross g)) (β' (Sliced.cross g))
      rw [hβ.cross _ hg, hβ'.cross _ hg, Bool.not_xor_not]

end FoamCat
