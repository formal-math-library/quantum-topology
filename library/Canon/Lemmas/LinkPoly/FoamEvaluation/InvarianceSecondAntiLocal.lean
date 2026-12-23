/-
The antiparallel second move read on drawn diagrams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeErasure

/-!
# The antiparallel second move on drawn diagrams

Two strands that run opposite ways bound a bigon with one negative and one positive crossing.
Whichever strand is on top, each strand goes from one of the two crossings to the other at once,
from the side `!l` to the side `l`.

* `GlFoam.DrawnDiagram.IsAntiBigon`: two such crossings.
* `GlFoam.DrawnDiagram.SecondAntiMatch`: a diagram and the one without them.
* `GlFoam.DrawnDiagram.IsCodedBy.exists_secondAntiMatch`: it is read from the codes.
-/

namespace GlFoam

namespace DrawnDiagram

open Diagram

/-- The negative crossing `A` and the positive crossing `B` bound a bigon whose sides run opposite
ways: the strand from the side `!l` of each crossing goes on to the side `l` of the other. -/
structure IsAntiBigon (D : DrawnDiagram) (A B : Fin D.numCrossings) (l : Bool) : Prop where
  /-- The crossings are different. -/
  ne : A ≠ B
  /-- `A` is negative. -/
  negative : ¬ D.IsPositive A
  /-- `B` is positive. -/
  positive : D.IsPositive B
  /-- The side from `A` to `B`. -/
  arc_negative : D.arcEnd (A, !l) = (B, l)
  /-- The side from `B` to `A`. -/
  arc_positive : D.arcEnd (B, !l) = (A, l)

/-- The diagram `D'` has an antiparallel bigon, and `D` is `D'` without its two crossings. -/
structure SecondAntiMatch (D D' : DrawnDiagram) where
  /-- The negative crossing. -/
  neg : Fin D'.numCrossings
  /-- The positive crossing. -/
  pos : Fin D'.numCrossings
  /-- The side to which the strands go on. -/
  side : Bool
  /-- They bound an antiparallel bigon. -/
  bigon : D'.IsAntiBigon neg pos side
  /-- The other crossings, arcs and components. -/
  erasure : ErasureMatch D D' {c | c = neg ∨ c = pos}

/-- The two possible shapes of an antiparallel bigon at the two crossings of a code: either both
sides are entered on the lower left or both on the lower right, and the signs differ. -/
theorem antiBigon_table : ∀ (i j : ZMod 4) (oi oj sA sB : Bool),
    oi = decide (i = 2 ∨ i = 3) → oj = decide (j = 2 ∨ j = 3) →
    decide (j = 2 ∨ j = 3) = !decide (i + 1 = 2 ∨ i + 1 = 3) →
    decide (i = 2 ∨ i = 3) = !decide (j + 1 = 2 ∨ j + 1 = 3) → oi = oj →
    sA = decide (i = 0 ∨ i = 2) → sB = decide (j = 1 ∨ j = 3) →
    ∃ l : Bool, sA = !sB ∧
      ((oi = false ∧ i + 1 = (bif !l then 2 else 3) ∧ j = (bif l then 0 else 1) ∧
          j + 1 = (bif !l then 2 else 3) ∧ i = (bif l then 0 else 1)) ∨
        (oi = true ∧ i + 1 = (bif l then 0 else 1) ∧ j = (bif !l then 2 else 3) ∧
          j + 1 = (bif l then 0 else 1) ∧ i = (bif !l then 2 else 3))) := by
  decide

variable {D D' : DrawnDiagram}

/-- **The antiparallel second move.**  A diagram whose code has an antiparallel bigon added has two
crossings that bound one, and is the other diagram with these crossings inserted. -/
theorem IsCodedBy.exists_secondAntiMatch {X Y : Σ P : PD, P.Orientation} (h : D.IsCodedBy X.1 X.2)
    (h' : D'.IsCodedBy Y.1 Y.2) {firstPositive : Bool}
    (hm : PD.AddsOrientedBigon false firstPositive X Y) : Nonempty (SecondAntiMatch D D') := by
  obtain ⟨σ, k, hin, hpos, harc, hloops⟩ := h'
  obtain ⟨a, b, hab, hrab, hrba, hoa, hob, hpar, -, he⟩ := hm
  have hpar' : Y.2.out a = Y.2.out b := by simpa using hpar
  obtain ⟨i, hi⟩ : ∃ i, a = (a.1, k a.1 + i) := ⟨a.2 - k a.1, by simp⟩
  obtain ⟨j, hj⟩ : ∃ j, b = (b.1, k b.1 + j) := ⟨b.2 - k b.1, by simp⟩
  -- what a code says at one dart
  have hout : ∀ c (i : ZMod 4), Y.2.out (c, k c + i) = decide (i = 2 ∨ i = 3) := by
    intro c i
    have h2 := Y.2.out_opp (c, k c)
    have h3 := Y.2.out_opp (c, k c + 1)
    simp only [PD.opp, (hin c).1, (hin c).2, add_assoc, show (1 + 2 : ZMod 4) = 3 by decide]
      at h2 h3
    have key : ∀ d : ZMod 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
    rcases key i with rfl | rfl | rfl | rfl <;>
      simp [(hin c).1, (hin c).2, h2, h3] <;> decide
  have hover : ∀ c (i : ZMod 4), Y.1.isOver (c, k c + i) =
      (decide (i = 0 ∨ i = 2) == Y.1.isOver (c, k c)) := by
    intro c i
    have key : ∀ f : ZMod 4 → Bool, (∀ d, f (d + 1) = !f d) →
        ∀ d, f d = (decide (d = 0 ∨ d = 2) == f 0) := by decide
    simpa using key (fun d => Y.1.isOver (c, k c + d))
      (fun d => by rw [← add_assoc]; exact Y.1.isOver_rot c _) i
  have hroti : Y.1.rot a = (a.1, k a.1 + (i + 1)) := by rw [hi]; simp [PD.rot, add_assoc]
  have hrotj : Y.1.rot b = (b.1, k b.1 + (j + 1)) := by rw [hj]; simp [PD.rot, add_assoc]
  have e₁ := Y.2.out_edge (Y.1.rot a)
  rw [hrab, hroti, hout, hj, hout] at e₁
  have e₂ := Y.2.out_edge (Y.1.rot b)
  rw [hrba, hrotj, hout, hi, hout] at e₂
  have hoa' := hover a.1 i
  rw [← hi, hoa] at hoa'
  have hob' := hover b.1 j
  rw [← hj, hob] at hob'
  obtain ⟨l, hsign, hshape⟩ := antiBigon_table i j (Y.2.out a) (Y.2.out b)
    (Y.1.isOver (a.1, k a.1)) (Y.1.isOver (b.1, k b.1))
    (by rw [← hout, ← hi]) (by rw [← hout, ← hj]) e₁ e₂ hpar'
    (by revert hoa'; cases Y.1.isOver (a.1, k a.1) <;> simp)
    (by
      revert hob'
      generalize Y.1.isOver (b.1, k b.1) = s
      clear * -
      revert s j
      decide)
  -- the arcs that form the bigon
  have harcs : ∀ c c' (m : ZMod 4), Y.1.edge (c, k c + bif !l then 2 else 3) = (c', k c' + m) →
      m = (bif l then 0 else 1) → D'.arcEnd (σ c, !l) = (σ c', l) := by
    intro c c' m hedge hm
    rw [edge_arcEnd harc c (!l), hm] at hedge
    obtain ⟨hc, hd⟩ := Prod.ext_iff.1 hedge
    simp only at hc hd
    refine Prod.ext (σ.symm_apply_eq.1 hc) ?_
    rw [hc, add_right_inj] at hd
    revert hd
    cases (D'.arcEnd (σ c, !l)).2 <;> cases l <;> simp <;> decide
  have hAB : D'.arcEnd (σ a.1, !l) = (σ b.1, l) ∧ D'.arcEnd (σ b.1, !l) = (σ a.1, l) := by
    rcases hshape with ⟨-, h₁, h₂, h₃, h₄⟩ | ⟨-, h₁, h₂, h₃, h₄⟩
    · exact ⟨harcs _ _ j (by rw [← h₁, ← hroti, hrab, ← hj]) h₂,
        harcs _ _ i (by rw [← h₃, ← hrotj, hrba, ← hi]) h₄⟩
    · refine ⟨harcs _ _ (j + 1) ?_ h₃, harcs _ _ (i + 1) ?_ h₁⟩
      · rw [← h₄, ← hi, ← hrba, Y.1.edge_edge, hrotj]
      · rw [← h₂, ← hj, ← hrab, Y.1.edge_edge, hroti]
  obtain ⟨hA, hB⟩ := hAB
  have hne : σ a.1 ≠ σ b.1 := σ.injective.ne hab
  obtain ⟨m⟩ := h.exists_erasureMatch hin hpos harc hloops (cs := [a.1, b.1])
    (by simp [hab]) he
  rcases hs : Y.1.isOver (a.1, k a.1) with _ | _ <;>
    simp only [hs, Bool.false_eq, Bool.not_eq_false', Bool.true_eq, Bool.not_eq_true'] at hsign
  · refine ⟨⟨σ a.1, σ b.1, l, ⟨hne, fun hp => by simp [(hpos _).2 hp] at hs, (hpos _).1 hsign,
      hA, hB⟩, ?_⟩⟩
    rwa [show {c | c = σ a.1 ∨ c = σ b.1} = {c | σ.symm c ∈ [a.1, b.1]} by
      ext c; simp [Equiv.symm_apply_eq]]
  · refine ⟨⟨σ b.1, σ a.1, l, ⟨hne.symm, fun hp => by simp [(hpos _).2 hp] at hsign,
      (hpos _).1 hs, hB, hA⟩, ?_⟩⟩
    rwa [show {c | c = σ b.1 ∨ c = σ a.1} = {c | σ.symm c ∈ [a.1, b.1]} by
      ext c; simp [Equiv.symm_apply_eq, or_comm]]

end DrawnDiagram

end GlFoam
