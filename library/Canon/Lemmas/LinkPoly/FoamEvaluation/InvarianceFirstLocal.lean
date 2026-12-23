/-
The curl of a first move, read on drawn diagrams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeSmoothing

/-!
# A curl on drawn diagrams

At a crossing of a curl the arc from one upper segment leads back to the lower segment below it:
on the left for a loop that runs counterclockwise, on the right for one that runs clockwise.
With this crossing erased the loop goes away; with it smoothed the loop becomes a circle of its
own and the strand goes on past it.

* `GlFoam.DrawnDiagram.CurlMatch`: a diagram and the same one with a curl.
* `GlFoam.DrawnDiagram.CurlMatch.arcRow`: the arcs through the curl.
* `GlFoam.DrawnDiagram.CurlMatch.cyclesWithin_of_mem`,
  `GlFoam.DrawnDiagram.CurlMatch.cyclesWithin_of_notMem`: the components at the curl.
* `GlFoam.DrawnDiagram.IsCodedBy.exists_curlMatch`: it is read from the codes of a first move.
-/

namespace GlFoam

open Diagram

namespace DrawnDiagram

/-- The diagram `D'` has a curl on the side `side`, and `D` is `D'` without it. -/
structure CurlMatch (D D' : DrawnDiagram) where
  /-- The crossing of the curl. -/
  curl : Fin D'.numCrossings
  /-- Whether the loop is on the left, that is runs counterclockwise. -/
  side : Bool
  /-- The loop. -/
  arc : D'.arcEnd (curl, !side) = (curl, side)
  /-- The other crossings, arcs and components. -/
  erasure : ErasureMatch D D' {curl}

namespace CurlMatch

variable {D D' : DrawnDiagram} (m : CurlMatch D D')

/-- A passage of the crossing of the curl. -/
theorem eq_or {y : Fin D'.numCrossings × Bool} (h : y.1 = m.curl) :
    y = (m.curl, !m.side) ∨ y = (m.curl, m.side) := by
  obtain ⟨c, l⟩ := y
  simp only at h
  subst h
  rcases Bool.eq_or_eq_not l m.side with rfl | rfl
  · exact .inr rfl
  · exact .inl rfl

/-- Arcs from outside come to the curl at the segment that is not ended by the loop. -/
theorem arcEnd_of_mem {y : Fin D'.numCrossings × Bool} (hy : y ≠ (m.curl, !m.side))
    (h : (D'.arcEnd y).1 = m.curl) : D'.arcEnd y = (m.curl, !m.side) :=
  (m.eq_or h).resolve_right fun e => hy (D'.arcEnd_injective (e.trans m.arc.symm))

/-- An arc of the diagram without the curl is an arc past it or runs through both of its
passages. -/
theorem arcRow (x : Fin D.numCrossings × Bool) :
    D'.arcEnd ((m.erasure.crossing x.1).1, x.2) =
        ((m.erasure.crossing (D.arcEnd x).1).1, (D.arcEnd x).2) ∨
      D'.arcEnd ((m.erasure.crossing x.1).1, x.2) = (m.curl, !m.side) ∧
        D'.arcEnd (m.curl, m.side) =
          ((m.erasure.crossing (D.arcEnd x).1).1, (D.arcEnd x).2) := by
  obtain ⟨n, hn, hS⟩ := m.erasure.arcEnd_map x
  have hout : ∀ c, (m.erasure.crossing c).1 ≠ m.curl := fun c => (m.erasure.crossing c).2
  set y : Fin D'.numCrossings × Bool := ((m.erasure.crossing x.1).1, x.2)
  cases n with
  | zero => exact .inl hn
  | succ n =>
    have h₁ : D'.arcEnd y = (m.curl, !m.side) :=
      m.arcEnd_of_mem (fun e => hout x.1 (congrArg Prod.fst e)) (hS 0 (Nat.succ_pos n))
    refine .inr ⟨h₁, ?_⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h₁, m.arc] at hn
    -- the row leaves the curl after its two passages
    cases n with
    | zero => exact absurd (congrArg Prod.fst hn).symm (hout _)
    | succ n =>
      cases n with
      | zero => exact hn
      | succ n =>
        have h₂ := hS 2 (by omega)
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h₁, m.arc,
          Function.iterate_one] at h₂
        have h₃ : D'.arcEnd (m.curl, m.side) = (m.curl, !m.side) :=
          m.arcEnd_of_mem (fun e => by simpa using congrArg Prod.snd e) h₂
        have hmem : ∀ i, D'.arcEnd^[i] (m.curl, m.side) = (m.curl, m.side) ∨
            D'.arcEnd^[i] (m.curl, m.side) = (m.curl, !m.side) := by
          intro i
          induction i with
          | zero => exact .inl rfl
          | succ i ih =>
            rw [Function.iterate_succ_apply']
            rcases ih with e | e <;> rw [e]
            · exact .inr h₃
            · exact .inl m.arc
        refine absurd ?_ (hout (D.arcEnd x).1)
        rcases hmem (n + 1 + 1) with e | e <;> exact (congrArg Prod.fst (hn.symm.trans e))

/-- A component that is the curl alone is one cycle of arcs. -/
theorem cyclesWithin_of_mem (hv : (D'.arcEnd (m.curl, m.side)).1 = m.curl) :
    cyclesWithin D'.arcPerm {x | x.1 ∈ ({m.curl} : Set _)} =
      {{x | x.1 ∈ ({m.curl} : Set _)}} := by
  set S : Set (Fin D'.numCrossings × Bool) := {x | x.1 ∈ ({m.curl} : Set _)}
  have hS : ∀ y ∈ S, y = (m.curl, !m.side) ∨ y = (m.curl, m.side) := fun y hy => m.eq_or hy
  have hcyc : ∀ y ∈ S, {z | D'.arcPerm.SameCycle y z} = S := by
    intro y hy
    have hmap : ∀ z ∈ S, D'.arcPerm z ∈ S := fun z hz => by
      rcases hS z hz with rfl | rfl
      · show (D'.arcEnd _).1 = m.curl
        rw [m.arc]
      · exact hv
    refine Set.ext fun z => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      clear h
      induction n with
      | zero => exact hy
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hmap _ ih
    · have huv : D'.arcPerm.SameCycle (m.curl, !m.side) (m.curl, m.side) :=
        ⟨1, by simp only [zpow_one]; exact m.arc⟩
      rcases hS y hy with rfl | rfl <;> rcases hS z h with rfl | rfl
      exacts [.refl _ _, huv, huv.symm, .refl _ _]
  refine Set.ext fun O => ⟨?_, ?_⟩
  · rintro ⟨y, rfl, hsub⟩
    exact hcyc y (hsub (.refl _ _))
  · rintro rfl
    exact ⟨(m.curl, m.side), (hcyc _ rfl).symm, subset_rfl⟩

/-- Where the strand leaves the curl, no cycle of arcs stays at it. -/
theorem cyclesWithin_of_notMem (hv : (D'.arcEnd (m.curl, m.side)).1 ≠ m.curl) :
    cyclesWithin D'.arcPerm {x | x.1 ∈ ({m.curl} : Set _)} = ∅ := by
  refine cyclesWithin_eq_empty fun y hy => ?_
  rcases m.eq_or hy with rfl | rfl
  · exact ⟨2, by simpa [arcPerm, m.arc] using hv⟩
  · exact ⟨1, hv⟩

end CurlMatch

/-- **The first move read on drawings.**  A diagram whose code has a curl added is the other one
with a curl; the side is that to which the loop turns, and the sign of the crossing is fixed by
the turn and by the strand that is met first. -/
theorem IsCodedBy.exists_curlMatch {D D' : DrawnDiagram} {X Y : Σ P : PD, P.Orientation}
    (h : D.IsCodedBy X.1 X.2) (h' : D'.IsCodedBy Y.1 Y.2) {ccw firstOver : Bool}
    (hm : PD.AddsOrientedCurl ccw firstOver X Y) :
    ∃ m : CurlMatch D D', m.side = ccw ∧ (D'.IsPositive m.curl ↔ firstOver ≠ ccw) := by
  obtain ⟨σ, k, hin, hpos, harc, hloops⟩ := h'
  obtain ⟨⟨c, i⟩, hd, hccw, hover, he⟩ := hm
  obtain ⟨j, rfl⟩ : ∃ j, i = k c + j := ⟨i - k c, (add_sub_cancel (k c) i).symm⟩
  have hout : ∀ j : ZMod 4, Y.2.out (c, k c + j) = decide (j = 2 ∨ j = 3) := by
    intro j
    have h2 := Y.2.out_opp (c, k c)
    have h3 := Y.2.out_opp (c, k c + 1)
    simp only [PD.opp, (hin c).1, (hin c).2, add_assoc, show (1 + 2 : ZMod 4) = 3 by decide]
      at h2 h3
    rcases (by decide : ∀ d : ZMod 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) j with
        rfl | rfl | rfl | rfl <;>
      simp [(hin c).1, (hin c).2, h2, h3] <;> decide
  have hflip : ∀ j : ZMod 4, Y.1.isOver (c, k c + j) =
      (decide (j = 0 ∨ j = 2) == Y.1.isOver (c, k c)) := by
    intro j
    have key : ∀ f : ZMod 4 → Bool, (∀ d, f (d + 1) = !f d) →
        ∀ d, f d = (decide (d = 0 ∨ d = 2) == f 0) := by decide
    simpa using key (fun d => Y.1.isOver (c, k c + d))
      (fun d => by rw [← add_assoc]; exact Y.1.isOver_rot c _) j
  have hturn : Y.1.rot (c, k c + j) = (c, k c + (j + 1)) := Prod.ext rfl (add_assoc _ _ _)
  rw [hturn] at hd hover
  have hedge := Y.2.out_edge (c, k c + j)
  rw [hd, hout, hout] at hedge
  rw [hout] at hccw
  obtain ⟨hj, hloop⟩ : j = (bif ccw then 3 else 1) ∧
      Y.1.edge (c, k c + bif !ccw then 2 else 3) = (c, k c + bif ccw then 0 else 1) := by
    have hj : j = (bif ccw then 3 else 1) :=
      (by decide : ∀ (b : Bool) (i : ZMod 4), decide (i = 2 ∨ i = 3) = b →
        decide (i + 1 = 2 ∨ i + 1 = 3) = !decide (i = 2 ∨ i = 3) →
          i = (bif b then 3 else 1)) ccw j hccw hedge
    refine ⟨hj, ?_⟩
    subst hj
    cases ccw
    · exact (congrArg Y.1.edge hd).symm.trans (Y.1.edge_edge _)
    · exact hd.trans (Prod.ext rfl (congrArg (k c + ·) (by decide)))
  subst hj
  obtain ⟨m⟩ := h.exists_erasureMatch hin hpos harc hloops (cs := [c]) (List.nodup_singleton c)
    he
  rw [show {x | σ.symm x ∈ [c]} = ({σ c} : Set _) by ext x; simp [Equiv.symm_apply_eq]] at m
  refine ⟨⟨σ c, ccw, arcEnd_eq_of_edge harc hloop, m⟩, rfl, (hpos c).symm.trans ?_⟩
  rw [hout, apply_ite (Y.1.isOver ·), hflip, hflip] at hover
  exact (by decide : ∀ b f v : Bool, let i : ZMod 4 := bif b then 3 else 1
    (if decide (i = 2 ∨ i = 3) = true then decide (i = 0 ∨ i = 2) == v
      else decide (i + 1 = 0 ∨ i + 1 = 2) == v) = f → (v = true ↔ f ≠ b)) _ _ _ hover

end DrawnDiagram

end GlFoam
