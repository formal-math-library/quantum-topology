/-
Two drawn diagrams with one code.
-/
import Canon.Diagram.Reidemeister
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeArcs

/-!
# Drawn diagrams with one code

When codes of two drawn diagrams differ by a relabelling, the crossings of the two correspond
with their signs, the arcs between them lead from corresponding segments to corresponding
segments, and the components without crossings are as many.  The plain segments along an arc
need not be as many.

* `GlFoam.DrawnDiagram.CodeMatch`: such a correspondence.
* `GlFoam.DrawnDiagram.IsCodedBy.exists_codeMatch`: it exists for equal codes up to relabelling.
-/

namespace GlFoam

namespace DrawnDiagram

/-- A correspondence of the crossings, the arcs and the components without crossings of two drawn
diagrams. -/
structure CodeMatch (D D' : DrawnDiagram) where
  /-- The corresponding crossing. -/
  crossing : Fin D.numCrossings ≃ Fin D'.numCrossings
  /-- Corresponding crossings have the same sign. -/
  positive_iff : ∀ c, D'.IsPositive (crossing c) ↔ D.IsPositive c
  /-- Corresponding arcs arrive at corresponding segments. -/
  arcEnd_map : ∀ x : Fin D.numCrossings × Bool,
    D'.arcEnd (Prod.map crossing id x) = Prod.map crossing id (D.arcEnd x)
  /-- The corresponding component without crossings. -/
  loop : D.PlainLoop ≃ D'.PlainLoop

namespace CodeMatch

variable {D D' : DrawnDiagram}

end CodeMatch

/-- At a crossing of an oriented code two darts in a row come in at one place only. -/
theorem eq_of_out_false {P : Diagram.PD} (o : P.Orientation) (c : P.Crossing) {i j : ZMod 4}
    (hi : o.out (c, i) = false) (hi' : o.out (c, i + 1) = false) (hj : o.out (c, j) = false)
    (hj' : o.out (c, j + 1) = false) : i = j := by
  have h2 : o.out (c, i + 2) = true := by
    have := o.out_opp (c, i)
    simpa [Diagram.PD.opp, hi] using this
  have h3 : o.out (c, i + 3) = true := by
    have := o.out_opp (c, i + 1)
    rw [show (i + 3 : ZMod 4) = i + 1 + 2 by ring]
    simpa [Diagram.PD.opp, hi'] using this
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, (add_sub_cancel i j).symm⟩
  have key : ∀ d : ZMod 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
  rcases key d with rfl | rfl | rfl | rfl
  · simp
  · rw [add_assoc, show (1 + 1 : ZMod 4) = 2 by decide] at hj'
    rw [h2] at hj'
    exact absurd hj' (by simp)
  · rw [h2] at hj
    exact absurd hj (by simp)
  · rw [h3] at hj
    exact absurd hj (by simp)

/-- The arc after a segment of a crossing, in a code of the diagram. -/
theorem edge_arcEnd {D : DrawnDiagram} {P : Diagram.PD} {σ : P.Crossing ≃ Fin D.numCrossings}
    {k : P.Crossing → ZMod 4}
    (h : ∀ c c' (l l' : Bool),
      D.ArcTo (bif l then D.leftStrand (σ c) else D.rightStrand (σ c))
          (bif l' then D.leftStrand (σ c') else D.rightStrand (σ c')) →
        P.edge (c, k c + bif l then 2 else 3) = (c', k c' + bif l' then 0 else 1))
    (c : P.Crossing) (l : Bool) :
    P.edge (c, k c + bif l then 2 else 3) =
      (σ.symm (D.arcEnd (σ c, l)).1,
        k (σ.symm (D.arcEnd (σ c, l)).1) + bif (D.arcEnd (σ c, l)).2 then 0 else 1) :=
  h c _ l _ <| (D.arcTo_iff (σ c, l) _).2 <| by simp only [strand, Equiv.apply_symm_apply]

/-- An arc of a code of a diagram that joins an upper to a lower dart gives the end of the arc
of the diagram. -/
theorem arcEnd_eq_of_edge {D : DrawnDiagram} {P : Diagram.PD} {σ : P.Crossing ≃ Fin D.numCrossings}
    {k : P.Crossing → ZMod 4}
    (harc : ∀ c c' (l l' : Bool),
      D.ArcTo (bif l then D.leftStrand (σ c) else D.rightStrand (σ c))
          (bif l' then D.leftStrand (σ c') else D.rightStrand (σ c')) →
        P.edge (c, k c + bif l then 2 else 3) = (c', k c' + bif l' then 0 else 1))
    {c c' : P.Crossing} {l l' : Bool}
    (he : P.edge (c, k c + bif l then 2 else 3) = (c', k c' + bif l' then 0 else 1)) :
    D.arcEnd (σ c, l) = (σ c', l') := by
  rw [edge_arcEnd harc] at he
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 he
  simp only at h₁ h₂
  refine Prod.ext (σ.symm_apply_eq.1 h₁) ?_
  rw [h₁, add_right_inj] at h₂
  show (D.arcEnd (σ c, l)).2 = l'
  revert h₂
  generalize (D.arcEnd (σ c, l)).2 = a
  revert a
  cases l' <;> decide

/-- **One code.**  Diagrams with codes that differ by a relabelling correspond. -/
theorem IsCodedBy.exists_codeMatch {D D' : DrawnDiagram} {P P' : Diagram.PD} {o : P.Orientation}
    {o' : P'.Orientation} (h : D.IsCodedBy P o) (h' : D'.IsCodedBy P' o')
    (hi : Diagram.PD.IsoCarrying P P' o.out o'.out) : Nonempty (CodeMatch D D') := by
  obtain ⟨σ, k, hin, hpos, harc, hloops⟩ := h
  obtain ⟨σ', k', hin', hpos', harc', hloops'⟩ := h'
  obtain ⟨hl, e, r, hedge, hover, hout⟩ := hi
  have hk : ∀ c, k' (e c) = k c + r c := fun c => by
    refine eq_of_out_false o' (e c) (hin' _).1 (hin' _).2 ?_ ?_
    · rw [hout, (hin c).1]
    · rw [add_right_comm, hout, (hin c).2]
  have hcard : Nat.card D.PlainLoop = Nat.card D'.PlainLoop := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← hloops, ← hloops', hl]
  refine ⟨⟨(σ.symm.trans e).trans σ', fun c => ?_, fun x => ?_, (Finite.card_eq.1 hcard).some⟩⟩
  · obtain ⟨c, rfl⟩ := σ.surjective c
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [← hpos', ← hpos, hk, hover]
  · obtain ⟨c, l⟩ := x
    obtain ⟨c, rfl⟩ := σ.surjective c
    simp only [Prod.map_apply, Equiv.trans_apply, Equiv.symm_apply_apply, id]
    have h₁ := edge_arcEnd harc c l
    have h₂ := edge_arcEnd harc' (e c) l
    have h₃ := hedge c (k c + bif l then 2 else 3)
    rw [add_right_comm, ← hk, h₁, h₂, add_right_comm, ← hk] at h₃
    obtain ⟨hc, hd⟩ := Prod.ext_iff.1 h₃
    simp only at hc hd
    refine Prod.ext ?_ ?_
    · exact σ'.symm_apply_eq.1 hc
    · rw [hc, add_right_inj] at hd
      revert hd
      simp only [Prod.map_snd, id]
      generalize (D.arcEnd (σ c, l)).2 = a
      generalize (D'.arcEnd (σ' (e c), l)).2 = b
      revert a b
      decide

end DrawnDiagram

end GlFoam
