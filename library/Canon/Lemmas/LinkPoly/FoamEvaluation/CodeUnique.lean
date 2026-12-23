/-
The code of a drawn diagram is unique up to relabelling.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeMatch

/-!
# The code of a drawn diagram

Two oriented codes that are read off one drawn diagram differ by a relabelling of the crossings and
a rotation of the darts at each of them, which keeps the arcs, the over strands and the directions;
and every code that differs so from a code of the diagram is one of its codes.

* `GlFoam.DrawnDiagram.IsCodedBy.isoCarrying`: two codes of one drawn diagram.
* `GlFoam.DrawnDiagram.IsCodedBy.of_isoCarrying`: relabelled codes.
-/

open Diagram Diagram.PD

namespace GlFoam

namespace DrawnDiagram

private theorem four (j : ZMod 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  revert j
  decide

/-- At a crossing at which two darts in a row come in, the next two go out. -/
theorem out_add {P : PD} (o : P.Orientation) {c : P.Crossing} {t : ZMod 4}
    (h : o.out (c, t) = false ∧ o.out (c, t + 1) = false) (j : ZMod 4) :
    o.out (c, t + j) = decide (j = 2 ∨ j = 3) := by
  have h2 := o.out_opp (c, t)
  have h3 := o.out_opp (c, t + 1)
  rw [h.1] at h2
  rw [h.2] at h3
  rcases four j with rfl | rfl | rfl | rfl
  · rw [add_zero]
    exact h.1
  · exact h.2
  · exact h2
  · rw [show t + 3 = t + 1 + 2 by ring]
    exact h3

/-- The over and the under strand alternate around a crossing. -/
theorem isOver_add (P : PD) (c : P.Crossing) (t j : ZMod 4) :
    P.isOver (c, t + j) = (P.isOver (c, t) != decide (j = 1 ∨ j = 3)) := by
  have h1 := P.isOver_rot c t
  have h2 := P.isOver_rot c (t + 1)
  have h3 := P.isOver_rot c (t + 1 + 1)
  rcases four j with rfl | rfl | rfl | rfl
  · rw [add_zero]
    exact (Bool.xor_false _).symm
  · rw [h1]
    exact (Bool.xor_true _).symm
  · rw [show t + 2 = t + 1 + 1 by ring, h2, h1, Bool.not_not]
    exact (Bool.xor_false _).symm
  · rw [show t + 3 = t + 1 + 1 + 1 by ring, h3, h2, h1, Bool.not_not]
    exact (Bool.xor_true _).symm

/-- **Two codes of one drawn diagram** differ by a relabelling. -/
theorem IsCodedBy.isoCarrying {D : DrawnDiagram} {P P' : PD} {o : P.Orientation}
    {o' : P'.Orientation} (h : D.IsCodedBy P o) (h' : D.IsCodedBy P' o') :
    IsoCarrying P P' o.out o'.out := by
  obtain ⟨σ, k, hin, hpos, harc, hloops⟩ := h
  obtain ⟨σ', k', hin', hpos', harc', hloops'⟩ := h'
  let e : P.Crossing ≃ P'.Crossing := σ.trans σ'.symm
  have hσ : ∀ c, σ' (e c) = σ c := fun c => σ'.apply_symm_apply _
  let f : P.Dart → P'.Dart := fun d => (e d.1, d.2 + (k' (e d.1) - k d.1))
  have hf : ∀ c j, f (c, k c + j) = (e c, k' (e c) + j) := fun c j =>
    Prod.ext rfl (by simp only [f]; ring)
  have hgo : ∀ d, o.out d = true → P'.edge (f d) = f (P.edge d) := by
    rintro ⟨c, i⟩ hd
    obtain ⟨j, rfl⟩ : ∃ j, i = k c + j := ⟨i - k c, by ring⟩
    rw [out_add o (hin c)] at hd
    obtain ⟨l, rfl⟩ : ∃ l : Bool, j = bif l then 2 else 3 := by
      rcases of_decide_eq_true hd with rfl | rfl
      exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
    rw [hf, edge_arcEnd harc' (e c) l, edge_arcEnd harc c l, hf, hσ]
    have he : e (σ.symm (D.arcEnd (σ c, l)).1) = σ'.symm (D.arcEnd (σ c, l)).1 :=
      congrArg σ'.symm (σ.apply_symm_apply _)
    rw [he]
  have hall : ∀ d, P'.edge (f d) = f (P.edge d) := fun d => by
    by_cases hd : o.out d = true
    · exact hgo d hd
    · have h1 := hgo (P.edge d) (by rw [o.out_edge]; simpa using hd)
      rw [P.edge_edge] at h1
      rw [← h1, P'.edge_edge]
  refine ⟨hloops.trans hloops'.symm, e, fun c => k' (e c) - k c, fun c i => hall (c, i), fun c i => ?_,
    fun c i => ?_⟩
  all_goals
    obtain ⟨j, rfl⟩ : ∃ j, i = k c + j := ⟨i - k c, by ring⟩
    rw [show k c + j + (k' (e c) - k c) = k' (e c) + j by ring]
  · have : P'.isOver (e c, k' (e c)) = P.isOver (c, k c) :=
      Bool.eq_iff_iff.2 ((hpos' _).trans (by rw [hσ, hpos]))
    rw [isOver_add, isOver_add, this]
  · rw [out_add o' (hin' _), out_add o (hin c)]

/-- **Relabelled codes.**  An oriented code that differs from a code of a drawn diagram by a
relabelling is a code of the diagram. -/
theorem IsCodedBy.of_isoCarrying {D : DrawnDiagram} {P P' : PD} {o : P.Orientation}
    {o' : P'.Orientation} (h : D.IsCodedBy P o) (hi : IsoCarrying P P' o.out o'.out) :
    D.IsCodedBy P' o' := by
  obtain ⟨σ, k, hin, hpos, harc, hloops⟩ := h
  obtain ⟨hl, e, r, hedge, hover, hout⟩ := hi
  refine ⟨e.symm.trans σ, fun c => k (e.symm c) + r (e.symm c), fun c => ?_, fun c => ?_,
    fun c c' l l' ha => ?_, hl ▸ hloops⟩
  · obtain ⟨c, rfl⟩ := e.surjective c
    simp only [e.symm_apply_apply]
    rw [add_right_comm, hout, hout]
    exact hin c
  · obtain ⟨c, rfl⟩ := e.surjective c
    simp only [Equiv.trans_apply, e.symm_apply_apply]
    rw [hover]
    exact hpos c
  · obtain ⟨c, rfl⟩ := e.surjective c
    obtain ⟨c', rfl⟩ := e.surjective c'
    simp only [Equiv.trans_apply, e.symm_apply_apply] at ha ⊢
    rw [add_right_comm, hedge, harc c c' l l' ha, add_right_comm]

end DrawnDiagram

end GlFoam
