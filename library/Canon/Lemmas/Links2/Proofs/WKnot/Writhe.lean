import Canon.GaussDiagram.Basic
import Canon.Lemmas.Links2.Proofs.WKnot.Alexander

/-!
# The self-linking number of a long diagram is the writhe of its closure

Joining the two ends of the line turns a Gauss diagram on a line into a Gauss diagram on one
circle, with the same arrows and signs. The self-linking number of the proofs is the official
writhe of this closure.

## Main definitions and results

* `Published2.Links.WKnot.closeLine`: the Gauss diagram on a circle of a Gauss diagram on a line.
* `Published2.Links.WKnot.writhe_closeLine`: its writhe is the self-linking number.
-/

noncomputable section

namespace Published2.Links.WKnot

open List
open Canon.FiniteType.WKnot (GaussDiagram ArrowEnd EndPoint)

variable (D : GaussDiagram)

/-- An end point of a diagram as an end of an arrow of its closure. -/
def closedEnd (e : {e // e ∈ D.ends}) : Fin D.arrows.card × Bool :=
  (D.arrows.equivFin ⟨e.1.1, fst_mem_arrows e.2⟩, decide (e.1.2 = .head))

theorem closedEnd_injective : Function.Injective (closedEnd D) := by
  rintro ⟨⟨a, x⟩, ha⟩ ⟨⟨b, y⟩, hb⟩ h
  obtain rfl : a = b := congrArg Subtype.val (D.arrows.equivFin.injective (congrArg Prod.fst h))
  have h₂ : decide (x = .head) = decide (y = .head) := congrArg Prod.snd h
  cases x <;> cases y <;> simp_all

theorem closedEnd_surjective (p : Fin D.arrows.card × Bool) : ∃ e, closedEnd D e = p := by
  obtain ⟨a, b⟩ := p
  obtain ⟨⟨a, ha⟩, rfl⟩ := D.arrows.equivFin.surjective a
  have ht := Canon.FiniteType.WKnot.mem_tails.1 (mem_arrows.1 ha)
  cases b
  · exact ⟨⟨(a, .tail), ht⟩, by simp [closedEnd]⟩
  · exact ⟨⟨(a, .head), (D.isArrowWord.tail_mem_iff a).1 ht⟩, by simp [closedEnd]⟩

/-- The Gauss diagram on one circle that joining the two ends of the line gives. -/
def closeLine : GaussDiagramB 1 where
  arrows := D.arrows.card
  circle _ := (D.ends.attach.map (closedEnd D) : Cycle _)
  nodup _ := Cycle.nodup_coe_iff.2 ((nodup_attach.2 D.isArrowWord.nodup).map (closedEnd_injective D))
  mem_iff p := ⟨0, fun j => by
    obtain ⟨e, rfl⟩ := closedEnd_surjective D p
    simp [Subsingleton.elim j 0, Cycle.mem_coe_iff]⟩
  sign a := D.sign (D.arrows.equivFin.symm a)

/-- **The self-linking number of a long diagram is the writhe of its closure.** -/
theorem writhe_closeLine : (closeLine D).writhe = D.selfLinking := by
  rw [GaussDiagram.selfLinking, ← Finset.sum_coe_sort]
  exact Equiv.sum_comp D.arrows.equivFin.symm fun a : D.arrows => ((D.sign a : ℤˣ) : ℤ)

end Published2.Links.WKnot
