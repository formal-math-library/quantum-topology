/-
Evenly linked codes are the codes of proper link diagrams.
-/
import Canon.Lemmas.Links3.Proofs.Diagram.DoubledLinkingMatrix
import Canon.Other.Proofs.Lemmas.KnotPolynomial.JonesAtI.Flip
import Canon.Published3.Diagram.ProperLink

/-!
# Evenly linked codes and proper links

For a code the components to be turned round are given by a marking of the slots.  In the code of an
oriented diagram the markings correspond to the sets of components, and the signs of the crossings
between two different marks have twice the linking number `Published3.sublinkLinking` as their sum.
All these sums are divisible by four exactly if the diagram is proper.  By
`Published3.Links.toLinkDiagram_ofUnoriented` every planar code is the code of an oriented diagram.

## Main results

* `Published3.Links.EvenlyLinked.flipSum_toLinkDiagram`, `isFlip_iff`: the sums and the markings.
* `Published3.Links.EvenlyLinked.isEvenlyLinked_toLinkDiagram`: evenly linked codes.
-/

namespace Published3.Links.EvenlyLinked

open Diagram Diagram.PD Finset

variable (P : PD) (o : P.Orientation)

/-- The markings of the code of an oriented diagram that are constant on components are those by
sets of components. -/
theorem isFlip_iff (f : Fin P.numCrossings × Fin 4 → Bool) :
    (P.toLinkDiagram o).IsFlip f ↔
      ∃ S : Finset P.Component, f = fun x => decide (P.componentOf (P.slotDart o x) ∈ S) := by
  classical
  constructor
  · intro hf
    refine ⟨univ.filter fun a => ∃ x, P.componentOf (P.slotDart o x) = a ∧ f x = true,
      funext fun x => ?_⟩
    rw [Bool.eq_iff_iff, decide_eq_true_iff, mem_filter_univ]
    refine ⟨fun h => ⟨x, rfl, h⟩, ?_⟩
    rintro ⟨y, hy, h⟩
    exact (hf.eq_of_rel ((P.toLinkDiagram o).componentOf_eq_iff.1
      ((P.componentOf_slotDart_eq_iff o y x).1 hy))).symm.trans h
  · rintro ⟨S, rfl⟩
    have key : ∀ {x y}, P.componentOf x = P.componentOf y →
        decide (P.componentOf x ∈ S) = decide (P.componentOf y ∈ S) := fun h => by rw [h]
    exact ⟨fun x => key ((congrArg _ (P.slotDart_opposite o x)).trans (P.componentOf_opp _)),
      fun x => key ((congrArg _ (P.slotDart_toLinkDiagram_edge o x)).trans
        (P.componentOf_edge _))⟩

/-- The first two slots at a crossing belong to the lower and to the upper strand. -/
theorem componentOf_slotDart (c : P.Crossing) :
    P.componentOf (P.slotDart o (c, 0)) = P.underComponent c ∧
      P.componentOf (P.slotDart o (c, 1)) = P.overComponent c := by
  constructor
  · refine P.componentOf_eq_of_isOver_eq c ((isOver_slotDart P o (c, 0)).trans ?_)
    rw [P.isOver_eq]
    cases P.oddOver c <;> rfl
  · refine P.componentOf_eq_of_isOver_eq c ((isOver_slotDart P o (c, 1)).trans ?_)
    rw [P.isOver_eq]
    cases P.oddOver c <;> rfl

/-- The linking number of two parts of a link is the sum of the linking numbers of components. -/
theorem sublinkLinking_eq (S : Finset P.Component) :
    sublinkLinking P o S = ∑ a ∈ S, ∑ b ∈ Sᶜ, P.linking o a b := by
  simp only [linking, sum_filter]
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm, sublinkLinking, sum_filter]
  refine sum_congr rfl fun c _ => ?_
  by_cases h : P.overComponent c ∈ S <;> by_cases h' : P.underComponent c ∈ S <;>
    simp [ite_and, h, h']

/-- **The sums agree.**  For the marking by a set of components, the sum of the signs of the
crossings with two different marks is twice the linking number of the sublink with the rest. -/
theorem flipSum_toLinkDiagram (S : Finset P.Component) :
    (P.toLinkDiagram o).flipSum (fun x => decide (P.componentOf (P.slotDart o x) ∈ S)) =
      2 * sublinkLinking P o S := by
  have h : sublinkLinking P o S = sublinkLinking P o Sᶜ := by
    rw [sublinkLinking_eq, sublinkLinking_eq, compl_compl, sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ =>
      DoubledLinkingMatrix.linking_comm P o a b
  rw [two_mul]
  nth_rw 2 [h]
  simp only [sublinkLinking, sum_filter, ← sum_add_distrib, mem_compl]
  refine sum_congr rfl fun (c : P.Crossing) _ => ?_
  have key : ∀ p q : Prop, ∀ [Decidable p] [Decidable q] (n : ℤ),
      (if decide p = decide q then 0 else n) =
        (if q ∧ ¬p then n else 0) + if ¬q ∧ ¬¬p then n else 0 := by
    intro p q _ _ n
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  rw [← (componentOf_slotDart P o c).1, ← (componentOf_slotDart P o c).2]
  exact key _ _ _

/-- One more component in a set of components. -/
theorem sublinkLinking_insert {a : P.Component} {S : Finset P.Component} (ha : a ∉ S) :
    sublinkLinking P o (insert a S) + 2 * ∑ b ∈ S, P.linking o a b =
      sublinkLinking P o S + ∑ b with b ≠ a, P.linking o a b := by
  have h : Sᶜ = insert a (insert a S)ᶜ := by
    ext b
    by_cases hb : b = a <;> simp [hb, ha]
  have h' : univ.filter (· ≠ a) = S ∪ (insert a S)ᶜ := by
    ext b
    by_cases hb : b = a <;> simp [hb, ha, em]
  have h1 : a ∉ (insert a S)ᶜ := by simp
  rw [sublinkLinking_eq, sublinkLinking_eq, sum_insert ha, h, h', sum_union]
  · simp only [sum_insert h1, sum_add_distrib, DoubledLinkingMatrix.linking_comm P o _ a]
    ring
  · exact disjoint_left.2 fun b hb => by simp [hb]

/-- **Evenly linked codes are those of proper diagrams.** -/
theorem isEvenlyLinked_toLinkDiagram :
    (P.toLinkDiagram o).IsEvenlyLinked ↔ IsProperLink P o := by
  have h : (P.toLinkDiagram o).IsEvenlyLinked ↔ ∀ S, 4 ∣ 2 * sublinkLinking P o S :=
    ⟨fun h S => flipSum_toLinkDiagram P o S ▸ h _ ((isFlip_iff P o _).2 ⟨S, rfl⟩),
      fun h f hf => by
        obtain ⟨S, rfl⟩ := (isFlip_iff P o f).1 hf
        exact (flipSum_toLinkDiagram P o S).symm ▸ h S⟩
  have h0 : sublinkLinking P o ∅ = 0 := by simp [sublinkLinking]
  rw [h]
  refine ⟨fun h a => ?_, fun h S => ?_⟩
  · have h1 := sublinkLinking_insert P o (notMem_empty a)
    have h2 := h (insert a ∅)
    rw [h0, sum_empty] at h1
    rw [even_iff_two_dvd]
    omega
  · induction S using Finset.induction_on with
    | empty => simp [h0]
    | insert a S ha ih =>
      have h1 := sublinkLinking_insert P o ha
      have h2 := (even_iff_two_dvd.1 (h a))
      omega

end Published3.Links.EvenlyLinked
