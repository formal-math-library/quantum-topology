/-
The signed counts of crossings of a labelled state and the linking numbers of a diagram.
-/
import Canon.Bridge.Proofs.Diagram.CodeInvariants
import Canon.Lemmas.Diagram.PlanarCrossings
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FirstOrder.SublinkValue

/-!
# Signed counts of crossings and linking numbers

A state has two visits at every crossing, each with a label, and an upper one of the two.  The
proofs about alternating sums over sublinks count the crossings between two labels with their
signs, `Canon.SkeinState.pairWrithe`, and those between any two different labels,
`Canon.SkeinState.mixedWrithe`.  When the labels are the components of an oriented diagram and the
upper visits are the overcrossing strands, the first is twice the linking number of the two
components and the second is the sum of the linking numbers over the ordered pairs of different
components.

## Main results

* `Published3.Links.PairWrithe.pairWrithe_eq_two_mul_linking`,
  `Published3.Links.PairWrithe.pairWrithe_self_eq_linking`: the count between two labels.
* `Published3.Links.PairWrithe.mixedWrithe_eq_sum_linking`: the count between different labels.
* `Published3.Links.PairWrithe.pairWrithe_toLinkDiagram`,
  `Published3.Links.PairWrithe.mixedWrithe_toLinkDiagram`: both for the state that the proofs
  attach to a diagram.
-/

open Canon.SkeinState Diagram Diagram.PD Finset

namespace Published3.Links.PairWrithe

variable {D : PD} {o : D.Orientation} {cl : D.Crossing × Bool → D.Component}
  {u : D.Crossing → Bool}

/-- The linking number of two different components is half the sum of the signs of all the
crossings between them. -/
theorem two_mul_linking (D : PD) (o : D.Orientation) {a b : D.Component} (h : a ≠ b) :
    2 * D.linking o a b =
      ∑ c with (D.overComponent c = a ∧ D.underComponent c = b) ∨
        (D.overComponent c = b ∧ D.underComponent c = a), D.sign o c := by
  have hs : D.linking o a b = D.linking o b a :=
    D.isPlanar.sum_sign_comm o (fun d => D.componentOf d = a) (fun d => D.componentOf d = b)
      (fun d => by rw [D.componentOf_edge]) (fun d => by rw [D.componentOf_opp])
      (fun d => by rw [D.componentOf_edge]) (fun d => by rw [D.componentOf_opp])
  rw [Finset.filter_or, Finset.sum_union, two_mul]
  · exact congrArg _ hs
  · exact Finset.disjoint_filter.2 fun c _ h1 h2 => h (h1.1.symm.trans h2.1)

/-- The count between two different components is twice their linking number. -/
theorem pairWrithe_eq_two_mul_linking
    (hcl : ∀ c, s(cl (c, false), cl (c, true)) = s(D.overComponent c, D.underComponent c))
    (hu : ∀ c, crossingSign u c = D.sign o c) {a b : D.Component} (hab : a ≠ b) :
    pairWrithe cl univ u a b = 2 * D.linking o a b := by
  rw [two_mul_linking D o hab, Finset.sum_filter, pairWrithe]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hcl, hu]
  simp only [Sym2.eq_iff]

/-- The count between a component and itself is its writhe, which is its linking number with
itself. -/
theorem pairWrithe_self_eq_linking
    (hcl : ∀ c, s(cl (c, false), cl (c, true)) = s(D.overComponent c, D.underComponent c))
    (hu : ∀ c, crossingSign u c = D.sign o c) (a : D.Component) :
    pairWrithe cl univ u a a = D.linking o a a := by
  rw [linking, Finset.sum_filter, pairWrithe]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hcl, hu]
  simp only [Sym2.eq_iff, or_self]

/-- The count between different components is the sum of their linking numbers, every pair of
components being taken in both orders. -/
theorem mixedWrithe_eq_sum_linking
    (hcl : ∀ c, s(cl (c, false), cl (c, true)) = s(D.overComponent c, D.underComponent c))
    (hu : ∀ c, crossingSign u c = D.sign o c) :
    mixedWrithe cl univ u = ∑ p : D.Component × D.Component with p.1 ≠ p.2,
      D.linking o p.1 p.2 := by
  simp only [linking, Finset.sum_filter]
  rw [mixedWrithe]
  have h : ∀ c, cl (c, false) = cl (c, true) ↔ D.overComponent c = D.underComponent c := fun c => by
    have := hcl c
    rw [Sym2.eq_iff] at this
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact eq_comm
  simp only [h, hu]
  have : ∀ p : D.Component × D.Component, (if p.1 ≠ p.2 then
      ∑ c, if D.overComponent c = p.1 ∧ D.underComponent c = p.2 then D.sign o c else 0 else 0) =
      ∑ c, if (D.overComponent c, D.underComponent c) = p then
        (if D.overComponent c = D.underComponent c then 0 else D.sign o c) else 0 := fun p => by
    split_ifs with hp
    · refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : D.overComponent c = p.1 ∧ D.underComponent c = p.2
      · rw [if_pos hc, if_pos (Prod.ext hc.1 hc.2), if_neg fun e => hp (hc.1 ▸ hc.2 ▸ e)]
      · rw [if_neg hc, if_neg fun e => hc ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩]
    · refine (Finset.sum_eq_zero fun c _ => ?_).symm
      by_cases hc : (D.overComponent c, D.underComponent c) = p
      · rw [if_pos hc, if_pos (by rw [← hc] at hp; exact not_not.1 hp)]
      · rw [if_neg hc]
  rw [Finset.sum_congr rfl fun p _ => this p, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

/-- The two visits of the state of a diagram at a crossing lie on the components of the two
strands there. -/
theorem stateComponent_toLinkDiagram (D : PD) (o : D.Orientation) (c : D.Crossing) :
    s((D.componentEquiv o).symm ((D.toLinkDiagram o).stateComponent (c, false)),
        (D.componentEquiv o).symm ((D.toLinkDiagram o).stateComponent (c, true))) =
      s(D.overComponent c, D.underComponent c) := by
  rw [Canon.LinkDiagram.stateComponent_eq_componentAt,
    Canon.LinkDiagram.stateComponent_eq_componentAt]
  have h := D.componentAt_toLinkDiagram o c
  cases (D.toLinkDiagram o).isPositive c
  · rw [Bool.xor_false, Bool.xor_false, h.1, h.2, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      Sym2.eq_swap]
  · rw [Bool.xor_true, Bool.xor_true, Bool.not_false, Bool.not_true, h.1, h.2,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The signs of the state of a diagram are the local writhes. -/
theorem crossingSign_toLinkDiagram (D : PD) (o : D.Orientation) (c : D.Crossing) :
    crossingSign (D.toLinkDiagram o).upperVisit c = D.sign o c := by
  rw [D.sign_eq_ite_isPositiveAt]
  change (if (!D.isPositiveAt o c) = true then (-1 : ℤ) else 1) = _
  cases D.isPositiveAt o c <;> rfl

/-- In the state of a diagram the count between two components is twice their linking number. -/
theorem pairWrithe_toLinkDiagram (D : PD) (o : D.Orientation) {a b : D.Component} (hab : a ≠ b) :
    pairWrithe (D.toLinkDiagram o).stateComponent univ (D.toLinkDiagram o).upperVisit
        (D.componentEquiv o a) (D.componentEquiv o b) = 2 * D.linking o a b := by
  rw [← pairWrithe_eq_two_mul_linking
    (cl := fun v => (D.componentEquiv o).symm ((D.toLinkDiagram o).stateComponent v))
    (stateComponent_toLinkDiagram D o) (crossingSign_toLinkDiagram D o) hab]
  refine Finset.sum_congr rfl fun c _ => if_congr ?_ rfl rfl
  simp only [Sym2.eq_iff, Equiv.symm_apply_eq]
  exact Iff.rfl

/-- In the state of a diagram the count between different components is the sum of their linking
numbers, every pair of components being taken in both orders. -/
theorem mixedWrithe_toLinkDiagram (D : PD) (o : D.Orientation) :
    mixedWrithe (D.toLinkDiagram o).stateComponent univ (D.toLinkDiagram o).upperVisit =
      ∑ p : D.Component × D.Component with p.1 ≠ p.2, D.linking o p.1 p.2 := by
  rw [← mixedWrithe_eq_sum_linking
    (cl := fun v => (D.componentEquiv o).symm ((D.toLinkDiagram o).stateComponent v))
    (stateComponent_toLinkDiagram D o) (crossingSign_toLinkDiagram D o)]
  exact Finset.sum_congr rfl fun c _ =>
    if_congr (D.componentEquiv o).symm.injective.eq_iff.symm rfl rfl

end Published3.Links.PairWrithe
