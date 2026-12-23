import Canon.Lemmas.Jacobi.SplitSumValues

/-!
# Sums over the splittings of a Jacobi diagram with a part left out

The split sum of a diagram runs over all the sets of connected components of the diagram. Two
shorter sums are compared with it here: the sum over the sets that are not empty, and the sum
over the sets that are neither empty nor the set of all components. They differ from the split
sum by the terms of the constant colourings, in which the whole diagram stands on one side. So
they take equal values on identified diagrams and respect the AS and IHX relations, as the split
sum does.

## Main definitions and results

* `Jacobi.TangleDiagram.leftSplitSum β D`: the sum over the sets of components that are not
  empty, and `Jacobi.TangleDiagram.leftSplitSum_eq`: it is the split sum without the term of
  the empty set.
* `Jacobi.TangleDiagram.properSplitSum β D`: the sum over the sets of components that are
  neither empty nor everything, and `Jacobi.TangleDiagram.properSplitSum_eq`,
  `Jacobi.TangleDiagram.properSplitSum_of_isEmpty`.
* `leftSplitSum_iso`, `leftSplitSum_swapSlots`, `leftSplitSum_ihx`, and the same for
  `properSplitSum`: the compatibility with the relations.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

variable {S : Type} {k : Type*} [CommRing k] {κ : S → SiteKind} {M : Type*} [AddCommGroup M]
  [Module k M] (β : TangleSpace k κ →ₗ[k] TangleSpace k κ →ₗ[k] M)

/-- The sum of the values of a bilinear map `β` on the classes of the two parts of a diagram
`D`, over the colourings with the colours `0` and `1`, constant along the edges, that take the
colour `0`: the sum over the sets of connected components of `D` that are not empty. -/
def leftSplitSum (D : TangleDiagram S) : M :=
  ∑ c : D.V ⊕ D.L → Fin 2, if h : D.IsNodeColoring c ∧ ∃ a, c a = 0 then
    β (TangleSpace.of k κ (D.part c h.1 0)) (TangleSpace.of k κ (D.part c h.1 1)) else 0

/-- The sum of the values of a bilinear map `β` on the classes of the two parts of a diagram
`D`, over the colourings with the colours `0` and `1`, constant along the edges, that take both
colours: the sum over the sets of connected components of `D` that are neither empty nor the
set of all components. -/
def properSplitSum (D : TangleDiagram S) : M :=
  ∑ c : D.V ⊕ D.L → Fin 2, if h : D.IsNodeColoring c ∧ (∃ a, c a = 0) ∧ ∃ a, c a = 1 then
    β (TangleSpace.of k κ (D.part c h.1 0)) (TangleSpace.of k κ (D.part c h.1 1)) else 0

/-- One of the two colours `0` and `1`, if it is not the first of two different ones, is the
second. -/
private theorem eq_of_ne_of_ne : ∀ i j x : Fin 2, i ≠ j → x ≠ i → x = j := by
  decide

/-- A colouring with the colours `0` and `1` that does not take the colour `i` is constant. -/
private theorem eq_const_of_forall_ne (D : TangleDiagram S) (c : D.V ⊕ D.L → Fin 2) (i j : Fin 2)
    (hij : i ≠ j) (h : ∀ a, c a ≠ i) : c = fun _ => j :=
  funext fun a => eq_of_ne_of_ne i j (c a) hij (h a)

/-- The sum over the sets of components that are not empty is the split sum without the term
of the empty set, in which the whole diagram stands on the right. -/
theorem leftSplitSum_eq (D : TangleDiagram S) :
    leftSplitSum β D =
      splitSum β D - β (TangleSpace.of k κ (empty S)) (TangleSpace.of k κ D) := by
  have hconst : D.IsNodeColoring (fun _ : D.V ⊕ D.L => (1 : Fin 2)) := fun x => rfl
  have key : ∀ c : D.V ⊕ D.L → Fin 2,
      (if h : D.IsNodeColoring c then
        β (TangleSpace.of k κ (D.part c h 0)) (TangleSpace.of k κ (D.part c h 1)) else 0) =
      (if h : D.IsNodeColoring c ∧ ∃ a, c a = 0 then
        β (TangleSpace.of k κ (D.part c h.1 0)) (TangleSpace.of k κ (D.part c h.1 1)) else 0) +
        if c = (fun _ => 1) then
          β (TangleSpace.of k κ (empty S)) (TangleSpace.of k κ D) else 0 := by
    intro c
    by_cases h0 : ∃ a, c a = 0
    · have hc : c ≠ fun _ => 1 := by
        rintro rfl
        obtain ⟨a, ha⟩ := h0
        exact absurd ha (show (1 : Fin 2) ≠ 0 by decide)
      rw [if_neg hc, add_zero]
      by_cases h : D.IsNodeColoring c
      · rw [dif_pos h, dif_pos ⟨h, h0⟩]
      · rw [dif_neg h, dif_neg fun h' => h h'.1]
    · have hc : c = fun _ => 1 :=
        eq_const_of_forall_ne D c 0 1 (by decide) fun a ha => h0 ⟨a, ha⟩
      subst hc
      rw [dif_pos hconst, dif_neg fun h' => h0 h'.2, if_pos rfl, zero_add,
        of_part_of_forall_ne D _ hconst 0 (fun _ => by decide),
        of_part_of_forall_eq D _ hconst 1 (fun _ => rfl)]
  unfold leftSplitSum splitSum
  rw [Finset.sum_congr rfl fun c _ => key c, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ (fun _ : D.V ⊕ D.L => (1 : Fin 2)), if_pos (Finset.mem_univ _),
    add_sub_cancel_right]

/-- The sum over the sets of components that are neither empty nor everything is the sum over
the sets that are not empty without the term of the constant colouring `0`, if this colouring
takes the colour `0`, that is, if the diagram is not empty. -/
private theorem properSplitSum_eq_aux (D : TangleDiagram S) (x : M)
    (hx : ∀ h : D.IsNodeColoring (fun _ : D.V ⊕ D.L => (0 : Fin 2)) ∧
        ∃ a : D.V ⊕ D.L, (fun _ : D.V ⊕ D.L => (0 : Fin 2)) a = 0,
      β (TangleSpace.of k κ (D.part _ h.1 0)) (TangleSpace.of k κ (D.part _ h.1 1)) = x)
    (hx' : IsEmpty (D.V ⊕ D.L) → x = 0) :
    properSplitSum β D = leftSplitSum β D - x := by
  have hconst : D.IsNodeColoring (fun _ : D.V ⊕ D.L => (0 : Fin 2)) := fun x => rfl
  have key : ∀ c : D.V ⊕ D.L → Fin 2,
      (if h : D.IsNodeColoring c ∧ ∃ a, c a = 0 then
        β (TangleSpace.of k κ (D.part c h.1 0)) (TangleSpace.of k κ (D.part c h.1 1)) else 0) =
      (if h : D.IsNodeColoring c ∧ (∃ a, c a = 0) ∧ ∃ a, c a = 1 then
        β (TangleSpace.of k κ (D.part c h.1 0)) (TangleSpace.of k κ (D.part c h.1 1)) else 0) +
        if c = (fun _ => 0) then x else 0 := by
    intro c
    by_cases h1 : ∃ a, c a = 1
    · have hc : c ≠ fun _ => 0 := by
        rintro rfl
        obtain ⟨a, ha⟩ := h1
        exact absurd ha (show (0 : Fin 2) ≠ 1 by decide)
      rw [if_neg hc, add_zero]
      by_cases h : D.IsNodeColoring c ∧ ∃ a, c a = 0
      · rw [dif_pos h, dif_pos ⟨h.1, h.2, h1⟩]
      · rw [dif_neg h, dif_neg fun h' => h ⟨h'.1, h'.2.1⟩]
    · have hc : c = fun _ => 0 :=
        eq_const_of_forall_ne D c 1 0 (by decide) fun a ha => h1 ⟨a, ha⟩
      subst hc
      have hp : ¬ (D.IsNodeColoring (fun _ : D.V ⊕ D.L => (0 : Fin 2)) ∧
          (∃ a : D.V ⊕ D.L, (fun _ : D.V ⊕ D.L => (0 : Fin 2)) a = 0) ∧
            ∃ a : D.V ⊕ D.L, (fun _ : D.V ⊕ D.L => (0 : Fin 2)) a = 1) := fun h' => h1 h'.2.2
      rw [dif_neg hp, if_pos rfl, zero_add]
      by_cases hne : ∃ a : D.V ⊕ D.L, (fun _ : D.V ⊕ D.L => (0 : Fin 2)) a = 0
      · rw [dif_pos ⟨hconst, hne⟩, hx ⟨hconst, hne⟩]
      · rw [dif_neg fun h' => hne h'.2, hx' ⟨fun a => hne ⟨a, rfl⟩⟩]
  unfold properSplitSum leftSplitSum
  rw [Finset.sum_congr rfl fun c _ => key c, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ (fun _ : D.V ⊕ D.L => (0 : Fin 2)), if_pos (Finset.mem_univ _),
    add_sub_cancel_right]

/-- For a diagram that is not empty, the sum over the sets of components that are neither empty
nor everything is the sum over the sets that are not empty without the term of the set of all
components, in which the whole diagram stands on the left. -/
theorem properSplitSum_eq (D : TangleDiagram S) (a : D.V ⊕ D.L) :
    properSplitSum β D =
      leftSplitSum β D - β (TangleSpace.of k κ D) (TangleSpace.of k κ (empty S)) :=
  properSplitSum_eq_aux β D _
    (fun h => by
      rw [of_part_of_forall_eq D _ h.1 0 (fun _ => rfl),
        of_part_of_forall_ne D _ h.1 1 (fun _ => by decide)])
    (fun h => (h.false a).elim)

/-- For the empty diagram, the sum over the sets of components that are neither empty nor
everything is the sum over the sets that are not empty: both have no term. -/
theorem properSplitSum_of_isEmpty (D : TangleDiagram S) [IsEmpty (D.V ⊕ D.L)] :
    properSplitSum β D = leftSplitSum β D :=
  (properSplitSum_eq_aux β D 0 (fun h => (h.2.elim fun a _ => isEmptyElim a)) fun _ => rfl).trans
    (sub_zero _)

/-- The sum over the sets of components that are not empty takes equal values on identified
diagrams. -/
theorem leftSplitSum_iso {D E : TangleDiagram S} (h : Iso κ D E) :
    leftSplitSum β E = leftSplitSum β D := by
  rw [leftSplitSum_eq, leftSplitSum_eq, splitSum_iso β h, TangleSpace.of_iso h]

/-- The sum over the sets of components that are not empty respects the AS relation. -/
theorem leftSplitSum_swapSlots (D : TangleDiagram S) (v : D.V) (i j : Fin 3) (hij : i ≠ j) :
    leftSplitSum β (D.swapSlots v i j) = - leftSplitSum β D := by
  rw [leftSplitSum_eq, leftSplitSum_eq, splitSum_swapSlots β D v i j hij,
    TangleSpace.of_swapSlots D v hij, map_neg, neg_sub, sub_neg_eq_add, neg_add_eq_sub]

/-- The sum over the sets of components that are not empty respects the IHX relation. -/
theorem leftSplitSum_ihx (D : TangleDiagram S) (v w : D.V)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    leftSplitSum β D =
      leftSplitSum β (D.ihxSwap v w 1 hD (by decide)) +
        leftSplitSum β (D.ihxSwap v w 2 hD (by decide)) := by
  rw [leftSplitSum_eq, leftSplitSum_eq, leftSplitSum_eq, splitSum_ihx β D v w hD hvw,
    TangleSpace.of_ihx D hD hvw, map_add, add_sub_add_comm]

/-- The sum over the sets of components that are neither empty nor everything takes equal
values on identified diagrams. -/
theorem properSplitSum_iso {D E : TangleDiagram S} (h : Iso κ D E) :
    properSplitSum β E = properSplitSum β D := by
  have hiso := h
  obtain ⟨f, e, -, -⟩ := h
  rcases isEmpty_or_nonempty (D.V ⊕ D.L) with hD | ⟨⟨a⟩⟩
  · have : IsEmpty (E.V ⊕ E.L) := (Equiv.sumCongr f e).symm.isEmpty
    rw [properSplitSum_of_isEmpty, properSplitSum_of_isEmpty, leftSplitSum_iso β hiso]
  · rw [properSplitSum_eq β E (Equiv.sumCongr f e a), properSplitSum_eq β D a,
      leftSplitSum_iso β hiso, TangleSpace.of_iso hiso]

/-- The sum over the sets of components that are neither empty nor everything respects the AS
relation. -/
theorem properSplitSum_swapSlots (D : TangleDiagram S) (v : D.V) (i j : Fin 3) (hij : i ≠ j) :
    properSplitSum β (D.swapSlots v i j) = - properSplitSum β D := by
  rw [properSplitSum_eq β (D.swapSlots v i j) (Sum.inl v), properSplitSum_eq β D (Sum.inl v),
    leftSplitSum_swapSlots β D v i j hij, TangleSpace.of_swapSlots D v hij, map_neg,
    LinearMap.neg_apply, neg_sub, sub_neg_eq_add, neg_add_eq_sub]

/-- The sum over the sets of components that are neither empty nor everything respects the IHX
relation. -/
theorem properSplitSum_ihx (D : TangleDiagram S) (v w : D.V)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    properSplitSum β D =
      properSplitSum β (D.ihxSwap v w 1 hD (by decide)) +
        properSplitSum β (D.ihxSwap v w 2 hD (by decide)) := by
  rw [properSplitSum_eq β D (Sum.inl v),
    properSplitSum_eq β (D.ihxSwap v w 1 hD (by decide)) (Sum.inl v),
    properSplitSum_eq β (D.ihxSwap v w 2 hD (by decide)) (Sum.inl v),
    leftSplitSum_ihx β D v w hD hvw, TangleSpace.of_ihx D hD hvw, map_add, LinearMap.add_apply,
    add_sub_add_comm]

end TangleDiagram

end Jacobi

end
