import Canon.Lemmas.Jacobi.SplitSumSTU
import Canon.Lemmas.Jacobi.SplitSumValues
import Canon.Lemmas.Jacobi.DegreeOnePart
import Canon.Lemmas.Jacobi.ProductLaws
import Canon.Lemmas.Jacobi.Wheeling.SiteRestrict
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Splitting a diagram on two copies of a skeleton

A diagram on the disjoint union of two copies of a set of sites whose graph does not join a leg
on the first copy to a leg on the second copy is the disjoint union of a diagram on the first
copy and a diagram on the second copy. For a bilinear map `β` on the space of diagrams on the
sites, the split sum of a diagram `D` on the two copies for the bilinear map
`(a, b) ↦ β (π₁ a) (π₂ b)`, where `π₁` and `π₂` are the projections onto the diagrams that lie
on the first and on the second copy, has one summand only that is not zero: the value of `β` on
the part of `D` that is not joined to the second copy and the part joined to the second copy.
This value is zero when the graph of `D` joins the two copies.

## Main definitions

* `Jacobi.TangleDiagram.copyColoring`: the colouring with the colour `1` on the part of the
  diagram joined to the second copy and `0` on the rest.
* `Jacobi.TangleSpace.firstCopy`, `Jacobi.TangleSpace.secondCopy`: the projections `π₁`, `π₂`.

## Main statements

* `Jacobi.TangleDiagram.splitSum_copies`: the split sum for the two projections.
* `Jacobi.TangleDiagram.degree_part_add`: the degrees of the two parts of a diagram add up to
  its degree.
-/

noncomputable section

namespace Jacobi

open TensorProduct

namespace TangleDiagram

variable {S : Type}

/-- The legs of a diagram restricted to a part, at a site: the legs of the diagram at that site
that lie in the part. -/
theorem mem_legs_restrict (D : TangleDiagram S) (P : D.V ⊕ D.L → Prop) [DecidablePred P]
    (hP : D.IsPart P) (s : S) (l : {l : D.L // P (Sum.inr l)}) :
    l ∈ (D.restrict P hP).legs s ↔ l.1 ∈ D.legs s := by
  change l ∈ (D.legs s).filterMap
    (fun l => if h : P (Sum.inr l) then some (⟨l, h⟩ : {l : D.L // P (Sum.inr l)}) else none) ↔ _
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, hal⟩
    by_cases h : P (Sum.inr a)
    · rw [dif_pos h] at hal
      rw [← Option.some.inj hal]
      exact ha
    · rw [dif_neg h] at hal
      exact absurd hal (by simp)
  · intro h
    exact ⟨l.1, h, dif_pos l.2⟩

/-- The elements with the value `0` and those with the value `1` of a function with two values
are all the elements. -/
private theorem card_subtype_fin_two {α : Type*} [Fintype α] (f : α → Fin 2)
    [Fintype {a // f a = 0}] [Fintype {a // f a = 1}] :
    Fintype.card {a // f a = 0} + Fintype.card {a // f a = 1} = Fintype.card α := by
  classical
  have h : Fintype.card {a // f a = 1} = Fintype.card {a // ¬ f a = 0} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun a => by
      generalize f a = i
      fin_cases i <;> simp)
  have h0 : Fintype.card {a // f a = 0} = Fintype.card {a // f a = 0} :=
    Fintype.card_congr (Equiv.refl _)
  rw [h, Fintype.card_subtype_compl, h0]
  have h1 := Fintype.card_subtype_le (fun a => f a = 0)
  omega

/-- The degrees of the two parts of a diagram for a colouring with two colours add up to the
degree of the diagram. -/
theorem degree_part_add (D : TangleDiagram S) (c : D.V ⊕ D.L → Fin 2) (hc : D.IsNodeColoring c) :
    (D.part c hc 0).degree + (D.part c hc 1).degree = D.degree := by
  obtain ⟨r0, hr0⟩ := (D.part c hc 0).even_card_halfEdge
  obtain ⟨r1, hr1⟩ := (D.part c hc 1).even_card_halfEdge
  have hV : Fintype.card (D.part c hc 0).V + Fintype.card (D.part c hc 1).V =
      Fintype.card D.V := card_subtype_fin_two fun v => c (Sum.inl v)
  have hL : Fintype.card (D.part c hc 0).L + Fintype.card (D.part c hc 1).L =
      Fintype.card D.L := card_subtype_fin_two fun l => c (Sum.inr l)
  unfold degree
  omega

open Classical in
/-- The colouring of the vertices and legs of a diagram on two copies of a set of sites with the
colour `1` on those joined by a chain of edges to a leg on the second copy, and the colour `0`
on the others. -/
def copyColoring (D : TangleDiagram (S ⊕ S)) : D.V ⊕ D.L → Fin 2 := fun a =>
  if ∃ (l : D.L) (s : S), l ∈ D.legs (Sum.inr s) ∧ D.graph.Linked a (Sum.inr l) then 1 else 0

/-- The colouring by the copies is constant along the edges. -/
theorem isNodeColoring_copyColoring (D : TangleDiagram (S ⊕ S)) :
    D.IsNodeColoring D.copyColoring := by
  classical
  intro x
  have h : (∃ (l : D.L) (s : S), l ∈ D.legs (Sum.inr s) ∧
      D.graph.Linked (Diagram.vertexOf (D.graph.pair x)) (Sum.inr l)) ↔
      ∃ (l : D.L) (s : S), l ∈ D.legs (Sum.inr s) ∧
        D.graph.Linked (Diagram.vertexOf x) (Sum.inr l) :=
    ⟨fun ⟨l, s, hl, hx⟩ => ⟨l, s, hl, (Diagram.linked_pair D.graph x).trans hx⟩,
      fun ⟨l, s, hl, hx⟩ => ⟨l, s, hl, (Diagram.linked_pair D.graph x).symm.trans hx⟩⟩
  exact if_congr h rfl rfl

end TangleDiagram

namespace TangleSpace

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)

/-- The projection of the space of diagrams on two copies of a set of sites onto the diagrams
that lie on the first copy: the class of a diagram all of whose legs are on the first copy goes
to its class as a diagram on the sites, and the class of a diagram with a leg on the second copy
goes to zero. -/
def firstCopy : TangleSpace k (Sum.elim κ κ) →ₗ[k] TangleSpace k κ :=
  restrictSites k κ (Sum.elim κ κ) Sum.inl_injective fun t => Sum.elim_inl κ κ t

/-- The projection of the space of diagrams on two copies of a set of sites onto the diagrams
that lie on the second copy: the class of a diagram all of whose legs are on the second copy
goes to its class as a diagram on the sites, and the class of a diagram with a leg on the first
copy goes to zero. -/
def secondCopy : TangleSpace k (Sum.elim κ κ) →ₗ[k] TangleSpace k κ :=
  restrictSites k κ (Sum.elim κ κ) Sum.inr_injective fun t => Sum.elim_inr κ κ t

variable {k κ}

/-- The projection onto the first copy kills the class of a diagram with a leg on the second
copy. -/
theorem firstCopy_of_eq_zero (D : TangleDiagram (S ⊕ S)) {l : D.L} {s : S}
    (hl : l ∈ D.legs (Sum.inr s)) : firstCopy k κ (of k _ D) = 0 := by
  classical
  unfold firstCopy
  rw [restrictSites_of, dif_neg]
  exact TangleDiagram.not_forall_exists_mem_legs_of_mem D (fun t => Sum.inl_ne_inr) hl

/-- The projection onto the second copy kills the class of a diagram with a leg on the first
copy. -/
theorem secondCopy_of_eq_zero (D : TangleDiagram (S ⊕ S)) {l : D.L} {s : S}
    (hl : l ∈ D.legs (Sum.inl s)) : secondCopy k κ (of k _ D) = 0 := by
  classical
  unfold secondCopy
  rw [restrictSites_of, dif_neg]
  exact TangleDiagram.not_forall_exists_mem_legs_of_mem D (fun t => Sum.inr_ne_inl) hl

end TangleSpace

namespace TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} {κ : S → SiteKind} {M : Type*} [AddCommGroup M]
  [Module k M] (β : TangleSpace k κ →ₗ[k] TangleSpace k κ →ₗ[k] M)

/-- In the split sum for the two projections, the summand of a colouring other than the
colouring by the copies is zero: one of its parts has a leg on the wrong copy. -/
theorem splitTerm_copies_eq_zero (D : TangleDiagram (S ⊕ S)) (c : D.V ⊕ D.L → Fin 2)
    (hc : c ≠ D.copyColoring) :
    splitTerm (β.compl₁₂ (TangleSpace.firstCopy k κ) (TangleSpace.secondCopy k κ)) D c = 0 := by
  classical
  by_cases h : D.IsNodeColoring c
  · rw [splitTerm_of _ h, LinearMap.compl₁₂_apply]
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hc
    by_cases ha1 : ∃ (l : D.L) (s : S), l ∈ D.legs (Sum.inr s) ∧ D.graph.Linked a (Sum.inr l)
    · -- `a` is joined to a leg on the second copy, and has the colour `0`
      obtain ⟨l, s, hl, hal⟩ := ha1
      have hca : c a = 0 := by
        have h1 : D.copyColoring a = 1 := if_pos ⟨l, s, hl, hal⟩
        rw [h1] at ha
        revert ha
        generalize c a = i
        fin_cases i <;> simp
      have hcl : c (Sum.inr l) = 0 := (h.eq_of_linked hal).symm.trans hca
      rw [TangleSpace.firstCopy_of_eq_zero (D.part c h 0) (l := ⟨l, hcl⟩) (s := s)
        ((D.mem_legs_restrict _ _ _ _).mpr hl), map_zero, LinearMap.zero_apply]
    · -- `a` is joined to a leg, on the first copy, and has the colour `1`
      have hca : c a = 1 := by
        have h1 : D.copyColoring a = 0 := if_neg ha1
        rw [h1] at ha
        revert ha
        generalize c a = i
        fin_cases i <;> simp
      obtain ⟨l, hal⟩ : ∃ l : D.L, D.graph.Linked a (Sum.inr l) := by
        rcases a with v | l
        · exact D.linked_leg v
        · exact ⟨l, Diagram.Linked.refl _ _⟩
      obtain ⟨t, ht⟩ := D.legs_cover l
      rcases t with s | s
      · have hcl : c (Sum.inr l) = 1 := (h.eq_of_linked hal).symm.trans hca
        rw [TangleSpace.secondCopy_of_eq_zero (D.part c h 1) (l := ⟨l, hcl⟩) (s := s)
          ((D.mem_legs_restrict _ _ _ _).mpr ht), map_zero]
      · exact absurd ⟨l, s, ht, hal⟩ ha1
  · exact splitTerm_of_not _ h

/-- The split sum of a diagram on two copies of a set of sites for the two projections: only the
colouring by the copies contributes, so it is the value of the bilinear map on the part that is
not joined to the second copy, projected to the first copy, and the part joined to the second
copy, projected to the second copy. -/
theorem splitSum_copies (D : TangleDiagram (S ⊕ S)) :
    splitSum (β.compl₁₂ (TangleSpace.firstCopy k κ) (TangleSpace.secondCopy k κ)) D =
      β (TangleSpace.firstCopy k κ
          (TangleSpace.of k _ (D.part D.copyColoring D.isNodeColoring_copyColoring 0)))
        (TangleSpace.secondCopy k κ
          (TangleSpace.of k _ (D.part D.copyColoring D.isNodeColoring_copyColoring 1))) := by
  classical
  rw [splitSum_eq_sum_splitTerm,
    Finset.sum_eq_single D.copyColoring (fun c _ hc => splitTerm_copies_eq_zero β D c hc)
      (fun h => absurd (Finset.mem_univ _) h),
    splitTerm_of _ D.isNodeColoring_copyColoring, LinearMap.compl₁₂_apply]

/-- When the graph of a diagram joins a leg on the first copy to a leg on the second copy, the
projection to the second copy kills the part of the diagram that is joined to the second copy:
this part has a leg on the first copy. -/
theorem secondCopy_part_copyColoring_eq_zero (D : TangleDiagram (S ⊕ S)) {l l' : D.L} {s s' : S}
    (hl : l ∈ D.legs (Sum.inl s)) (hl' : l' ∈ D.legs (Sum.inr s'))
    (h : D.graph.Linked (Sum.inr l) (Sum.inr l')) :
    TangleSpace.secondCopy k κ
      (TangleSpace.of k _ (D.part D.copyColoring D.isNodeColoring_copyColoring 1)) = 0 := by
  classical
  have hcl : D.copyColoring (Sum.inr l) = 1 := if_pos ⟨l', s', hl', h⟩
  exact TangleSpace.secondCopy_of_eq_zero
    (D.part D.copyColoring D.isNodeColoring_copyColoring 1) (l := ⟨l, hcl⟩) (s := s)
    ((D.mem_legs_restrict _ _ _ _).mpr hl)

end TangleDiagram

namespace TangleSpace

variable {k : Type*} [CommRing k] {S : Type} {κ : S → SiteKind}

/-- The projection onto the first copy keeps the degree. -/
theorem firstCopy_of_mem_degreePart (D : TangleDiagram (S ⊕ S)) :
    firstCopy k κ (of k _ D) ∈ degreePart k κ D.degree := by
  classical
  unfold firstCopy
  rw [restrictSites_of]
  split_ifs with h
  · exact of_mem_degreePart k κ (D.restrictSites Sum.inl_injective h)
  · exact Submodule.zero_mem _

/-- The projection onto the second copy keeps the degree. -/
theorem secondCopy_of_mem_degreePart (D : TangleDiagram (S ⊕ S)) :
    secondCopy k κ (of k _ D) ∈ degreePart k κ D.degree := by
  classical
  unfold secondCopy
  rw [restrictSites_of]
  split_ifs with h
  · exact of_mem_degreePart k κ (D.restrictSites Sum.inr_injective h)
  · exact Submodule.zero_mem _

end TangleSpace

end Jacobi

end
