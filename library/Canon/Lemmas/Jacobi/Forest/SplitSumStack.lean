import Canon.Jacobi.Stack
import Canon.Lemmas.Jacobi.SplitSumValues
import Canon.Lemmas.Jacobi.StackLaws

/-!
# The split sum of a stacked Jacobi diagram

A colouring of the vertices and legs of a stack of two diagrams on strands that is constant
along the edges is a pair of such colourings of the two factors, and the part of a colour in the
stack is the stack of the parts of that colour. So the split sum of a stack is a double sum over
the splittings of the two factors: the coproduct is multiplicative for the stacking product.

## Main results

* `Jacobi.TangleDiagram.isNodeColoring_stack_iff`: the colourings of a stack.
* `Jacobi.TangleDiagram.iso_restrict_stack`: a part of a stack is the stack of the parts.
* `Jacobi.TangleDiagram.splitSum_stack`: the split sum of a stack.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

open Diagram

variable {S : Type} (D E : TangleDiagram S)

section lists

variable {A B : Type*} (P : A ⊕ B → Prop) [DecidablePred P]

/-- The elements of a list of the first summand that satisfy a condition on the sum, and the
same elements found in the sum. -/
theorem map_subtypeSum_filterMap_map_inl (ls : List A) :
    (((ls.map Sum.inl).filterMap fun l =>
        if h : P l then some (⟨l, h⟩ : {l : A ⊕ B // P l}) else none).map
      (Equiv.subtypeSum (p := P))) =
      (ls.filterMap fun l =>
        if h : P (Sum.inl l) then some (⟨l, h⟩ : {l : A // P (Sum.inl l)}) else none).map
        Sum.inl := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    by_cases h : P (Sum.inl l)
    · rw [List.map_cons, List.filterMap_cons, dif_pos h, List.filterMap_cons, dif_pos h,
        List.map_cons, List.map_cons, ih]
      rfl
    · rw [List.map_cons, List.filterMap_cons, dif_neg h, List.filterMap_cons, dif_neg h, ih]

/-- The elements of a list of the second summand that satisfy a condition on the sum, and the
same elements found in the sum. -/
theorem map_subtypeSum_filterMap_map_inr (ls : List B) :
    (((ls.map Sum.inr).filterMap fun l =>
        if h : P l then some (⟨l, h⟩ : {l : A ⊕ B // P l}) else none).map
      (Equiv.subtypeSum (p := P))) =
      (ls.filterMap fun l =>
        if h : P (Sum.inr l) then some (⟨l, h⟩ : {l : B // P (Sum.inr l)}) else none).map
        Sum.inr := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    by_cases h : P (Sum.inr l)
    · rw [List.map_cons, List.filterMap_cons, dif_pos h, List.filterMap_cons, dif_pos h,
        List.map_cons, List.map_cons, ih]
      rfl
    · rw [List.map_cons, List.filterMap_cons, dif_neg h, List.filterMap_cons, dif_neg h, ih]

/-- The legs of a stack that lie in a part: those of the first factor, then those of the second
factor. -/
theorem filterMap_stack_legs (la : List A) (lb : List B) :
    (la.filterMap fun l =>
        if h : P (Sum.inl l) then some (⟨l, h⟩ : {l : A // P (Sum.inl l)}) else none).map
        Sum.inl ++
      (lb.filterMap fun l =>
        if h : P (Sum.inr l) then some (⟨l, h⟩ : {l : B // P (Sum.inr l)}) else none).map
        Sum.inr =
      (((la.map Sum.inl ++ lb.map Sum.inr).filterMap fun l =>
        if h : P l then some (⟨l, h⟩ : {l : A ⊕ B // P l}) else none).map
        (Equiv.subtypeSum (p := P))) := by
  rw [List.filterMap_append, List.map_append, map_subtypeSum_filterMap_map_inl P la,
    map_subtypeSum_filterMap_map_inr P lb]

end lists

/-- A colouring of the vertices and legs of a stack is constant along the edges exactly if its
restrictions to the two factors are. -/
theorem isNodeColoring_stack_iff {ι : Type*} (C : (stack D E).V ⊕ (stack D E).L → ι) :
    (stack D E).IsNodeColoring C ↔
      D.IsNodeColoring (fun a => C (Sum.map Sum.inl Sum.inl a)) ∧
        E.IsNodeColoring (fun b => C (Sum.map Sum.inr Sum.inr b)) := by
  have eL : ∀ x : HalfEdge D.V D.L,
      C (vertexOf ((stack D E).graph.pair (sumEquiv D.V E.V D.L E.L (Sum.inl x)))) =
        C (Sum.map Sum.inl Sum.inl (vertexOf (D.graph.pair x))) := fun x =>
    congrArg C ((congrArg vertexOf (stack_pair_inl D E x)).trans
      (vertexOf_sumEquiv_inl (W := E.V) (M := E.L) _))
  have eR : ∀ y : HalfEdge E.V E.L,
      C (vertexOf ((stack D E).graph.pair (sumEquiv D.V E.V D.L E.L (Sum.inr y)))) =
        C (Sum.map Sum.inr Sum.inr (vertexOf (E.graph.pair y))) := fun y =>
    congrArg C ((congrArg vertexOf (stack_pair_inr D E y)).trans
      (vertexOf_sumEquiv_inr (V := D.V) (L := D.L) _))
  have eL' : ∀ x : HalfEdge D.V D.L,
      C (vertexOf (sumEquiv D.V E.V D.L E.L (Sum.inl x))) =
        C (Sum.map Sum.inl Sum.inl (vertexOf x)) := fun x =>
    congrArg C (vertexOf_sumEquiv_inl (W := E.V) (M := E.L) x)
  have eR' : ∀ y : HalfEdge E.V E.L,
      C (vertexOf (sumEquiv D.V E.V D.L E.L (Sum.inr y))) =
        C (Sum.map Sum.inr Sum.inr (vertexOf y)) := fun y =>
    congrArg C (vertexOf_sumEquiv_inr (V := D.V) (L := D.L) y)
  constructor
  · intro h
    exact ⟨fun x => (eL x).symm.trans ((h _).trans (eL' x)),
      fun y => (eR y).symm.trans ((h _).trans (eR' y))⟩
  · rintro ⟨hD, hE⟩ X
    obtain ⟨x | y, rfl⟩ := (sumEquiv D.V E.V D.L E.L).surjective X
    · exact (eL x).trans ((hD x).trans (eL' x).symm)
    · exact (eR y).trans ((hE y).trans (eR' y).symm)

/-- A part of a stack of two diagrams meets the first factor in a part. -/
theorem IsPart.stack_inl {P : (stack D E).V ⊕ (stack D E).L → Prop}
    (hP : (stack D E).IsPart P) : D.IsPart fun a => P (Sum.map Sum.inl Sum.inl a) := by
  intro x
  have h := hP (sumEquiv D.V E.V D.L E.L (Sum.inl x))
  have e1 : vertexOf ((stack D E).graph.pair (sumEquiv D.V E.V D.L E.L (Sum.inl x))) =
      Sum.map Sum.inl Sum.inl (vertexOf (D.graph.pair x)) :=
    (congrArg vertexOf (stack_pair_inl D E x)).trans
      (vertexOf_sumEquiv_inl (W := E.V) (M := E.L) _)
  have e2 : vertexOf (sumEquiv D.V E.V D.L E.L (Sum.inl x)) =
      Sum.map Sum.inl Sum.inl (vertexOf x) := vertexOf_sumEquiv_inl (W := E.V) (M := E.L) x
  exact (iff_of_eq (congrArg P e1)).symm.trans (h.trans (iff_of_eq (congrArg P e2)))

/-- A part of a stack of two diagrams meets the second factor in a part. -/
theorem IsPart.stack_inr {P : (stack D E).V ⊕ (stack D E).L → Prop}
    (hP : (stack D E).IsPart P) : E.IsPart fun b => P (Sum.map Sum.inr Sum.inr b) := by
  intro y
  have h := hP (sumEquiv D.V E.V D.L E.L (Sum.inr y))
  have e1 : vertexOf ((stack D E).graph.pair (sumEquiv D.V E.V D.L E.L (Sum.inr y))) =
      Sum.map Sum.inr Sum.inr (vertexOf (E.graph.pair y)) :=
    (congrArg vertexOf (stack_pair_inr D E y)).trans
      (vertexOf_sumEquiv_inr (V := D.V) (L := D.L) _)
  have e2 : vertexOf (sumEquiv D.V E.V D.L E.L (Sum.inr y)) =
      Sum.map Sum.inr Sum.inr (vertexOf y) := vertexOf_sumEquiv_inr (V := D.V) (L := D.L) y
  exact (iff_of_eq (congrArg P e1)).symm.trans (h.trans (iff_of_eq (congrArg P e2)))

/-- A part of a stack of two diagrams is the stack of the parts in which it meets the two
factors. -/
theorem iso_restrict_stack {κ : S → SiteKind}
    (P : (stack D E).V ⊕ (stack D E).L → Prop) [DecidablePred P] (hP : (stack D E).IsPart P) :
    Iso κ ((stack D E).restrict P hP)
      (stack (D.restrict (fun a => P (Sum.map Sum.inl Sum.inl a)) (hP.stack_inl D E))
        (E.restrict (fun b => P (Sum.map Sum.inr Sum.inr b)) (hP.stack_inr D E))) := by
  set PD : D.V ⊕ D.L → Prop := fun a => P (Sum.map Sum.inl Sum.inl a) with hPD
  set PE : E.V ⊕ E.L → Prop := fun b => P (Sum.map Sum.inr Sum.inr b) with hPE
  set T := stack (D.restrict PD (hP.stack_inl D E)) (E.restrict PE (hP.stack_inr D E)) with hT
  let f : {v : D.V ⊕ E.V // P (Sum.inl v)} ≃
      {v : D.V // PD (Sum.inl v)} ⊕ {w : E.V // PE (Sum.inl w)} :=
    Equiv.subtypeSum (p := fun v => P (Sum.inl v))
  let g : {l : D.L ⊕ E.L // P (Sum.inr l)} ≃
      {l : D.L // PD (Sum.inr l)} ⊕ {m : E.L // PE (Sum.inr m)} :=
    Equiv.subtypeSum (p := fun l => P (Sum.inr l))
  let inclT : HalfEdge T.V T.L → HalfEdge (stack D E).V (stack D E).L := fun y =>
    sumEquiv D.V E.V D.L E.L (Sum.map (D.partIncl PD) (E.partIncl PE)
      ((sumEquiv {v : D.V // PD (Sum.inl v)} {w : E.V // PE (Sum.inl w)}
        {l : D.L // PD (Sum.inr l)} {m : E.L // PE (Sum.inr m)}).symm y))
  have hinj : Function.Injective inclT := fun y y' h =>
    (sumEquiv _ _ _ _).symm.injective
      ((Sum.map_injective.mpr ⟨D.partIncl_injective PD, E.partIncl_injective PE⟩)
        ((sumEquiv D.V E.V D.L E.L).injective h))
  have hincl : ∀ x : HalfEdge {v : D.V ⊕ E.V // P (Sum.inl v)} {l : D.L ⊕ E.L // P (Sum.inr l)},
      inclT (halfEdgeEquiv f g x) = (stack D E).partIncl P x := by
    rintro (⟨⟨v | w, hv⟩, j⟩ | ⟨l | m, hl⟩) <;> rfl
  have hinl : ∀ z : HalfEdge {v : D.V // PD (Sum.inl v)} {l : D.L // PD (Sum.inr l)},
      inclT (sumEquiv _ _ _ _ (Sum.inl z)) =
        sumEquiv D.V E.V D.L E.L (Sum.inl (D.partIncl PD z)) := by
    rintro (⟨v, j⟩ | l) <;> rfl
  have hinr : ∀ z : HalfEdge {w : E.V // PE (Sum.inl w)} {m : E.L // PE (Sum.inr m)},
      inclT (sumEquiv _ _ _ _ (Sum.inr z)) =
        sumEquiv D.V E.V D.L E.L (Sum.inr (E.partIncl PE z)) := by
    rintro (⟨v, j⟩ | l) <;> rfl
  have hpairT : ∀ y : HalfEdge T.V T.L,
      inclT (T.graph.pair y) = (stack D E).graph.pair (inclT y) := by
    intro y
    obtain ⟨y₁ | y₂, rfl⟩ := (sumEquiv {v : D.V // PD (Sum.inl v)} {w : E.V // PE (Sum.inl w)}
        {l : D.L // PD (Sum.inr l)} {m : E.L // PE (Sum.inr m)}).surjective y
    · exact (congrArg inclT (stack_pair_inl (D.restrict PD (hP.stack_inl D E))
        (E.restrict PE (hP.stack_inr D E)) y₁)).trans <| (hinl _).trans <|
        (congrArg (fun z => sumEquiv D.V E.V D.L E.L (Sum.inl z))
          (D.partIncl_restrictGraph_pair PD (hP.stack_inl D E) y₁)).trans <|
        (stack_pair_inl D E _).symm.trans (congrArg (stack D E).graph.pair (hinl y₁).symm)
    · exact (congrArg inclT (stack_pair_inr (D.restrict PD (hP.stack_inl D E))
        (E.restrict PE (hP.stack_inr D E)) y₂)).trans <| (hinr _).trans <|
        (congrArg (fun z => sumEquiv D.V E.V D.L E.L (Sum.inr z))
          (E.partIncl_restrictGraph_pair PE (hP.stack_inr D E) y₂)).trans <|
        (stack_pair_inr D E _).symm.trans (congrArg (stack D E).graph.pair (hinr y₂).symm)
  refine Iso.of_pair (D := (stack D E).restrict P hP) (E := T) f g (fun x => ?_) (fun t => ?_)
  · exact hinj ((hpairT _).trans <| (congrArg (stack D E).graph.pair (hincl x)).trans <|
      ((stack D E).partIncl_restrictGraph_pair P hP x).symm.trans (hincl _).symm)
  · refine SiteKind.SameLegs.of_eq _ ?_
    exact @filterMap_stack_legs D.L E.L (fun l => P (Sum.inr l))
      (fun l => ‹DecidablePred P› (Sum.inr l)) (D.legs t) (E.legs t)

/-- The colourings of the vertices and legs of a stack of two diagrams are the pairs of
colourings of the two factors. -/
def stackColourings (V₁ V₂ L₁ L₂ ι : Type*) :
    ((V₁ ⊕ V₂) ⊕ (L₁ ⊕ L₂) → ι) ≃ (V₁ ⊕ L₁ → ι) × (V₂ ⊕ L₂ → ι) where
  toFun C := (fun a => C (Sum.map Sum.inl Sum.inl a), fun b => C (Sum.map Sum.inr Sum.inr b))
  invFun p := Sum.elim (Sum.elim (fun v => p.1 (Sum.inl v)) fun w => p.2 (Sum.inl w))
    (Sum.elim (fun l => p.1 (Sum.inr l)) fun m => p.2 (Sum.inr m))
  left_inv C := funext (by rintro ((v | w) | (l | m)) <;> rfl)
  right_inv p := Prod.ext (funext (by rintro (v | l) <;> rfl)) (funext (by rintro (w | m) <;> rfl))

variable {k : Type*} [CommRing k] {κ : S → SiteKind} {M : Type*} [AddCommGroup M] [Module k M]
  (β : TangleSpace k κ →ₗ[k] TangleSpace k κ →ₗ[k] M)

/-- The term of a colouring in the split sum of a stack of two diagrams is the term of the pair
of its restrictions to the two factors. -/
theorem splitTerm_stack (C : (stack D E).V ⊕ (stack D E).L → Fin 2) :
    (if h : (stack D E).IsNodeColoring C then
      β (TangleSpace.of k κ ((stack D E).part C h 0))
        (TangleSpace.of k κ ((stack D E).part C h 1)) else 0) =
    if h : D.IsNodeColoring (fun a => C (Sum.map Sum.inl Sum.inl a)) ∧
        E.IsNodeColoring (fun b => C (Sum.map Sum.inr Sum.inr b)) then
      β (TangleSpace.of k κ (stack (D.part (fun a => C (Sum.map Sum.inl Sum.inl a)) h.1 0)
          (E.part (fun b => C (Sum.map Sum.inr Sum.inr b)) h.2 0)))
        (TangleSpace.of k κ (stack (D.part (fun a => C (Sum.map Sum.inl Sum.inl a)) h.1 1)
          (E.part (fun b => C (Sum.map Sum.inr Sum.inr b)) h.2 1))) else 0 := by
  by_cases hC : (stack D E).IsNodeColoring C
  · have hDE := (isNodeColoring_stack_iff D E C).1 hC
    have e : ∀ i : Fin 2,
        TangleSpace.of k κ (stack (D.part (fun a => C (Sum.map Sum.inl Sum.inl a)) hDE.1 i)
          (E.part (fun b => C (Sum.map Sum.inr Sum.inr b)) hDE.2 i)) =
        TangleSpace.of k κ ((stack D E).part C hC i) := fun i =>
      TangleSpace.of_iso (iso_restrict_stack D E (fun a => C a = i) (hC.isPart i))
    rw [dif_pos hC, dif_pos hDE, e 0, e 1]
  · rw [dif_neg hC, dif_neg fun h => hC ((isNodeColoring_stack_iff D E C).2 h)]

/-- The split sum of a stack of two diagrams: the splittings of the stack are the pairs of a
splitting of the first factor and a splitting of the second, and each part of the stack is the
stack of the parts of the factors. -/
theorem splitSum_stack :
    splitSum β (stack D E) =
      ∑ c : D.V ⊕ D.L → Fin 2, ∑ e : E.V ⊕ E.L → Fin 2,
        if h : D.IsNodeColoring c ∧ E.IsNodeColoring e then
          β (TangleSpace.of k κ (stack (D.part c h.1 0) (E.part e h.2 0)))
            (TangleSpace.of k κ (stack (D.part c h.1 1) (E.part e h.2 1))) else 0 := by
  unfold splitSum
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (stackColourings D.V E.V D.L E.L (Fin 2)) _ _ fun C =>
    splitTerm_stack D E β C

end TangleDiagram

end Jacobi

end
