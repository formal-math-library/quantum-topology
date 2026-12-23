/-
Tensor functors on framed q-tangles.
-/
import Canon.Lemmas.FurtherNotions.QTangleProducts
import Canon.FurtherNotions.BracketedIntegral

/-!
# Tensor functors on framed q-tangles

The Kontsevich integral takes one framed q-tangle above another to the composite of their series,
one beside another to the product, and vertical strands to the series without chords.  Its values on
the elementary q-tangles are printed.

## Main definitions

* `FurtherNotions.QTangleFunction`: functions of framed q-tangles with series of Jacobi diagrams as
  values.
* `FurtherNotions.IsTensorFunctor`: the functions that respect the two products of q-tangles.
* `FurtherNotions.HasElementaryValues`: the values on crossings, maxima, minima and moved brackets.

## Main results

* `FurtherNotions.isTensorFunctor_qTangleIntegral`: the Kontsevich integral is a tensor functor.
-/

open FiniteTypeFoundations FiniteTypeFoundations.QTangleDecomposition Jacobi Supplements
open StrandChord TangleB
open Kontsevich (Level)

noncomputable section

namespace FurtherNotions

variable {K : Type*} [Field K] {X Y Z : Type} {a c a₁ c₁ a₂ c₂ : ℕ}

/-! ### Diagrams of q-tangles -/

/-- `D` is a diagram of the framed q-tangle `L`, with its brackets on the ends, the component `x` of
`D` being the component `e x` of `L`. -/
structure IsDiagram (D : QTangleDecomposition X) (e : X ≃ Fin a ⊕ Fin c)
    (L : FramedParenthesizedTangleB a c) : Prop where
  /-- The diagram presents the framed tangle. -/
  presents : D.Presents e L.toFramedTangleB
  /-- The brackets at the top. -/
  top : Level.unsigned D.top = Level.unsigned L.topParen
  /-- The brackets at the bottom. -/
  bottom : Level.unsigned D.bottom = Level.unsigned L.botParen

/-- The circles of a diagram are the closed curves of the q-tangle. -/
theorem IsDiagram.closed {D : QTangleDecomposition X} {e : X ≃ Fin a ⊕ Fin c}
    {L : FramedParenthesizedTangleB a c} (h : IsDiagram D e L) :
    D.closed = fun x => (e x).isRight :=
  funext (let ⟨_, _, _, hT, _⟩ := h.presents; hT.1)

/-- Every framed q-tangle has a diagram. -/
theorem exists_diagram (e : X ≃ Fin a ⊕ Fin c) (L : FramedParenthesizedTangleB a c) :
    ∃ D : QTangleDecomposition X, IsDiagram D e L := by
  have hlen {w : NonAssocWord Bool} {l : List Bool} (h : Level.signList w = l) :
      (Level.unsigned w).length = l.length :=
    (length_signList w).symm.trans (congrArg _ h)
  obtain ⟨D, hD, ht, hb⟩ := exists_presents_unsigned e L.toFramedTangleB (hlen L.toList_topParen)
    (hlen L.toList_botParen)
  exact ⟨D, hD, ht, hb⟩

/-- The series `z` on the components named by `e` is made of the series `x` and `y` on those named
by `e₁` and `e₂`: of their diagrams beside each other, on the components joined along `p`. -/
def IsJoined [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (e₁ : Y ≃ Fin a₁ ⊕ Fin c₁) (e₂ : Z ≃ Fin a₂ ⊕ Fin c₂) (e : X ≃ Fin a ⊕ Fin c)
    (p : X → List (Y ⊕ Z))
    (x : GradedCompletion.space (TangleSpace.degreePart K (skeletonKinds fun y => (e₁ y).isRight)))
    (y : GradedCompletion.space (TangleSpace.degreePart K (skeletonKinds fun z => (e₂ z).isRight)))
    (z : GradedCompletion.space (TangleSpace.degreePart K (skeletonKinds fun x => (e x).isRight))) :
    Prop :=
  ∃ hp : IsJoining (skeletonKinds (Sum.elim (fun y => (e₁ y).isRight) fun z => (e₂ z).isRight))
      (skeletonKinds fun x => (e x).isRight) p,
    ∀ d, z.1 d = joinSpace K hp (∑ q ∈ Finset.HasAntidiagonal.antidiagonal d,
      besideClosed _ _ (x.1 q.1) (y.1 q.2))

/-- The parts determine what is made of them. -/
theorem IsJoined.eq [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
    [DecidableEq Z] {e₁ : Y ≃ Fin a₁ ⊕ Fin c₁} {e₂ : Z ≃ Fin a₂ ⊕ Fin c₂} {e : X ≃ Fin a ⊕ Fin c}
    {p : X → List (Y ⊕ Z)}
    {x : GradedCompletion.space (TangleSpace.degreePart K (skeletonKinds fun y => (e₁ y).isRight))}
    {y : GradedCompletion.space (TangleSpace.degreePart K (skeletonKinds fun z => (e₂ z).isRight))}
    {z z' : GradedCompletion.space
      (TangleSpace.degreePart K (skeletonKinds fun x => (e x).isRight))}
    (h : IsJoined e₁ e₂ e p x y z) (h' : IsJoined e₁ e₂ e p x y z') : z = z' :=
  Subtype.ext (funext fun d => (h.choose_spec d).trans (h'.choose_spec d).symm)

/-! ### Tensor functors -/

variable (K) in
/-- The functions that assign to every framed q-tangle, its components named by `e`, a series of
Jacobi diagrams on its components. -/
abbrev QTangleFunction : Type _ :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] {a c : ℕ} (e : X ≃ Fin a ⊕ Fin c),
    FramedParenthesizedTangleB a c →
      GradedCompletion.space (TangleSpace.degreePart K (skeletonKinds fun x => (e x).isRight))

/-- A function of framed q-tangles is a **tensor functor** when vertical strands have the series
without chords, a q-tangle that consists of one above another has the composite of their series, and
one that consists of one beside another has the product of their series.  Diagrams say what it
consists of, and how its components run. -/
structure IsTensorFunctor [Algebra ℚ K] (F : QTangleFunction K) : Prop where
  /-- Vertical strands. -/
  id {X : Type} [Fintype X] [DecidableEq X] {a c : ℕ} {e : X ≃ Fin a ⊕ Fin c}
    {L : FramedParenthesizedTangleB a c} {D : QTangleDecomposition X} (hD : IsDiagram D e L)
    (h : D.levels = []) : F e L = completedChordsToJacobi K _ 1
  /-- One q-tangle above another. -/
  comp {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
    [DecidableEq Z] {a c a₁ c₁ a₂ c₂ : ℕ} {e : X ≃ Fin a ⊕ Fin c} {e₁ : Y ≃ Fin a₁ ⊕ Fin c₁}
    {e₂ : Z ≃ Fin a₂ ⊕ Fin c₂} {L : FramedParenthesizedTangleB a c}
    {L₁ : FramedParenthesizedTangleB a₁ c₁} {L₂ : FramedParenthesizedTangleB a₂ c₂}
    {D : QTangleDecomposition X} {D₁ : QTangleDecomposition Y} {D₂ : QTangleDecomposition Z}
    {p : X → List (Y ⊕ Z)} (hD : IsDiagram D e L) (h₁ : IsDiagram D₁ e₁ L₁)
    (h₂ : IsDiagram D₂ e₂ L₂) (h : D.IsLinkedStack D₁ D₂ p) :
    IsJoined e₁ e₂ e p (F e₁ L₁) (F e₂ L₂) (F e L)
  /-- One q-tangle beside another. -/
  tensor {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    {a c a₁ c₁ a₂ c₂ : ℕ} {e : Y ⊕ Z ≃ Fin a ⊕ Fin c} {e₁ : Y ≃ Fin a₁ ⊕ Fin c₁}
    {e₂ : Z ≃ Fin a₂ ⊕ Fin c₂} {L : FramedParenthesizedTangleB a c}
    {L₁ : FramedParenthesizedTangleB a₁ c₁} {L₂ : FramedParenthesizedTangleB a₂ c₂}
    {D : QTangleDecomposition (Y ⊕ Z)} {D₁ : QTangleDecomposition Y} {D₂ : QTangleDecomposition Z}
    (hD : IsDiagram D e L) (h₁ : IsDiagram D₁ e₁ L₁) (h₂ : IsDiagram D₂ e₂ L₂)
    (h : D.IsBeside D₁ D₂) : IsJoined e₁ e₂ e (fun x => [x]) (F e₁ L₁) (F e₂ L₂) (F e L)

/-! ### The elementary q-tangles -/

variable [Algebra ℚ K] (φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2)))

/-- **The printed values on the elementary q-tangles**, for the series `φ` of a Drinfeld
associator. -/
structure HasElementaryValues (F : QTangleFunction K) : Prop where
  /-- A crossing has the exponential of half a chord between its strands, or its inverse, the
  strands being directed as in the q-tangle. -/
  crossing {X : Type} [Fintype X] [DecidableEq X] (e : X ≃ Fin 2 ⊕ Fin 0)
    {L : FramedParenthesizedTangleB 2 0} {pos up₀ up₁ : Bool}
    (hL : L.toFramedTangleB = .crossing pos up₀ up₁) :
    F e L = completedChordsToJacobi K _ (CompletedChordAlgebra.glue K
      (fun i => (e.symm (.inl i), 0)) ![!up₀, !up₁]
      (if pos then CompletedChordAlgebra.rMatrix K 0 1
        else (CompletedChordAlgebra.rMatrix K 0 1)⁻¹).val)
  /-- A maximum has no chord. -/
  cap {X : Type} [Fintype X] [DecidableEq X] (e : X ≃ Fin 1 ⊕ Fin 0)
    {L : FramedParenthesizedTangleB 1 0} {rightward : Bool}
    (hL : L.toFramedTangleB = .cap rightward) : F e L = completedChordsToJacobi K _ 1
  /-- A minimum has the series `ν`. -/
  cup {X : Type} [Fintype X] [DecidableEq X] (e : X ≃ Fin 1 ⊕ Fin 0)
    {L : FramedParenthesizedTangleB 1 0} {rightward : Bool}
    (hL : L.toFramedTangleB = .cup rightward) :
    F e L = completedChordsToJacobi K _
      (onComponent (e.symm (.inl 0)) (nu (associatorOfSeries K φ)))
  /-- Vertical strands with the brackets `A (B C)` at the top and `(A B) C` at the bottom have the
  associator, spread over the strands of `A`, `B` and `C`; with the brackets exchanged they have its
  inverse. -/
  move {X : Type} [Fintype X] [DecidableEq X] {w : List Bool} (e : X ≃ Fin w.length ⊕ Fin 0)
    {L : FramedParenthesizedTangleB w.length 0} (hL : L.toFramedTangleB = .strands w)
    {A B C : FreeMagma Unit} (reverse : Bool)
    (ht : Level.unsigned (if reverse then L.botParen else L.topParen) =
      Level.Shape.rightWord A B C)
    (hb : Level.unsigned (if reverse then L.topParen else L.botParen) =
      Level.Shape.leftWord A B C) :
    F e L = completedChordsToJacobi K _ (CompletedChordAlgebra.glue K
      (fun i => (e.symm (.inl i), 0)) w.get
      (CompletedChordAlgebra.pull K (fun i : Fin w.length => some
        (if (i : ℕ) < A.length then 0 else if (i : ℕ) < A.length + B.length then 1 else 2))
        (if reverse then Ring.inverse (associatorOfSeries K φ) else associatorOfSeries K φ)))

/-! ### The Kontsevich integral -/

variable {φ}

/-- **The Kontsevich integral is a tensor functor.** -/
theorem isTensorFunctor_qTangleIntegral (hφ : Associator.IsDrinfeldAssociator (1 : K) φ) :
    IsTensorFunctor (K := K) (qTangleIntegral hφ) where
  id {X _ _ a c e L D} hD h := by
    have hn (x : X) : D.numMinima x = 0 :=
      List.countP_eq_zero.2 fun j _ => absurd j.2 (by simp [h])
    rw [qTangleIntegral_eq hφ hD.presents hD.top hD.bottom,
      BracketedIntegral.withNu_of_numMinima_eq_zero D _ hn,
      BracketedIntegral.compositeValue_of_levels_eq_nil h]
  comp {X Y Z _ _ _ _ _ _ a c a₁ c₁ a₂ c₂ e e₁ e₂ L L₁ L₂ D D₁ D₂ p} hD h₁ h₂ h := by
    have hc := hD.closed
    have hc₁ := h₁.closed
    have hc₂ := h₂.closed
    rw [qTangleIntegral_eq hφ hD.presents hD.top hD.bottom,
      qTangleIntegral_eq hφ h₁.presents h₁.top h₁.bottom,
      qTangleIntegral_eq hφ h₂.presents h₂.top h₂.bottom]
    obtain ⟨levels, top, bottom, joins, closed, _, _, _, _, _, _⟩ := D
    obtain ⟨levels₁, top₁, bottom₁, joins₁, closed₁, _, _, _, _, _, _⟩ := D₁
    obtain ⟨levels₂, top₂, bottom₂, joins₂, closed₂, _, _, _, _, _, _⟩ := D₂
    obtain rfl : closed = _ := hc
    obtain rfl : closed₁ = _ := hc₁
    obtain rfl : closed₂ = _ := hc₂
    exact ⟨h.joining, fun d => h.toIsStack.integral_eq d⟩
  tensor {Y Z _ _ _ _ a c a₁ c₁ a₂ c₂ e e₁ e₂ L L₁ L₂ D D₁ D₂} hD h₁ h₂ h := by
    have hc := hD.closed
    have hc₁ := h₁.closed
    have hc₂ := h₂.closed
    unfold IsJoined
    rw [qTangleIntegral_eq hφ hD.presents hD.top hD.bottom,
      qTangleIntegral_eq hφ h₁.presents h₁.top h₁.bottom,
      qTangleIntegral_eq hφ h₂.presents h₂.top h₂.bottom, ← hc]
    have hj : IsJoining (skeletonKinds D.closed) (skeletonKinds D.closed) fun x => [x] :=
      (IsMatching.refl D).isJoining
    have key := fun d => h.twisted_eq (Φ := associatorOfSeries K φ) (a := 1) (b := 1) d
    rw [show Sum.elim (1 : Y → CompletedChordAlgebra K (Fin 1)) 1 = 1 from Sum.elim_const_const 1,
      singles_one, one_mul, twisted_one, twisted_one] at key
    have hcl := h.closed
    generalize D.closed = κ at hj hcl ⊢
    obtain ⟨levels₁, top₁, bottom₁, joins₁, closed₁, _, _, _, _, _, _⟩ := D₁
    obtain ⟨levels₂, top₂, bottom₂, joins₂, closed₂, _, _, _, _, _, _⟩ := D₂
    obtain rfl : closed₁ = _ := hc₁
    obtain rfl : closed₂ = _ := hc₂
    subst hcl
    exact ⟨hj, fun d => (key d).trans (TangleSpace.join_refl K hj _).symm⟩

end FurtherNotions

end
