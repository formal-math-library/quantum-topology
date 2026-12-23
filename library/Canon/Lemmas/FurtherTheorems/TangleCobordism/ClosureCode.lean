/-
An oriented link code as the union of a tangle code and the mirror image of another one.
-/
import Canon.KhovanovRozansky.LinkHomology

/-!
# The code of a closed diagram

A link diagram is drawn as the union of a tangle diagram and the mirror image of another one, with
the strands of the mirror image reversed.  Its crossings are those of the two diagrams.

## Main definitions

* `FurtherTheorems.TangleCobordism.ClosureCode`: the union of two diagrams, told by the ends at the
  crossings.
-/

open KhovanovRozansky

namespace FurtherTheorems.TangleCobordism

variable {a b : ℕ}

/-- The strands leave a crossing at its first outgoing end and at the next one. -/
theorem out_outIndex {D : TangleB.PD a b} (o : D.Orientation) (c : D.Crossing) (i : ZMod 4) :
    o.out (Sum.inl (c, outIndex o c + i)) = decide (i = 0 ∨ i = 1) := by
  have key : ∀ f : ZMod 4 → Bool, (∀ i, f (i + 2) = !f i) → ∀ i,
      f ((if f 0 = true then if f 1 = true then 0 else 3 else if f 1 = true then 1 else 2) + i) =
        decide (i = 0 ∨ i = 1) := by decide
  exact key (fun i => o.out (Sum.inl (c, i))) (fun i => o.out_opp (c, i)) i

/-- If the strands leave a crossing at an end and at the next one, the first of these is the first
outgoing end. -/
theorem outIndex_eq {D : TangleB.PD a b} (o : D.Orientation) (c : D.Crossing) {i : ZMod 4}
    (h : o.out (Sum.inl (c, i)) = true) (h' : o.out (Sum.inl (c, i + 1)) = true) :
    outIndex o c = i := by
  have key : ∀ f : ZMod 4 → Bool, (∀ i, f (i + 2) = !f i) → ∀ i, f i = true → f (i + 1) = true →
      (if f 0 = true then if f 1 = true then 0 else 3 else if f 1 = true then 1 else 2) = i := by
    decide
  exact key (fun i => o.out (Sum.inl (c, i))) (fun i => o.out_opp (c, i)) i h h'

/-- At a crossing the strands in front and behind alternate. -/
theorem isOver_add_three (D : TangleB.PD a b) (c : D.Crossing) (i : ZMod 4) :
    D.isOver (c, i + 3) = !D.isOver (c, i) := by
  have key : ∀ (s : Bool) (i : ZMod 4), ((decide (i + 3 = 1 ∨ i + 3 = 3)) == s) =
      !((decide (i = 1 ∨ i = 3)) == s) := by decide
  exact key (D.oddOver c) i

/-- The oriented link diagram `X` is drawn as the union of a tangle diagram and the mirror image of
another one.  The ends at its crossings are those of the two diagrams, those of the mirror image in
the opposite order around their crossing and with the strands reversed. -/
structure ClosureCode {D₀ D₁ : TangleB.PD a b} (o₀ : D₀.Orientation) (o₁ : D₁.Orientation)
    (X : Σ P : Diagram.PD, P.Orientation) where
  /-- The ends at the crossings of the mirror image. -/
  dart₀ : D₀.Crossing × ZMod 4 → X.1.Dart
  /-- The ends at the crossings of the inside. -/
  dart₁ : D₁.Crossing × ZMod 4 → X.1.Dart
  /-- Every end at a crossing is one of the outside or of the inside. -/
  bijective : Function.Bijective (Sum.elim dart₀ dart₁)
  rot₀ : ∀ c i, X.1.rot (dart₀ (c, i + 1)) = dart₀ (c, i)
  rot₁ : ∀ c i, dart₁ (c, i + 1) = X.1.rot (dart₁ (c, i))
  out₀ : ∀ x, X.2.out (dart₀ x) = !o₀.out (Sum.inl x)
  out₁ : ∀ x, X.2.out (dart₁ x) = o₁.out (Sum.inl x)
  isOver₀ : ∀ x, X.1.isOver (dart₀ x) = D₀.isOver x
  isOver₁ : ∀ x, X.1.isOver (dart₁ x) = D₁.isOver x

namespace ClosureCode

variable {X : Σ P : Diagram.PD, P.Orientation} {D₀ D₁ : TangleB.PD a b} {o₀ : D₀.Orientation}
  {o₁ : D₁.Orientation} (h : ClosureCode o₀ o₁ X)

/-- The ends at a crossing of the mirror image follow one another backwards. -/
theorem dart₀_eq (c : D₀.Crossing) (i : ZMod 4) :
    h.dart₀ (c, i) = ((h.dart₀ (c, 0)).1, (h.dart₀ (c, 0)).2 - i) := by
  have key : ∀ n : ℕ, h.dart₀ (c, n) = ((h.dart₀ (c, 0)).1, (h.dart₀ (c, 0)).2 - n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : X.1.rot (h.dart₀ (c, (n + 1 : ℕ))) = h.dart₀ (c, n) := by
        rw [Nat.cast_succ]
        exact h.rot₀ c n
      rw [ih] at h1
      obtain ⟨h2, h3⟩ := Prod.mk.inj h1
      refine Prod.ext h2 ?_
      push_cast at h3 ⊢
      linear_combination h3
  simpa using key i.val

/-- The ends at a crossing of the inside follow one another. -/
theorem dart₁_eq (c : D₁.Crossing) (i : ZMod 4) :
    h.dart₁ (c, i) = ((h.dart₁ (c, 0)).1, (h.dart₁ (c, 0)).2 + i) := by
  have key : ∀ n : ℕ, h.dart₁ (c, n) = ((h.dart₁ (c, 0)).1, (h.dart₁ (c, 0)).2 + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, h.rot₁, ih, ← add_assoc]
      rfl
  simpa using key i.val

/-- The crossings of the union are those of the two diagrams. -/
theorem bijective_crossing :
    Function.Bijective (Sum.elim (fun c => (h.dart₀ (c, 0)).1) fun c => (h.dart₁ (c, 0)).1) := by
  constructor
  · rintro (c | c) (c' | c') h1
    · have h2 : h.dart₀ (c, 0) = h.dart₀ (c', (h.dart₀ (c', 0)).2 - (h.dart₀ (c, 0)).2) := by
        rw [h.dart₀_eq c', sub_sub_cancel]
        exact Prod.ext h1 rfl
      have h3 := h.bijective.1 (a₁ := .inl _) (a₂ := .inl _) h2
      exact congrArg Sum.inl (congrArg Prod.fst (Sum.inl.inj h3))
    · have h2 : h.dart₀ (c, 0) = h.dart₁ (c', (h.dart₀ (c, 0)).2 - (h.dart₁ (c', 0)).2) := by
        rw [h.dart₁_eq c', add_sub_cancel]
        exact Prod.ext h1 rfl
      have h3 := h.bijective.1 (a₁ := .inl _) (a₂ := .inr _) h2
      simp at h3
    · have h2 : h.dart₀ (c', 0) = h.dart₁ (c, (h.dart₀ (c', 0)).2 - (h.dart₁ (c, 0)).2) := by
        rw [h.dart₁_eq c, add_sub_cancel]
        exact Prod.ext h1.symm rfl
      have h3 := h.bijective.1 (a₁ := .inl _) (a₂ := .inr _) h2
      simp at h3
    · have h2 : h.dart₁ (c, 0) = h.dart₁ (c', (h.dart₁ (c, 0)).2 - (h.dart₁ (c', 0)).2) := by
        rw [h.dart₁_eq c', add_sub_cancel]
        exact Prod.ext h1 rfl
      have h3 := h.bijective.1 (a₁ := .inr _) (a₂ := .inr _) h2
      exact congrArg Sum.inr (congrArg Prod.fst (Sum.inr.inj h3))
  · intro c
    obtain ⟨x | x, hx⟩ := h.bijective.2 (c, 0)
    · refine ⟨.inl x.1, ?_⟩
      have h1 : h.dart₀ x = (c, 0) := hx
      rw [← Prod.mk.eta (p := x), h.dart₀_eq] at h1
      exact congrArg Prod.fst h1
    · refine ⟨.inr x.1, ?_⟩
      have h1 : h.dart₁ x = (c, 0) := hx
      rw [← Prod.mk.eta (p := x), h.dart₁_eq] at h1
      exact congrArg Prod.fst h1

/-- The first outgoing end at a crossing of the mirror image. -/
theorem outIndex₀ (c : D₀.Crossing) : outIndex (linkOrientation X.1 X.2) (h.dart₀ (c, 0)).1 =
    (h.dart₀ (c, 0)).2 - (outIndex o₀ c + 3) := by
  have h1 : ∀ i, X.2.out ((h.dart₀ (c, 0)).1, (h.dart₀ (c, 0)).2 - (outIndex o₀ c + i)) =
      !decide (i = 0 ∨ i = 1) := by
    intro i
    rw [← h.dart₀_eq, h.out₀, out_outIndex]
  refine outIndex_eq (linkOrientation X.1 X.2) _ ((h1 3).trans (by decide)) ?_
  have h2 : (h.dart₀ (c, 0)).2 - (outIndex o₀ c + 3) + 1 =
      (h.dart₀ (c, 0)).2 - (outIndex o₀ c + 2) := by ring
  rw [h2]
  exact (h1 2).trans (by decide)

/-- The first outgoing end at a crossing of the inside. -/
theorem outIndex₁ (c : D₁.Crossing) : outIndex (linkOrientation X.1 X.2) (h.dart₁ (c, 0)).1 =
    (h.dart₁ (c, 0)).2 + outIndex o₁ c := by
  have h1 : ∀ i, X.2.out ((h.dart₁ (c, 0)).1, (h.dart₁ (c, 0)).2 + (outIndex o₁ c + i)) =
      decide (i = 0 ∨ i = 1) := by
    intro i
    rw [← h.dart₁_eq, h.out₁, out_outIndex]
  refine outIndex_eq (linkOrientation X.1 X.2) _ ?_ ?_
  · rw [← add_zero (outIndex o₁ c)]
    exact h1 0
  · rw [add_assoc]
    exact h1 1

end ClosureCode

end FurtherTheorems.TangleCobordism
