import Canon.Lemmas.Braid.LabelledExponent
import Canon.Lemmas.FurtherTheory.LinkAugmentation.Components

/-!
# The longitude of a component

The product of the longitudes of the strands of a component is the longitude of the component.
-/

noncomputable section

namespace FurtherTheory.LinkAugmentation

open KnotContact

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The self-writhe of a component is the exponent sum of the letters between two of its strands. -/
theorem selfWrithe_eq_weightedExponent (π : Equiv.Perm (Fin n)) (w : List (Fin (n - 1) × Bool))
    (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    selfWrithe π w τ i = Braid.weightedExponent (fun p q : Bool => if p ∧ q then 1 else 0) w
      fun x => decide (π.SameCycle i (τ x)) := by
  induction w generalizing τ with
  | nil => rfl
  | cons g w ih =>
    obtain ⟨k, b⟩ := g
    rw [selfWrithe, ih, Braid.weightedExponent_cons]
    refine congrArg₂ _ ?_ rfl
    change (if π.SameCycle i (τ (letterFst k)) ∧ π.SameCycle i (τ (letterSnd k)) then
      if b then 1 else -1 else 0) = if b then
        if decide (π.SameCycle i (τ (letterFst k))) ∧ decide (π.SameCycle i (τ (letterSnd k)))
          then (1 : ℤ) else 0
        else -if decide (π.SameCycle i (τ (letterSnd k))) ∧ decide (π.SameCycle i (τ (letterFst k)))
          then (1 : ℤ) else 0
    cases b <;> simp [and_comm]
    split_ifs <;> rfl

/-- The self-writhe of the component of the strand `i`, by the labels of the strands. -/
def componentWrithe (w : List (Fin (n - 1) × Bool)) (i : Fin n) : ℤ :=
  Braid.weightedExponent (fun p q : Bool => if p ∧ q then 1 else 0) w
    fun x => decide (SameComponent w i x)

theorem selfWrithe_eq_componentWrithe (w : List (Fin (n - 1) × Bool)) (i : Fin n) :
    selfWrithe (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w))) w 1 i =
      componentWrithe w i :=
  selfWrithe_eq_weightedExponent _ w 1 i

/-- The longitude of the component of the strand `i`. -/
def componentLongitude (w : List (Fin (n - 1) × Bool)) (lam μ : Fin n → Rˣ) (Q : Rˣ) (i : Fin n) :
    Rˣ :=
  lam i * μ i ^ componentWrithe w i *
    Q ^ (-((componentWrithe w i - Nat.card {j // SameComponent w i j} + 1) / 2))

/-- The values of the variables are equal on the strands of one component. -/
def IsConstant (w : List (Fin (n - 1) × Bool)) (lam μ : Fin n → Rˣ) : Prop :=
  ∀ i j, SameComponent w i j → lam i = lam j ∧ μ i = μ j

/-- The product of the longitudes of the strands of a component. -/
theorem prod_linkLongitude {w : List (Fin (n - 1) × Bool)} {lam μ : Fin n → Rˣ}
    (h : IsConstant w lam μ) (Q : Rˣ) (x : Fin n) :
    ∏ i with SameComponent w x i, linkLongitude w lam μ Q i = componentLongitude w lam μ Q x := by
  obtain ⟨f, ⟨hf, hx⟩, huniq⟩ := existsUnique_firstStrand w x
  have hfx : ∀ j, SameComponent w f j ↔ SameComponent w x j := fun j =>
    ⟨hx.trans, hx.symm.trans⟩
  rw [Finset.prod_eq_single f]
  · simp only [linkLongitude, hf, ↓reduceIte, selfWrithe_eq_componentWrithe, componentLongitude,
      componentWrithe, hfx, h _ _ hx]
  · intro i hi hif
    rw [linkLongitude, if_neg fun hi' => hif (huniq i ⟨hi', (Finset.mem_filter.1 hi).2⟩)]
  · exact fun hf' => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩) hf'

end FurtherTheory.LinkAugmentation
