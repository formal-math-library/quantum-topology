/-
The pentagon of the associativity of stacking of shifted smoothings.
-/
import Canon.Lemmas.FoamCategories.Kirby.StackAssocLift

/-!
# The pentagon of stacking

The two ways of rebracketing four stacked smoothings by the associator agree.  Both are classes
of invertible dotted cobordisms that are natural in dotted cobordisms of the four factors, and
every single dot on the stack comes from one of the factors, so their difference commutes with
all dots and is the product cobordism.

## Main results

* `FoamCat.stackAssoc_pentagon`: the pentagon.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {R : Type} [CommRing R] {a b c d e : ℕ}

/-- A single dot on a stack comes from a single dot on one of its factors. -/
theorem exists_stackDot_eq_dotAt (X : ShiftedDotted R (b + c)) (Y : ShiftedDotted R (a + b))
    (x : Port (stackObj X Y).smoothing (stackObj X Y).smoothing) :
    (∃ p, stackDot (dotAt X.smoothing p) (DottedCobordism.id Y.smoothing) = dotAt _ x) ∨
      ∃ p, stackDot (DottedCobordism.id X.smoothing) (dotAt Y.smoothing p) = dotAt _ x := by
  have hout : ∀ q, ∃ y, (stackArcs a b c).pair (Sum.inl q) = Sum.inr y := fun q => by
    change ∃ y, stackPair a b c (Sum.inl q) = Sum.inr y
    unfold stackPair
    by_cases h : (q : ℕ) < a
    · exact ⟨_, dif_pos h⟩
    · exact ⟨_, dif_neg h⟩
  obtain ⟨i, p, h⟩ := exists_dotMap_eq_addDots (stackArcs a b c) (isDrawable_stackArcs a b c) rfl
    hout (fun i => (stackSlots X Y i).smoothing) x
  match i, p, h with
  | ⟨0, _⟩, p, h =>
    refine Or.inl ⟨p, Eq.trans (congrArg (stackArcs a b c).dotMap (funext fun j => ?_)) h⟩
    match j with
    | ⟨0, _⟩ => exact (dotInHole_self (fun i => (stackSlots X Y i).smoothing) (0 : Fin 2) p).symm
    | ⟨1, _⟩ =>
      exact (dotInHole_of_ne (fun i => (stackSlots X Y i).smoothing)
        (show (1 : Fin 2) ≠ 0 by decide) p).symm
  | ⟨1, _⟩, p, h =>
    refine Or.inr ⟨p, Eq.trans (congrArg (stackArcs a b c).dotMap (funext fun j => ?_)) h⟩
    match j with
    | ⟨0, _⟩ =>
      exact (dotInHole_of_ne (fun i => (stackSlots X Y i).smoothing)
        (show (0 : Fin 2) ≠ 1 by decide) p).symm
    | ⟨1, _⟩ => exact (dotInHole_self (fun i => (stackSlots X Y i).smoothing) (1 : Fin 2) p).symm

section Quad

variable (R a b c d e)

/-- Four shifted smoothings one above the other, the upper one first. -/
abbrev StackQuad : Type 1 :=
  ShiftedDotted R (d + e) × StackTriple R a b c d

variable {R a b c d e}

/-- Four dotted cobordisms one above the other. -/
abbrev QuadDot (t t' : StackQuad R a b c d e) : Type :=
  DottedCobordism t.1.smoothing t'.1.smoothing × TripleDot t.2 t'.2

/-- The associator on four factors, kept on the upper one. -/
def DotIso.stackUpper {P Q : StackTriple R a b c d → ShiftedDotted R (a + d)}
    {f : ∀ t t', TripleDot t t' → DottedCobordism (P t).smoothing (P t').smoothing}
    {g : ∀ t t', TripleDot t t' → DottedCobordism (Q t).smoothing (Q t').smoothing}
    (α : DotIso f g) :
    DotIso (ι := StackQuad R a b c d e) (μ := QuadDot)
      (fun t t' u => stackDot u.1 (f t.2 t'.2 u.2))
      (fun t t' u => stackDot u.1 (g t.2 t'.2 u.2)) where
  hom t := stackDot (DottedCobordism.id t.1.smoothing) (α.hom t.2)
  inv t := stackDot (DottedCobordism.id t.1.smoothing) (α.inv t.2)
  hom_inv t := by rw [stackDot_comp, α.hom_inv, DottedCobordism.id_comp, stackDot_id]
  inv_hom t := by rw [stackDot_comp, α.inv_hom, DottedCobordism.id_comp, stackDot_id]
  natural t t' u := by
    rw [stackDot_comp, stackDot_comp, α.natural, DottedCobordism.id_comp, DottedCobordism.comp_id]

/-- The associator on four factors, kept below the lower one. -/
def DotIso.stackLower {P Q : StackTriple R b c d e → ShiftedDotted R (b + e)}
    {f : ∀ t t', TripleDot t t' → DottedCobordism (P t).smoothing (P t').smoothing}
    {g : ∀ t t', TripleDot t t' → DottedCobordism (Q t).smoothing (Q t').smoothing}
    (α : DotIso f g) :
    DotIso (ι := StackQuad R a b c d e) (μ := QuadDot)
      (fun t t' u => stackDot (f (t.1, t.2.1, t.2.2.1) (t'.1, t'.2.1, t'.2.2.1)
        (u.1, u.2.1, u.2.2.1)) u.2.2.2)
      (fun t t' u => stackDot (g (t.1, t.2.1, t.2.2.1) (t'.1, t'.2.1, t'.2.2.1)
        (u.1, u.2.1, u.2.2.1)) u.2.2.2) where
  hom t := stackDot (α.hom (t.1, t.2.1, t.2.2.1)) (DottedCobordism.id t.2.2.2.smoothing)
  inv t := stackDot (α.inv (t.1, t.2.1, t.2.2.1)) (DottedCobordism.id t.2.2.2.smoothing)
  hom_inv t := by rw [stackDot_comp, α.hom_inv, DottedCobordism.id_comp, stackDot_id]
  inv_hom t := by rw [stackDot_comp, α.inv_hom, DottedCobordism.id_comp, stackDot_id]
  natural t t' u := by
    rw [stackDot_comp, stackDot_comp, α.natural, DottedCobordism.id_comp, DottedCobordism.comp_id]

/-- A natural automorphism of four stacked dotted cobordisms is trivial. -/
theorem DotIso.hom_eq_id
    (τ : DotIso (ι := StackQuad R a b c d e) (μ := QuadDot)
      (fun _ _ u => stackDot (stackDot (stackDot u.1 u.2.1) u.2.2.1) u.2.2.2)
      (fun _ _ u => stackDot (stackDot (stackDot u.1 u.2.1) u.2.2.1) u.2.2.2))
    (t : StackQuad R a b c d e) : τ.hom t = DottedCobordism.id _ := by
  refine eq_id_of_comm_addDots (τ.hom_inv t) (τ.inv_hom t) fun x => ?_
  obtain ⟨X, Y, Z, W⟩ := t
  obtain ⟨u, hu⟩ : ∃ u : QuadDot (X, Y, Z, W) (X, Y, Z, W),
      stackDot (stackDot (stackDot u.1 u.2.1) u.2.2.1) u.2.2.2 = dotAt _ x := by
    rcases exists_stackDot_eq_dotAt (stackObj (stackObj X Y) Z) W x with ⟨p, hp⟩ | ⟨p, hp⟩
    · rcases exists_stackDot_eq_dotAt (stackObj X Y) Z p with ⟨q, hq⟩ | ⟨q, hq⟩
      · rcases exists_stackDot_eq_dotAt X Y q with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨(dotAt _ r, DottedCobordism.id _, DottedCobordism.id _, DottedCobordism.id _),
            by simp only [hr, hq, hp]⟩
        · exact ⟨(DottedCobordism.id _, dotAt _ r, DottedCobordism.id _, DottedCobordism.id _),
            by simp only [hr, hq, hp]⟩
      · exact ⟨(DottedCobordism.id _, DottedCobordism.id _, dotAt _ q, DottedCobordism.id _),
          by simp only [stackDot_id, hq, hp]⟩
    · exact ⟨(DottedCobordism.id _, DottedCobordism.id _, DottedCobordism.id _, dotAt _ p),
        by simp only [stackDot_id, hp]⟩
  have h := τ.natural _ _ u
  rwa [hu] at h

/-- Natural families of dotted cobordisms on four stacked smoothings are unique. -/
theorem DotIso.hom_unique {P : StackQuad R a b c d e → Smoothing (a + e)}
    {f : ∀ t t', QuadDot t t' → DottedCobordism (P t) (P t')}
    (L M : DotIso f fun _ _ u => stackDot (stackDot (stackDot u.1 u.2.1) u.2.2.1) u.2.2.2)
    (t : StackQuad R a b c d e) : L.hom t = M.hom t := by
  have hτ : (M.inv t).comp (L.hom t) = DottedCobordism.id _ :=
    DotIso.hom_eq_id (M.symm.trans L) t
  rw [← DottedCobordism.id_comp (L.hom t), ← M.hom_inv t, DottedCobordism.comp_assoc, hτ,
    DottedCobordism.comp_id]

/-- The associators of one bracket type as natural families of dotted cobordisms. -/
abbrev TripleDotIso (R : Type) [CommRing R] (a b c d : ℕ) :=
  DotIso (ι := StackTriple R a b c d) (μ := TripleDot)
    (P := fun t => (stackObj t.1 (stackObj t.2.1 t.2.2)).smoothing)
    (Q := fun t => (stackObj (stackObj t.1 t.2.1) t.2.2).smoothing)
    (fun _ _ u => stackDot u.1 (stackDot u.2.1 u.2.2))
    (fun _ _ u => stackDot (stackDot u.1 u.2.1) u.2.2)

/-- Natural families of dotted cobordisms from the right bracketing to the left one. -/
abbrev QuadDotIso (R : Type) [CommRing R] (a b c d e : ℕ) :=
  DotIso (ι := StackQuad R a b c d e) (μ := QuadDot)
    (P := fun t => (stackObj t.1 (stackObj t.2.1 (stackObj t.2.2.1 t.2.2.2))).smoothing)
    (Q := fun t => (stackObj (stackObj (stackObj t.1 t.2.1) t.2.2.1) t.2.2.2).smoothing)
    (fun _ _ u => stackDot u.1 (stackDot u.2.1 (stackDot u.2.2.1 u.2.2.2)))
    (fun _ _ u => stackDot (stackDot (stackDot u.1 u.2.1) u.2.2.1) u.2.2.2)

/-- Rebracketing in two steps. -/
def quadTwoSteps (α : TripleDotIso R a c d e) (β : TripleDotIso R a b c e) :
    QuadDotIso R a b c d e where
  hom t := (α.hom (t.1, t.2.1, stackObj t.2.2.1 t.2.2.2)).comp
    (β.hom (stackObj t.1 t.2.1, t.2.2.1, t.2.2.2))
  inv t := (β.inv (stackObj t.1 t.2.1, t.2.2.1, t.2.2.2)).comp
    (α.inv (t.1, t.2.1, stackObj t.2.2.1 t.2.2.2))
  hom_inv _ := comp_inverse (α.hom_inv _) (β.hom_inv _)
  inv_hom _ := comp_inverse (β.inv_hom _) (α.inv_hom _)
  natural t t' u := comp_square
    (α.natural (t.1, t.2.1, stackObj t.2.2.1 t.2.2.2) (t'.1, t'.2.1, stackObj t'.2.2.1 t'.2.2.2)
      (u.1, u.2.1, stackDot u.2.2.1 u.2.2.2))
    (β.natural (stackObj t.1 t.2.1, t.2.2.1, t.2.2.2) (stackObj t'.1 t'.2.1, t'.2.2.1, t'.2.2.2)
      (stackDot u.1 u.2.1, u.2.2.1, u.2.2.2))

/-- Rebracketing in three steps. -/
def quadThreeSteps (α : TripleDotIso R a b c d) (β : TripleDotIso R a b d e)
    (γ : TripleDotIso R b c d e) : QuadDotIso R a b c d e where
  hom t := (stackDot (DottedCobordism.id t.1.smoothing) (α.hom t.2)).comp
    ((β.hom (t.1, stackObj t.2.1 t.2.2.1, t.2.2.2)).comp
      (stackDot (γ.hom (t.1, t.2.1, t.2.2.1)) (DottedCobordism.id t.2.2.2.smoothing)))
  inv t := ((stackDot (γ.inv (t.1, t.2.1, t.2.2.1)) (DottedCobordism.id t.2.2.2.smoothing)).comp
      (β.inv (t.1, stackObj t.2.1 t.2.2.1, t.2.2.2))).comp
    (stackDot (DottedCobordism.id t.1.smoothing) (α.inv t.2))
  hom_inv t := comp_inverse (α.stackUpper.hom_inv t)
    (comp_inverse (β.hom_inv _) (γ.stackLower.hom_inv t))
  inv_hom t := comp_inverse (comp_inverse (γ.stackLower.inv_hom t) (β.inv_hom _))
    (α.stackUpper.inv_hom t)
  natural t t' u := comp_square (α.stackUpper.natural t t' u)
    (comp_square (β.natural (t.1, stackObj t.2.1 t.2.2.1, t.2.2.2)
      (t'.1, stackObj t'.2.1 t'.2.2.1, t'.2.2.2) (u.1, stackDot u.2.1 u.2.2.1, u.2.2.2))
      (γ.stackLower.natural t t' u))

/-- **The pentagon of the associativity of stacking.** -/
theorem stackAssoc_pentagon (X : ShiftedDotted R (d + e)) (Y : ShiftedDotted R (c + d))
    (Z : ShiftedDotted R (b + c)) (W : ShiftedDotted R (a + b)) :
    (stackAssoc X Y (stackObj Z W)).hom ≫ (stackAssoc (stackObj X Y) Z W).hom =
      stackMap (𝟙 X) (stackAssoc Y Z W).hom ≫ (stackAssoc X (stackObj Y Z) W).hom ≫
        stackMap (stackAssoc X Y Z).hom (𝟙 W) := by
  obtain ⟨α₁, h₁⟩ := exists_stackAssoc_lift (R := R) (a := a) (b := c) (c := d) (d := e)
  obtain ⟨α₂, h₂⟩ := exists_stackAssoc_lift (R := R) (a := a) (b := b) (c := c) (d := e)
  obtain ⟨α₃, h₃⟩ := exists_stackAssoc_lift (R := R) (a := a) (b := b) (c := c) (d := d)
  obtain ⟨α₄, h₄⟩ := exists_stackAssoc_lift (R := R) (a := a) (b := b) (c := d) (d := e)
  obtain ⟨α₅, h₅⟩ := exists_stackAssoc_lift (R := R) (a := b) (b := c) (c := d) (d := e)
  have hL : ((stackAssoc X Y (stackObj Z W)).hom ≫ (stackAssoc (stackObj X Y) Z W).hom).hom =
      Cob3Dotl.homMk R ((quadTwoSteps α₁ α₂).hom (X, Y, Z, W)) :=
    hom_comp_eq (h₁ (X, Y, stackObj Z W)) (h₂ (stackObj X Y, Z, W))
  have hM : (stackMap (𝟙 X) (stackAssoc Y Z W).hom ≫ (stackAssoc X (stackObj Y Z) W).hom ≫
        stackMap (stackAssoc X Y Z).hom (𝟙 W)).hom =
      Cob3Dotl.homMk R ((quadThreeSteps α₃ α₄ α₅).hom (X, Y, Z, W)) :=
    hom_comp_eq (stackMap_hom_of_eq (Cob3Dotl.homMk_id R X.smoothing).symm (h₃ (Y, Z, W)))
      (hom_comp_eq (h₄ (X, stackObj Y Z, W))
        (stackMap_hom_of_eq (h₅ (X, Y, Z)) (Cob3Dotl.homMk_id R W.smoothing).symm))
  exact WideSubcategory.hom_ext _
    (hL.trans ((congrArg (Cob3Dotl.homMk R) (DotIso.hom_unique
      (quadTwoSteps α₁ α₂) (quadThreeSteps α₃ α₄ α₅) (X, Y, Z, W))).trans hM.symm))

end Quad

end FoamCat

end
