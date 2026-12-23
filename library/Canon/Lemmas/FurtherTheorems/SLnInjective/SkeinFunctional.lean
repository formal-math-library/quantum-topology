/-
Functions on framed tangles that satisfy the interior relations between webs.
-/
import Canon.Lemmas.Homfly.SkeinCategory.Spanning
import Canon.Lemmas.ModifiedTrace.DualTrace
import Canon.Lemmas.Pivotal.BraidedMate

/-!
# Functions that satisfy the skein relations

A function on the morphisms between two objects of a braided monoidal category, with values in a
module, may satisfy the relations of a skein theory for the strands of an object `X` with a dual
`X'`: the crossing relation, the value of a kink and the value of a circle, in every place.  Such
functions stay such when their arguments are placed in a larger morphism, and the relations for
`X` imply those for `X'`.

## Main definitions

* `FurtherTheorems.SLnInjective.IsSkeinFunctional`: functions that satisfy the relations.

## Main results

* `FurtherTheorems.SLnInjective.IsSkeinFunctional.dual`: the relations for the dual strands.
* `FurtherTheorems.SLnInjective.isSkeinFunctional_tangle`: for functions on framed tangles the
  relations for upward strands imply those for the strands of either sign.
-/

open CategoryTheory MonoidalCategory TangleB Pivotal

namespace FurtherTheorems.SLnInjective

variable {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q]

section Braided

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The function `l` satisfies the relations of a skein theory for the strands of `X` in every
place: `p X₊ - p⁻¹ X₋ = z ‖` for the two crossings and two parallel strands, a positive kink is
`κ` times a strand and a circle is `δ` times nothing. -/
structure IsSkeinFunctional (X X' : C) [ExactPairing X X'] [ExactPairing X' X] (p : Rˣ)
    (z κ δ : R) {v w : C} (l : (v ⟶ w) → Q) : Prop where
  crossing {a : C} (f : v ⟶ a ⊗ (X ⊗ X)) (g : a ⊗ (X ⊗ X) ⟶ w) :
    (p : R) • l (f ≫ a ◁ (β_ X X).hom ≫ g) - ((p⁻¹ : Rˣ) : R) • l (f ≫ a ◁ (β_ X X).inv ≫ g) =
      z • l (f ≫ g)
  kink {a : C} (f : v ⟶ a ⊗ X) (g : a ⊗ X ⟶ w) :
    l (f ≫ a ◁ rightPartialTrace X X' (β_ X X).hom ≫ g) = κ • l (f ≫ g)
  circle {a : C} (f : v ⟶ a ⊗ 𝟙_ C) (g : a ⊗ 𝟙_ C ⟶ w) :
    l (f ≫ a ◁ rightTrace X X' (𝟙 X) ≫ g) = δ • l (f ≫ g)

namespace IsSkeinFunctional

variable {X X' : C} [ExactPairing X X'] [ExactPairing X' X] {p : Rˣ} {z κ δ : R} {v w v' w' : C}

/-- Arguments between two given morphisms. -/
theorem comp {l : (v ⟶ w) → Q} (h : IsSkeinFunctional X X' p z κ δ l) (f : v ⟶ v')
    (g : w' ⟶ w) : IsSkeinFunctional X X' p z κ δ fun t => l (f ≫ t ≫ g) where
  crossing f' g' := by simpa using h.crossing (f ≫ f') (g' ≫ g)
  kink f' g' := by simpa using h.kink (f ≫ f') (g' ≫ g)
  circle f' g' := by simpa using h.circle (f ≫ f') (g' ≫ g)

/-- Arguments with strands on their left. -/
theorem whiskerLeft {x : C} {l : (x ⊗ v ⟶ x ⊗ w) → Q} (h : IsSkeinFunctional X X' p z κ δ l) :
    IsSkeinFunctional X X' p z κ δ fun t => l (x ◁ t) where
  crossing f g := by
    simpa using h.crossing (x ◁ f ≫ (α_ _ _ _).inv) ((α_ _ _ _).hom ≫ x ◁ g)
  kink f g := by
    simpa using h.kink (x ◁ f ≫ (α_ _ _ _).inv) ((α_ _ _ _).hom ≫ x ◁ g)
  circle f g := by
    simpa using h.circle (x ◁ f ≫ (α_ _ _ _).inv) ((α_ _ _ _).hom ≫ x ◁ g)

/-- Arguments with strands on their right. -/
theorem whiskerRight {y : C} {l : (v ⊗ y ⟶ w ⊗ y) → Q} (h : IsSkeinFunctional X X' p z κ δ l) :
    IsSkeinFunctional X X' p z κ δ fun t => l (t ▷ y) := by
  have h' := (h.comp (β_ v y).hom (β_ w y).inv).whiskerLeft
  have e (t : v ⟶ w) : (β_ v y).hom ≫ y ◁ t ≫ (β_ w y).inv = t ▷ y := by
    rw [← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
  simpa only [e] using h'

/-- Arguments whose last strands are closed. -/
theorem rightPartialTrace (Y Y' : C) [ExactPairing Y Y'] [ExactPairing Y' Y] {l : (v ⟶ w) → Q}
    (h : IsSkeinFunctional X X' p z κ δ l) :
    IsSkeinFunctional X X' p z κ δ fun t => l (Pivotal.rightPartialTrace Y Y' t) := by
  simpa only [Pivotal.rightPartialTrace, Category.assoc] using
    (h.comp ((ρ_ v).inv ≫ v ◁ η_ Y Y' ≫ (α_ v Y Y').inv)
      ((α_ w Y Y').hom ≫ w ◁ ε_ Y' Y ≫ (ρ_ w).hom)).whiskerRight

/-- Arguments that are turned by cups and caps. -/
theorem rightMate (V V' W W' : C) [ExactPairing V V'] [ExactPairing W W'] {l : (W' ⟶ V') → Q}
    (h : IsSkeinFunctional X X' p z κ δ l) :
    IsSkeinFunctional X X' p z κ δ fun t => l (Pivotal.rightMate V V' W W' t) := by
  simpa only [Pivotal.rightMate, Category.assoc] using
    ((h.comp ((ρ_ W').inv ≫ W' ◁ η_ V V')
      ((α_ W' W V').inv ≫ ε_ W W' ▷ V' ≫ (λ_ V').hom)).whiskerLeft).whiskerRight

/-- The crossing relation. -/
theorem crossing_id {l : (X ⊗ X ⟶ X ⊗ X) → Q} (h : IsSkeinFunctional X X' p z κ δ l) :
    (p : R) • l (β_ X X).hom - ((p⁻¹ : Rˣ) : R) • l (β_ X X).inv = z • l (𝟙 _) := by
  simpa using h.crossing (λ_ _).inv (λ_ _).hom

/-- The value of a kink. -/
theorem kink_id {l : (X ⟶ X) → Q} (h : IsSkeinFunctional X X' p z κ δ l) :
    l (Pivotal.rightPartialTrace X X' (β_ X X).hom) = κ • l (𝟙 _) := by
  simpa using h.kink (λ_ _).inv (λ_ _).hom

/-- The value of a circle. -/
theorem circle_id {l : (𝟙_ C ⟶ 𝟙_ C) → Q} (h : IsSkeinFunctional X X' p z κ δ l) :
    l (rightTrace X X' (𝟙 X)) = δ • l (𝟙 _) := by
  simpa using h.circle (λ_ _).inv (λ_ _).hom

/-- The mate of the inverse braiding is the inverse braiding of the duals. -/
theorem rightMate_braiding_inv (X X' : C) [ExactPairing X X'] :
    Pivotal.rightMate (X ⊗ X) (X' ⊗ X') (X ⊗ X) (X' ⊗ X') (β_ X X).inv = (β_ X' X').inv := by
  rw [← cancel_mono (β_ X' X').hom, Iso.inv_hom_id, ← rightMate_braiding X X' X X',
    ← CenterInduction.rightMate_comp, Iso.hom_inv_id, CenterInduction.rightMate_id]

/-- The circles on the two sides of a strand agree if the kinks do. -/
theorem rightTrace_dual_id
    (hX : leftPartialTrace X X' (β_ X X).hom = Pivotal.rightPartialTrace X X' (β_ X X).hom) :
    rightTrace X' X (𝟙 X') = rightTrace X X' (𝟙 X) := by
  rw [rightTrace, rightTrace, id_whiskerRight, id_whiskerRight, Category.id_comp, Category.id_comp,
    ← coevaluation_comp_leftPartialTrace_braiding_hom X X',
    ← rightPartialTrace_braiding_hom_comp_evaluation X X', hX]
  simp only [Category.assoc]

/-- The relations for the strands of `X` imply those for the dual strands, if the kinks on the two
sides of a strand agree. -/
theorem dual {l : (v ⟶ w) → Q} (h : IsSkeinFunctional X X' p z κ δ l)
    (hX : leftPartialTrace X X' (β_ X X).hom = Pivotal.rightPartialTrace X X' (β_ X X).hom) :
    IsSkeinFunctional X' X p z κ δ l where
  crossing {a} f g := by
    have h1 := ((h.comp f g).whiskerLeft.rightMate (X ⊗ X) (X' ⊗ X') (X ⊗ X) (X' ⊗ X')).crossing_id
    rwa [rightMate_braiding, rightMate_braiding_inv, CenterInduction.rightMate_id,
      whiskerLeft_id, Category.id_comp] at h1
  kink {a} f g := by
    have h1 := ((h.comp f g).whiskerLeft.rightMate X X' X X').kink_id
    rwa [← hX, ModifiedTrace.rightMate_leftPartialTrace, rightMate_braiding,
      CenterInduction.rightMate_id, whiskerLeft_id, Category.id_comp] at h1
  circle {a} f g := by
    rw [rightTrace_dual_id hX]
    exact h.circle f g

end IsSkeinFunctional

end Braided

section Tangle

attribute [local instance] FT.strandPairing FT.strandPairing'

/-- **Skein relations for the strands of either sign.**  A function on framed tangles that satisfies
the crossing relation, the value of the twist and the value of the circle for upward strands
satisfies the relations for the strands of either sign. -/
theorem isSkeinFunctional_tangle {p : Rˣ} {z κ δ : R} {v w : FT} {l : (v ⟶ w) → Q}
    (hcross : ∀ (a : FT) (f : v ⟶ a ⊗ (FT.of [false] ⊗ FT.of [false]))
      (g : a ⊗ (FT.of [false] ⊗ FT.of [false]) ⟶ w),
      (p : R) • l (f ≫ a ◁ (β_ (FT.of [false]) (FT.of [false])).hom ≫ g) -
        ((p⁻¹ : Rˣ) : R) • l (f ≫ a ◁ (β_ (FT.of [false]) (FT.of [false])).inv ≫ g) =
          z • l (f ≫ g))
    (htwist : ∀ (a : FT) (f : v ⟶ a ⊗ FT.of [false]) (g : a ⊗ FT.of [false] ⟶ w),
      l (f ≫ a ◁ FT.twist.hom.app (FT.of [false]) ≫ g) = κ • l (f ≫ g))
    (hcircle : ∀ (a : FT) (f : v ⟶ a ⊗ FT.of []) (g : a ⊗ FT.of [] ⟶ w),
      l (f ≫ a ◁ Homfly.circle ≫ g) = δ • l (f ≫ g)) (s : Bool) :
    IsSkeinFunctional (FT.of [s]) (FT.of [!s]) p z κ δ l := by
  have h : IsSkeinFunctional (FT.of [false]) (FT.of [!false]) p z κ δ l := by
    refine ⟨fun f g => hcross _ f g, fun f g => ?_, fun f g => ?_⟩
    · refine Eq.trans ?_ (htwist _ f g)
      rw [Homfly.twist_eq_rightPartialTrace]
      rfl
    · refine Eq.trans ?_ (hcircle _ f g)
      rw [rightTrace, id_whiskerRight, Category.id_comp]
      rfl
  cases s with
  | false => exact h
  | true =>
    exact h.dual (Homfly.twist_eq_leftPartialTrace.symm.trans Homfly.twist_eq_rightPartialTrace)

end Tangle

end FurtherTheorems.SLnInjective
