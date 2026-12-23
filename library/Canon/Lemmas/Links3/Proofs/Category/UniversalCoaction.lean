/-
The jump of an object round a handle is dual to the universal coaction.
-/
import Canon.Lemmas.TensorCat.ChosenDualCoend
import Canon.Other.Proofs.Lemmas.Category.Pattern.Jump
import Canon.Published3.Category.UniversalCoaction

/-!
# The jump of an object and the universal coaction

A proof in the library lets an object `x` with a left dual `V` jump to the coend next to itself
(`Canon.CoendCowedge.pairJump`).  It is the morphism that Mathlib's adjunction makes of the
component `x ⊗ V ⟶ F` of the coend.  The universal coaction `δ_V : V ⟶ V ⊗ F` is made of the same
component by the other adjunction, so that each of the two determines the other.

## Main results

* `Published3.Links.UniversalCoaction.isRightDualCoend`: a universal family is a coend.
* `Published3.Links.UniversalCoaction.eq_pairJump_iff`: the jump from the coaction.
* `Published3.Links.UniversalCoaction.eq_app_iff`: the coaction from the jump.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.UniversalCoaction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {c : Canon.CoendCowedge C}

/-- **A universal family is a coend** by its components at the chosen duals. -/
theorem isRightDualCoend (hc : c.IsUniversal) :
    TensorCat.IsRightDualCoend c.pt fun Y => c.ι Y :=
  TensorCat.isRightDualCoend_of_universal (fun _ _ _ _ f => (c.dinatural f).symm) fun Z g hg =>
    hc ⟨Z, g, fun {V W} _ _ f => (hg V W f).symm⟩

/-- The universal coaction is made of the component at any right dual of the object. -/
theorem app_eq (hc : c.IsUniversal) (V x : C) [p : ExactPairing V x] :
    (universalCoaction (isRightDualCoend hc)).app V =
      (λ_ V).inv ≫ η_ V x ▷ V ≫ (α_ V x V).hom ≫ V ◁ c.ιPair V x := by
  let e : x ⟶ Vᘁ := @rightAdjointMate C _ _ V V (RightRigidCategory.rightDual V) ⟨x⟩ (𝟙 V)
  have hη : η_ V x ≫ V ◁ e = η_ V Vᘁ := by
    have := @coevaluation_comp_rightAdjointMate C _ _ V V (RightRigidCategory.rightDual V) ⟨x⟩ (𝟙 V)
    rwa [id_whiskerRight, Category.comp_id] at this
  have hι : c.ιPair V x = e ▷ V ≫ c.ι V := by
    have := @Canon.CoendCowedge.dinatural C _ _ c V V (RightRigidCategory.rightDual V) ⟨x⟩ (𝟙 V)
    rwa [MonoidalCategory.whiskerLeft_id, Category.id_comp] at this
  rw [hι]
  change (λ_ V).inv ≫ η_ V Vᘁ ▷ V ≫ (α_ V Vᘁ V).hom ≫ V ◁ c.ι V = _
  rw [← hη]
  monoidal

/-- The two bends of a component agree on the coevaluation. -/
theorem coevaluation_comp (hc : c.IsUniversal) (V x : C) [ExactPairing V x] :
    η_ V x ≫ V ◁ c.pairJump V x ≫ (α_ V c.pt x).inv =
      η_ V x ≫ (universalCoaction (isRightDualCoend hc)).app V ▷ x := by
  rw [app_eq hc V x, c.pairJump_eq]
  symm
  calc
    η_ V x ≫ ((λ_ V).inv ≫ η_ V x ▷ V ≫ (α_ V x V).hom ≫ V ◁ c.ιPair V x) ▷ x
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ V x ≫ η_ V x ▷ (V ⊗ x)) ⊗≫ V ◁ c.ιPair V x ▷ x ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- **The jump from the coaction**: it is the only morphism which does to the second half of the
coevaluation what the coaction does to the first half. -/
theorem eq_pairJump_iff (hc : c.IsUniversal) {V x : C} [ExactPairing V x] {g : x ⟶ c.pt ⊗ x} :
    g = c.pairJump V x ↔ η_ V x ≫ V ◁ g ≫ (α_ V c.pt x).inv =
      η_ V x ≫ (universalCoaction (isRightDualCoend hc)).app V ▷ x := by
  refine ⟨fun h => h ▸ coevaluation_comp hc V x, fun h => ?_⟩
  rw [← coevaluation_comp hc V x, ← Category.assoc, ← Category.assoc, cancel_mono] at h
  have key : ∀ f : x ⟶ c.pt ⊗ x, f = (ρ_ x).inv ≫ x ◁ (η_ V x ≫ V ◁ f) ≫ (α_ x V _).inv ≫
      ε_ V x ▷ (c.pt ⊗ x) ≫ (λ_ _).hom := fun f => by
    symm
    calc
      _ = 𝟙 _ ⊗≫ x ◁ η_ V x ⊗≫ ((x ⊗ V) ◁ f ≫ ε_ V x ▷ (c.pt ⊗ x)) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (x ◁ η_ V x ⊗≫ ε_ V x ▷ x) ⊗≫ f ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'']; monoidal
  rw [key g, key (c.pairJump V x), h]

/-- **The coaction from the jump.** -/
theorem eq_app_iff (hc : c.IsUniversal) {V x : C} [ExactPairing V x] {f : V ⟶ V ⊗ c.pt} :
    f = (universalCoaction (isRightDualCoend hc)).app V ↔
      η_ V x ≫ f ▷ x = η_ V x ≫ V ◁ c.pairJump V x ≫ (α_ V c.pt x).inv := by
  refine ⟨fun h => h ▸ (coevaluation_comp hc V x).symm, fun h => ?_⟩
  rw [coevaluation_comp hc V x] at h
  have key : ∀ f : V ⟶ V ⊗ c.pt, f = (λ_ V).inv ≫ (η_ V x ≫ f ▷ x) ▷ V ≫ (α_ _ x V).hom ≫
      (V ⊗ c.pt) ◁ ε_ V x ≫ (ρ_ _).hom := fun f => by
    symm
    calc
      _ = 𝟙 _ ⊗≫ η_ V x ▷ V ⊗≫ (f ▷ (x ⊗ V) ≫ (V ⊗ c.pt) ◁ ε_ V x) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (η_ V x ▷ V ⊗≫ V ◁ ε_ V x) ⊗≫ f ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal
  exact (key f).trans ((congrArg (fun t => (λ_ V).inv ≫ t ▷ V ≫ (α_ _ x V).hom ≫
    (V ⊗ c.pt) ◁ ε_ V x ≫ (ρ_ _).hom) h).trans (key _).symm)

end Published3.Links.UniversalCoaction
