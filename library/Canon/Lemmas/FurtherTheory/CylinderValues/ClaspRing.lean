/-
Circles between clasps are twisted circles round two strands.
-/
import Canon.Lemmas.FurtherTheory.CylinderValues.ClaspAlgebra
import Canon.Lemmas.FiniteTypeFoundations.QTangle.TwistedCircle

/-!
# Removing the circles of a chain of clasps

In a chain of two clasps and a kinked clasp the two middle arcs close up to circles.  The circle
next to the kink is a circle twisted once together with the two strands that it encircles.  When it
is removed, the other circle is of this kind too, and what remains is a kinked clasp.

## Main definitions

* `FurtherTheory.CylinderValues.ShedsRing`: a twisted circle round some strands is removed.
* `FurtherTheory.CylinderValues.hook`, `FurtherTheory.CylinderValues.mirrorHook`,
  `FurtherTheory.CylinderValues.kinkedHook`: the clasps.

## Main results

* `FurtherTheory.CylinderValues.shedsRing_mirrorHook`,
  `FurtherTheory.CylinderValues.shedsRing_hook`.
-/

open CategoryTheory MonoidalCategory Pivotal TangleB TangleB.RibbonCat

noncomputable section

namespace FurtherTheory.CylinderValues

/-- The twist of an object of the presented ribbon category. -/
def twistIso (w : RibbonCat) : w ≅ w := asIso (twistApp w)

/-- The twist of a product. -/
theorem twistIso_tensor_hom (u v : RibbonCat) : (twistIso (u ⊗ v)).hom =
    monodromy u v ≫ ((twistIso u).hom ⊗ₘ (twistIso v).hom) :=
  twistApp_tensor u v

/-- The inverse of the twist of a product. -/
theorem twistIso_tensor_inv (u v : RibbonCat) : (twistIso (u ⊗ v)).inv =
    ((β_ v u).inv ≫ (β_ u v).inv) ≫ ((twistIso u).inv ⊗ₘ (twistIso v).inv) := by
  rw [← cancel_epi (twistIso (u ⊗ v)).hom, Iso.hom_inv_id, twistIso_tensor_hom]
  have h : monodromy u v ≫ ((twistIso u).hom ⊗ₘ (twistIso v).hom) =
      ((twistIso u).hom ⊗ₘ (twistIso v).hom) ≫ monodromy u v := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, monodromy_naturality_right,
      ← Category.assoc, ← monodromy_naturality_left, Category.assoc]
  rw [h]
  simp [monodromy]

/-- A circle that encircles `w`, with a twist, is the circle twisted once together with `w`, up to
the twist of `w`. -/
theorem linkedCircle_monodromy (w : List Bool) :
    linkedCircle (cup false) (monodromy (ofList w) (pt false))
      ((twistIso (pt false)).hom ▷ pt true ≫ cap' false) =
      twistedCircle 1 w ≫ (twistIso (ofList w)).inv := by
  have h : twistedCircle 1 w = linkedCircle (R := pt false) (R' := pt true) (cup false)
      (twistIso (ofList w ⊗ pt false)).hom (cap' false) := by
    rw [twistedCircle, zpow_one]
    rfl
  rw [h, twistIso_tensor_hom, linkedCircle_comp_tensorHom, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- A circle that encircles `w` the other way, with an inverse twist, is the circle twisted once
negatively together with `w`, up to the twist of `w`. -/
theorem linkedCircle_monodromy_inv (w : List Bool) :
    linkedCircle (cup false) ((β_ (pt false) (ofList w)).inv ≫ (β_ (ofList w) (pt false)).inv)
      ((twistIso (pt false)).inv ▷ pt true ≫ cap' false) =
      twistedCircle (-1) w ≫ (twistIso (ofList w)).hom := by
  have h : twistedCircle (-1) w = linkedCircle (R := pt false) (R' := pt true) (cup false)
      (twistIso (ofList w ⊗ pt false)).inv (cap' false) := by
    rw [twistedCircle, zpow_neg_one]
    rfl
  rw [h, twistIso_tensor_inv, linkedCircle_comp_tensorHom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The morphism `f` becomes `f'` when a circle that is twisted `ε` times together with some
strands is removed. -/
def ShedsRing (ε : ℤ) {v t : RibbonCat} (f f' : v ⟶ t) : Prop :=
  ∃ (w p : List Bool) (L : v ⟶ ofList w ⊗ ofList p) (U : ofList w ⊗ ofList p ⟶ t),
    f = L ≫ twistedCircle ε w ▷ ofList p ≫ U ∧ f' = L ≫ U

/-- A further factor below. -/
theorem ShedsRing.precomp {ε : ℤ} {u v t : RibbonCat} {f f' : v ⟶ t}
    (h : ShedsRing ε f f') (g : u ⟶ v) : ShedsRing ε (g ≫ f) (g ≫ f') := by
  obtain ⟨w, p, L, U, rfl, rfl⟩ := h
  exact ⟨w, p, g ≫ L, U, (Category.assoc _ _ _).symm, (Category.assoc _ _ _).symm⟩

/-- A clasp with an endomorphism of its inner legs. -/
theorem linkedArcs_eq_conj {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {A A' P P' : C} (η : 𝟙_ C ⟶ A ⊗ A') (T m : A' ⊗ P ⟶ A' ⊗ P) (e : P ⊗ P' ⟶ 𝟙_ C) :
    linkedArcs η (T ≫ m) e = (𝟙 (P ⊗ P') ⊗≫ η ▷ (P ⊗ P') ⊗≫
      (β_ A (A' ⊗ P)).hom ▷ P' ⊗≫ 𝟙 ((A' ⊗ P) ⊗ (A ⊗ P'))) ≫ T ▷ (A ⊗ P') ≫
      (𝟙 ((A' ⊗ P) ⊗ (A ⊗ P')) ⊗≫ (β_ A (A' ⊗ P)).inv ▷ P' ⊗≫ A ◁ m ▷ P' ⊗≫
      (A ⊗ A') ◁ e ⊗≫ 𝟙 (A ⊗ A')) := by
  have h : A ◁ T = (β_ A (A' ⊗ P)).hom ≫ T ▷ A ≫ (β_ A (A' ⊗ P)).inv := by
    rw [← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]
  unfold linkedArcs
  calc
    _ = 𝟙 _ ⊗≫ η ▷ (P ⊗ P') ⊗≫ (A ◁ T) ▷ P' ⊗≫ A ◁ m ▷ P' ⊗≫ (A ⊗ A') ◁ e ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [h]; monoidal

/-- A clasp with a twisted circle round its inner legs. -/
theorem shedsRing_linkedArcs (ε : ℤ) (a a' p p' : List Bool)
    (η : 𝟙_ RibbonCat ⟶ ofList a ⊗ ofList a') (m : ofList a' ⊗ ofList p ⟶ ofList a' ⊗ ofList p)
    (e : ofList p ⊗ ofList p' ⟶ 𝟙_ RibbonCat) :
    ShedsRing ε
      (linkedArcs η ((show ofList a' ⊗ ofList p ⟶ ofList a' ⊗ ofList p from
        twistedCircle ε (a' ++ p)) ≫ m) e) (linkedArcs η m e) := by
  refine ⟨a' ++ p, a ++ p', _, _, linkedArcs_eq_conj η _ m e, ?_⟩
  have h := linkedArcs_eq_conj η (𝟙 _) m e
  rw [Category.id_comp, id_whiskerRight, Category.id_comp] at h
  exact h

/-- The arc of a new cup linked with the arc of a cap by two inverse crossings. -/
def hook (s t : Bool) : pt t ⊗ pt (!t) ⟶ pt s ⊗ pt (!s) :=
  linkedArcs (cup s) ((β_ (pt t) (pt (!s))).inv ≫ (β_ (pt (!s)) (pt t)).inv) (cap' t)

/-- The arc of a new cup linked with the arc of a cap by two crossings. -/
def mirrorHook (s t : Bool) : pt t ⊗ pt (!t) ⟶ pt s ⊗ pt (!s) :=
  linkedArcs (cup s) (monodromy (pt (!s)) (pt t)) (cap' t)

/-- A hook whose lower arc has a kink at its cap. -/
def kinkedHook (s t : Bool) : pt t ⊗ pt (!t) ⟶ pt s ⊗ pt (!s) :=
  linkedArcs (cup s) ((β_ (pt t) (pt (!s))).inv ≫ (β_ (pt (!s)) (pt t)).inv)
    ((β_ (pt t) (pt (!t))).hom ≫ cap t)

/-- A kink at a cap is an inverse twist. -/
theorem braiding_comp_cap (s : Bool) : (β_ (pt s) (pt (!s))).hom ≫ cap s =
    (twistIso (pt s)).inv ▷ pt (!s) ≫ cap' s := by
  have h : twistIso (pt s) = twistPt s := Iso.ext (twistApp_pt s)
  rw [cap'_eq, h, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- **The circle next to the kink** is removed and leaves a clasp whose inner legs are twisted
together. -/
theorem shedsRing_mirrorHook : ShedsRing (-1) (mirrorHook false false ≫ kinkedHook true false)
    (linkedArcs (cup true) (twistIso (pt false ⊗ pt false)).hom (cap' false)) := by
  have e : mirrorHook false false ≫ kinkedHook true false =
      linkedArcs (cup true) (twistedCircle (-1) [false, false] ≫
        (twistIso (pt false ⊗ pt false)).hom) (cap' false) := by
    refine (linkedArcs_comp_linkedArcs _ _ _ _ _ _).trans
      (congrArg (fun m => linkedArcs (cup true) m (cap' false)) ?_)
    rw [braiding_comp_cap]
    exact (circleBetween_monodromy_inv (X := pt false) (Y := pt false) (R := pt false)
      (R' := pt true) _ _).trans (linkedCircle_monodromy_inv [false, false])
  rw [e]
  exact shedsRing_linkedArcs (-1) [true] [false] [false] [true] _ _ _

/-- **The other circle** is removed and leaves a kinked clasp. -/
theorem shedsRing_hook : ShedsRing 1
    (hook false true ≫ linkedArcs (cup true) (twistIso (pt false ⊗ pt false)).hom (cap' false))
    (kinkedHook true true) := by
  have e : hook false true ≫
      linkedArcs (cup true) (twistIso (pt false ⊗ pt false)).hom (cap' false) =
      linkedArcs (cup true) (twistedCircle 1 [false, true] ≫ (twistIso (pt false ⊗ pt true)).inv ≫
        (twistIso (pt false)).hom ▷ pt true) (cap' true) := by
    rw [twistIso_tensor_hom]
    refine (linkedArcs_comp_linkedArcs _ _ _ _ _ _).trans
      (congrArg (fun m => linkedArcs (cup true) m (cap' true)) ?_)
    refine (circleBetween_comp_tensorHom _ _ _ _ _ _).trans (Eq.trans
      (congrArg (· ≫ (twistIso (pt false)).hom ▷ pt true) ?_) (Category.assoc _ _ _))
    exact (circleBetween_monodromy (X := pt false) (Y := pt true) (R := pt false) (R' := pt true)
      _ _).trans (linkedCircle_monodromy [false, true])
  have e' : kinkedHook true true = linkedArcs (cup true)
      ((twistIso (pt false ⊗ pt true)).inv ≫ (twistIso (pt false)).hom ▷ pt true) (cap' true) := by
    have h3 : ((twistIso (pt false)).inv ⊗ₘ (twistIso (pt true)).inv) ≫
        (twistIso (pt false)).hom ▷ pt true = pt false ◁ (twistIso (pt true)).inv := by
      rw [MonoidalCategory.tensorHom_def', Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id,
        id_whiskerRight, Category.comp_id]
    rw [twistIso_tensor_inv, Category.assoc, h3, kinkedHook, braiding_comp_cap]
    exact (linkedArcs_comp_whiskerLeft _ _ _ _).symm
  rw [e, e']
  exact shedsRing_linkedArcs 1 [true] [false] [true] [false] _ _ _

end FurtherTheory.CylinderValues

end
