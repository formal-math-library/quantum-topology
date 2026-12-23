/-
The steps between normal forms are 2-deformations.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.Standing

/-!
# Soundness of the steps between normal forms

Two normal forms which differ by a step have the same Kirby tangle, up to 2-deformations.

## Main definitions

* `FurtherNotions.KirbyHandles.NormalForm.formHom`: the Kirby tangle of a form between undotted objects.

## Main results

* `FurtherNotions.KirbyHandles.NormalForm.formHom_comp`,
  `FurtherNotions.KirbyHandles.NormalForm.formHom_attach`: the Kirby tangles of composites and of forms
  side by side.
* `FurtherNotions.KirbyHandles.NormalForm.toHom_eq_of_step`: the steps are 2-deformations.
-/

open CategoryTheory MonoidalCategory

namespace FurtherNotions.KirbyHandles

open AdjoinedStates Kirby Kirby.KirbyTangleCat

namespace Undotted

/-- The class of Kirby tangles of an undotted tangle with strands on its left. -/
theorem toKirby_whiskerLeft (Z : Undotted) {X Y : Undotted} (f : X ⟶ Y) :
    toKirby.map (Z ◁ f) = toKirby.obj Z ◁ toKirby.map f :=
  Quotient.inductionOn f fun _ => rfl

/-- The class of Kirby tangles of an undotted tangle with strands on its right. -/
theorem toKirby_whiskerRight {X Y : Undotted} (f : X ⟶ Y) (Z : Undotted) :
    toKirby.map (f ▷ Z) = toKirby.map f ▷ toKirby.obj Z :=
  Quotient.inductionOn f fun _ => rfl

/-- The associators of undotted tangles go to those of Kirby tangles. -/
theorem toKirby_associator (X Y Z : Undotted) : toKirby.map (α_ X Y Z).hom =
    (α_ (toKirby.obj X) (toKirby.obj Y) (toKirby.obj Z)).hom :=
  eqToHom_map toKirby (congrArg PROB.Presented.mk (Nat.add_assoc _ _ _))

/-- The inverse associators of undotted tangles go to those of Kirby tangles. -/
theorem toKirby_associator_inv (X Y Z : Undotted) : toKirby.map (α_ X Y Z).inv =
    (α_ (toKirby.obj X) (toKirby.obj Y) (toKirby.obj Z)).inv :=
  eqToHom_map toKirby (congrArg PROB.Presented.mk (Nat.add_assoc _ _ _).symm)

/-- The left unitors of undotted tangles go to those of Kirby tangles. -/
theorem toKirby_leftUnitor (X : Undotted) :
    toKirby.map (λ_ X).hom = (λ_ (toKirby.obj X)).hom :=
  eqToHom_map toKirby (congrArg PROB.Presented.mk (Nat.zero_add _))

/-- The inverse right unitors of undotted tangles go to those of Kirby tangles. -/
theorem toKirby_rightUnitor_inv (X : Undotted) :
    toKirby.map (ρ_ X).inv = (ρ_ (toKirby.obj X)).inv :=
  rfl

/-- The braidings of undotted tangles go to those of Kirby tangles. -/
theorem toKirby_braiding (X Y : Undotted) :
    toKirby.map (β_ X Y).hom = (β_ (toKirby.obj X) (toKirby.obj Y)).hom :=
  rfl

/-- The inverse braidings of undotted tangles go to those of Kirby tangles. -/
theorem toKirby_braiding_inv (X Y : Undotted) :
    toKirby.map (β_ X Y).inv = (β_ (toKirby.obj X) (toKirby.obj Y)).inv :=
  rfl

/-- Nested minima of undotted tangles go to nested minima of Kirby tangles. -/
theorem toKirby_minima (n : ℕ) : toKirby.map (minima n) = cupAt (KirbyTangleCat.mk n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [minima, cupAt_succ, Functor.map_comp, Functor.map_comp, ih, toKirby_whiskerRight,
      toKirby_whiskerLeft, eqToHom_map]
    rfl

/-- The maximum that joins the innermost pair of ends goes to that of Kirby tangles. -/
theorem toKirby_innerCap (n : ℕ) : toKirby.map (innerCap n) =
    eqToHom (congrArg KirbyTangleCat.mk (show n + 1 + (n + 1) = n + 2 + n by omega)) ≫
      (KirbyTangleCat.mk n ◁ KirbyTangleCat.capOne) ▷ KirbyTangleCat.mk n := by
  rw [innerCap, Functor.map_comp, toKirby_whiskerRight, toKirby_whiskerLeft, eqToHom_map]
  rfl

/-- Nested maxima of undotted tangles go to nested maxima of Kirby tangles. -/
theorem toKirby_maxima (n : ℕ) : toKirby.map (maxima n) = capAt (KirbyTangleCat.mk n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [maxima, capAt_succ, Functor.map_comp, ih, toKirby_innerCap]
    exact Category.assoc _ _ _

/-- The curl of a bundle of undotted strands goes to the full twist of a bundle. -/
theorem toKirby_curl (n : ℕ) :
    toKirby.map (curl n) = bundleTwist true (KirbyTangleCat.mk n) := by
  rw [bundleTwist_eq_curl]
  refine Eq.trans ?_ (@curl_eq _ _ _ (signedBraiding true) (KirbyTangleCat.mk n) _
    (cupAt (KirbyTangleCat.mk n)) (capAt (KirbyTangleCat.mk n))).symm
  rw [curl, curl_eq]
  simp only [Functor.map_comp, toKirby_whiskerLeft, toKirby_whiskerRight, toKirby_associator,
    toKirby_associator_inv, toKirby_minima, toKirby_maxima]
  rfl

/-- The exchange of two neighbours among undotted tangles goes to that among Kirby tangles. -/
theorem toKirby_exchange (B Z X : Undotted) : toKirby.map (exchange B Z X).hom =
    (exchange (toKirby.obj B) (toKirby.obj Z) (toKirby.obj X)).hom := by
  simp only [exchange, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Functor.map_comp,
    toKirby_associator, toKirby_associator_inv, toKirby_whiskerLeft, toKirby_braiding]
  rfl

end Undotted

open Undotted

/-- A morphism beside a new state may be applied before the state appears. -/
theorem comp_whiskerLeft_comp_whiskerRight {C : Type*} [Category* C] [MonoidalCategory C]
    {A W B L : C} (r : A ⟶ W) (f : W ⟶ B) (s : 𝟙_ C ⟶ L) :
    (r ≫ (ρ_ W).inv ≫ W ◁ s) ≫ f ▷ L = (r ≫ f) ≫ (ρ_ B).inv ≫ B ◁ s := by
  rw [Category.assoc, Category.assoc, whisker_exchange]
  simp

/-- A new state on the right of a morphism with an object on its left. -/
theorem whiskerLeft_comp_whiskerLeft {C : Type*} [Category* C] [MonoidalCategory C]
    {Z A B L : C} (f : A ⟶ B) (s : 𝟙_ C ⟶ L) :
    (Z ◁ f ≫ (ρ_ (Z ⊗ B)).inv ≫ (Z ⊗ B) ◁ s) ≫ (α_ Z B L).hom =
      Z ◁ (f ≫ (ρ_ B).inv ≫ B ◁ s) := by
  monoidal

/-- Two new states change places. -/
theorem comp_exchange {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    {A B M N : C} (r : A ⟶ B) (s : 𝟙_ C ⟶ M) (t : 𝟙_ C ⟶ N) :
    ((r ≫ (ρ_ B).inv ≫ B ◁ s) ≫ (ρ_ (B ⊗ M)).inv ≫ (B ⊗ M) ◁ t) ≫ (exchange B M N).hom =
      (r ≫ (ρ_ B).inv ≫ B ◁ t) ≫ (ρ_ (B ⊗ N)).inv ≫ (B ⊗ N) ◁ s := by
  calc _ = r ≫ (ρ_ B).inv ≫ B ◁ (s ≫ (ρ_ M).inv ≫ (M ◁ t ≫ (β_ M N).hom)) ≫ (α_ B N M).inv := by
        simp only [exchange, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
        monoidal
    _ = r ≫ (ρ_ B).inv ≫ B ◁ ((λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ s ≫ t ▷ M) ≫ (α_ B N M).inv := by
        rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
        monoidal
    _ = _ := by
        rw [whisker_exchange]
        monoidal

namespace NormalForm

/-- The Kirby tangle of a form. -/
def formHom {A B : Undotted} (x : Form legs A B) : toKirby.obj A ⟶ toKirby.obj B :=
  rowHom A x.states ≫ toKirby.map x.hom

variable {A B D X : Undotted}

/-- The Kirby tangle of a form without standing handles. -/
theorem formHom_ofHom (f : A ⟶ B) : formHom (Form.ofHom f) = toKirby.map f :=
  Category.id_comp _

/-- The Kirby tangle of a form followed by an undotted tangle. -/
theorem formHom_post (x : Form legs A B) (f : B ⟶ D) :
    formHom (x.post f) = formHom x ≫ toKirby.map f := by
  rw [formHom, Form.post, Functor.map_comp, formHom, Category.assoc]

/-- The Kirby tangle of a form with one more standing handle on its right. -/
theorem formHom_state (x : Form legs A B) (n : ℕ) : formHom (x.state n) =
    formHom x ≫ (ρ_ (toKirby.obj B)).inv ≫ toKirby.obj B ◁ standing (KirbyTangleCat.mk n) :=
  (congrArg (rowHom A (n :: x.states) ≫ ·) (toKirby_whiskerRight x.hom (legs n))).trans
    (comp_whiskerLeft_comp_whiskerRight _ _ _)

/-- The Kirby tangle of a composite of forms is the composite of their Kirby tangles. -/
theorem formHom_comp (x : Form legs A B) (y : Form legs B D) :
    formHom (x.comp y) = formHom x ≫ formHom y := by
  induction y using Form.induction with
  | id => rw [Form.comp_ofHom, formHom_post, formHom_ofHom]
  | state y n ih =>
    rw [Form.comp_state, formHom_state, formHom_state, ih]
    exact Category.assoc _ _ _
  | post y f ih => rw [Form.comp_post, formHom_post, formHom_post, ih, Category.assoc]

/-- The Kirby tangle of a form with the standing handles of a list on its right. -/
theorem formHom_onto (x : Form legs A B) (l : List ℕ) :
    formHom (x.onto l) = formHom x ≫ formHom ⟨l, 𝟙 (withStates legs B l)⟩ := by
  rw [← formHom_comp, Form.comp, Form.post_id]

/-- The Kirby tangle of a form with undotted strands on its left. -/
theorem formHom_whiskerLeft (Z : Undotted) (x : Form legs A B) :
    formHom (x.whiskerLeft Z) = toKirby.obj Z ◁ formHom x := by
  induction x using Form.induction with
  | id => rw [Form.whiskerLeft_ofHom, formHom_ofHom, formHom_ofHom, toKirby_whiskerLeft]
  | state x n ih =>
    rw [Form.whiskerLeft_state, formHom_post, formHom_state, formHom_state, ih, toKirby_associator]
    exact whiskerLeft_comp_whiskerLeft _ _
  | post x f ih =>
    rw [Form.whiskerLeft_post, formHom_post, formHom_post, ih, toKirby_whiskerLeft]
    exact (MonoidalCategory.whiskerLeft_comp _ _ _).symm

/-- The Kirby tangle of a form with another one, which starts from nothing, on its right. -/
theorem formHom_attach (x : Form legs A B) (s : Form legs (𝟙_ Undotted) X) :
    formHom (x.attach s) = formHom x ≫ (ρ_ (toKirby.obj B)).inv ≫ toKirby.obj B ◁ formHom s := by
  rw [Form.attach, formHom_comp, formHom_post, formHom_whiskerLeft, toKirby_rightUnitor_inv]
  exact Category.assoc _ _ _

/-- The Kirby tangle of the form of one standing handle is the standing handle. -/
theorem formHom_feet (n : ℕ) : formHom (feet n) = standing (KirbyTangleCat.mk n) := by
  rw [feet, formHom_post, formHom_state, formHom_ofHom, toKirby_leftUnitor]
  have h (s : 𝟙_ KirbyTangleCat ⟶ KirbyTangleCat.mk n ⊗ KirbyTangleCat.mk n) :
      (𝟙 (𝟙_ KirbyTangleCat) ≫ (ρ_ (𝟙_ KirbyTangleCat)).inv ≫ 𝟙_ KirbyTangleCat ◁ s) ≫
        (λ_ (KirbyTangleCat.mk n ⊗ KirbyTangleCat.mk n)).hom = s := by
    rw [Category.id_comp, Category.assoc, leftUnitor_naturality, unitors_equal,
      Iso.inv_hom_id_assoc]
  exact h _

/-- A move between forms that start from nothing does not change the Kirby tangle. -/
theorem formHom_move {s t : Form legs (𝟙_ Undotted) X} (h : Move X s t) :
    formHom s = formHom t := by
  cases h with
  | @push m n f g h =>
    rw [formHom_post, formHom_post, formHom_feet, formHom_feet, toKirby_whiskerLeft,
      toKirby_whiskerRight]
    have h' := congrArg toKirby.map h
    rw [Functor.map_comp, Functor.map_comp, toKirby_minima, toKirby_minima, toKirby_whiskerLeft,
      toKirby_whiskerRight] at h'
    exact standing_push _ _ h'
  | turn n =>
    rw [formHom_post, formHom_feet, toKirby_whiskerLeft, toKirby_curl]
    exact standing_turn true _
  | passLeft n =>
    rw [formHom_post, formHom_post, formHom_attach, formHom_feet, formHom_ofHom]
    simp only [Functor.map_comp, toKirby_whiskerLeft, toKirby_whiskerRight, toKirby_associator,
      toKirby_associator_inv, toKirby_braiding, toKirby_braiding_inv]
    exact standing_passLeft (toKirby.map Undotted.cupOne) (KirbyTangleCat.mk n)
  | passRight n =>
    rw [formHom_post, formHom_post, formHom_attach, formHom_feet, formHom_ofHom]
    simp only [Functor.map_comp, toKirby_whiskerLeft, toKirby_whiskerRight, toKirby_associator,
      toKirby_associator_inv, toKirby_braiding, toKirby_braiding_inv]
    exact standing_passRight (toKirby.map Undotted.cupOne) (KirbyTangleCat.mk n)
  | erase n =>
    rw [formHom_post, formHom_feet, formHom_ofHom, toKirby_innerCap, toKirby_minima]
    have h : KirbyTangleCat.mk n ⊗ strand = strand ⊗ KirbyTangleCat.mk n :=
      congrArg KirbyTangleCat.mk (Nat.add_comm n 1)
    refine Eq.trans ?_ (standing_erase (KirbyTangleCat.mk n) h)
    exact congrArg (standing (KirbyTangleCat.mk n ⊗ strand) ≫ ·)
      (innerCap_eq (KirbyTangleCat.mk n) h _)
  | slideOff m n =>
    rw [formHom_post, formHom_post, formHom_attach, formHom_attach, formHom_feet, formHom_feet,
      formHom_feet]
    simp only [Functor.map_comp, toKirby_whiskerLeft, toKirby_whiskerRight, toKirby_associator,
      toKirby_associator_inv, toKirby_braiding, toKirby_leftUnitor, toKirby_maxima, eqToHom_map]
    exact standing_slideOff (KirbyTangleCat.mk n) (KirbyTangleCat.mk m)
      (congrArg KirbyTangleCat.mk (Nat.add_comm n m))

/-- **The steps are 2-deformations.** -/
theorem toHom_eq_of_step {a b : ℕ} {x y : NormalForm a b} (h : Step x y) : x.toHom = y.toHom := by
  change formHom x = formHom y
  cases h with
  | exchange l l' m n T =>
    rw [formHom_post, formHom_post, formHom_onto, formHom_onto, formHom_post, formHom_state,
      formHom_state, formHom_state, formHom_state]
    rw [toKirby_exchange]
    exact congrArg (· ≫ toKirby.map T) (congrArg (· ≫ _) (comp_exchange _ _ _))
  | move l h T => rw [formHom_post, formHom_post, formHom_attach, formHom_attach, formHom_move h]

end NormalForm

end FurtherNotions.KirbyHandles
