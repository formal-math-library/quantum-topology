/-
The category of relative 2-handlebodies up to 2-equivalence, and its equivalence with Kirby tangles.
-/
import Canon.Kirby.HandlebodyCategory
import Canon.Lemmas.FurtherNotions.KirbyStack.Moves
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Cylinder

/-!
# The category of relative 2-handlebodies

Relative 2-handlebodies up to 2-equivalence are composed by stacking, and the classes of the
cylinders are the identities.  Suppose that every relative 2-handlebody has a value among the
classes of Kirby tangles, that the values of two handlebodies are equal exactly when these are
2-equivalent, that a stack has the composite value, that the cylinders have the identity diagrams
for values, and that the values are the classes fixed by the identity diagrams.  Then the classes
form a category, and the value is an equivalence of it with `Kirby.HandlebodyCat`.

## Main definitions

* `FurtherNotions.RelativeHandlebody.HandlebodyClass s t`: relative 2-handlebodies built on `M_{s,t}`
  up to 2-equivalence.
* `FurtherNotions.RelativeHandlebody.IsKirbyValue`: the properties of the value.
* `FurtherNotions.RelativeHandlebody.IsKirbyValue.category`: the category of classes.
* `FurtherNotions.RelativeHandlebody.IsKirbyValue.functor`: the value as a functor.

## Main results

* `FurtherNotions.RelativeHandlebody.IsKirbyValue.isEquivalence_functor`: this functor is an
  equivalence of categories.
* `FurtherNotions.RelativeHandlebody.IsKirbyValue.exists_presentation`: the same in words that do not
  need the category of classes.
-/

open CategoryTheory Kirby

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- Relative 2-handlebodies built on `M_{s,t}` up to 2-equivalence. -/
def HandlebodyClass (s t : ℕ) : Type :=
  Quot (Handlebody.TwoEquivalent (s := s) (t := t))

namespace HandlebodyClass

variable {s t u v : ℕ}

/-- The class of a relative 2-handlebody. -/
def mk (W : Handlebody s t) : HandlebodyClass s t :=
  Quot.mk _ W

/-- Two relative 2-handlebodies have one class exactly when they are 2-equivalent. -/
theorem mk_eq_mk_iff {W W' : Handlebody s t} : mk W = mk W' ↔ W.TwoEquivalent W' :=
  ⟨fun h => (Relation.EqvGen.is_equivalence _).eqvGen_iff.1 (Quot.eqvGen_exact h),
    fun h => Quot.sound h⟩

/-- Classes are composed by stacking. -/
def comp (f : HandlebodyClass s t) (g : HandlebodyClass t u) : HandlebodyClass s u :=
  Quot.map₂ Handlebody.stack (fun _ _ _ h => .stack (.refl _) h) (fun _ _ _ h => .stack h (.refl _))
    f g

/-- The composite of two classes is the class of the stack. -/
theorem comp_mk (W : Handlebody s t) (W' : Handlebody t u) :
    (mk W).comp (mk W') = mk (W.stack W') :=
  rfl

end HandlebodyClass

/-- `value` presents relative 2-handlebodies by Kirby tangles: it tells exactly the 2-equivalence
classes apart, it takes stacks to composites and cylinders to identity diagrams, and its values are
the classes fixed by the identity diagrams. -/
structure IsKirbyValue
    (value : ∀ {s t : ℕ}, Handlebody s t → (KirbyTangleCat.mk (2 * s) ⟶ ⟨2 * t⟩)) : Prop where
  eq_iff : ∀ {s t : ℕ} (W W' : Handlebody s t), value W = value W' ↔ W.TwoEquivalent W'
  stack : ∀ {s t u : ℕ} (W : Handlebody s t) (W' : Handlebody t u),
    value (W.stack W') = value W ≫ value W'
  cylinder : ∀ s : ℕ, value (Handlebody.cylinder s) = idClass s
  fixed : ∀ {s t : ℕ} (W : Handlebody s t), idClass s ≫ value W ≫ idClass t = value W
  exists_eq : ∀ {s t : ℕ} (f : KirbyTangleCat.mk (2 * s) ⟶ ⟨2 * t⟩),
    idClass s ≫ f ≫ idClass t = f → ∃ W : Handlebody s t, value W = f

/-- The objects of the category of relative 2-handlebodies: the handlebodies `M_s` of dimension
three, given by their genus. -/
structure Genus where
  /-- The number of handles. -/
  handles : ℕ

namespace IsKirbyValue

variable {value : ∀ {s t : ℕ}, Handlebody s t → (KirbyTangleCat.mk (2 * s) ⟶ ⟨2 * t⟩)}
  (h : IsKirbyValue value)

/-- The value of a class. -/
def classValue {s t : ℕ} (f : HandlebodyClass s t) : KirbyTangleCat.mk (2 * s) ⟶ ⟨2 * t⟩ :=
  Quot.lift value (fun W W' h' => (h.eq_iff W W').2 h') f

include h in
/-- A class is determined by its value. -/
theorem injective_classValue {s t : ℕ} :
    Function.Injective (h.classValue : HandlebodyClass s t → _) := by
  rintro ⟨W⟩ ⟨W'⟩ e
  exact Quot.sound ((h.eq_iff W W').1 e)

/-- The value of a composite is the composite of the values. -/
theorem classValue_comp {s t u : ℕ} (f : HandlebodyClass s t) (g : HandlebodyClass t u) :
    h.classValue (f.comp g) = h.classValue f ≫ h.classValue g := by
  obtain ⟨W⟩ := f
  obtain ⟨W'⟩ := g
  exact h.stack W W'

/-- The value of a class is fixed by the identity diagrams below and above. -/
theorem classValue_fixed {s t : ℕ} (f : HandlebodyClass s t) :
    idClass s ≫ h.classValue f ≫ idClass t = h.classValue f := by
  obtain ⟨W⟩ := f
  exact h.fixed W

/-- **The category of relative 2-handlebodies up to 2-equivalence**, composed by stacking, with the
cylinders as identities. -/
@[reducible] def category : Category Genus where
  Hom s t := HandlebodyClass s.handles t.handles
  id s := .mk (.cylinder s.handles)
  comp f g := f.comp g
  id_comp {s t} f := h.injective_classValue (by
    rw [h.classValue_comp]
    change value (Handlebody.cylinder s.handles) ≫ _ = _
    rw [h.cylinder, ← h.classValue_fixed f, ← Category.assoc, idClass_comp_idClass])
  comp_id {s t} f := h.injective_classValue (by
    rw [h.classValue_comp]
    change _ ≫ value (Handlebody.cylinder t.handles) = _
    rw [h.cylinder, ← h.classValue_fixed f, Category.assoc, Category.assoc, idClass_comp_idClass])
  assoc f g k := h.injective_classValue (by
    simp only [h.classValue_comp, Category.assoc])

/-- The value as a functor to the category of admissible Kirby tangles. -/
def functor :
    letI := h.category
    Genus ⥤ HandlebodyCat :=
  letI := h.category
  { obj := fun s => .mk s.handles
    map := fun f => HandlebodyCat.ofTangle (h.classValue f) (h.classValue_fixed f)
    map_id := fun s => HandlebodyCat.hom_ext (h.cylinder s.handles)
    map_comp := fun f g => HandlebodyCat.hom_ext (h.classValue_comp f g) }

/-- The Kirby tangle of the image of a relative 2-handlebody is its value. -/
theorem tangle_functor_map {s t : ℕ} (W : Handlebody s t) :
    letI := h.category
    HandlebodyCat.tangle (h.functor.map (X := ⟨s⟩) (Y := ⟨t⟩) (HandlebodyClass.mk W)) = value W :=
  rfl

/-- **Relative 2-handlebodies and admissible Kirby tangles form equivalent categories.** -/
theorem isEquivalence_functor :
    letI := h.category
    h.functor.IsEquivalence := by
  let C := h.category
  exact
    { faithful := ⟨fun e => h.injective_classValue (congrArg HandlebodyCat.tangle e)⟩
      full := ⟨fun {s t} f => by
        obtain ⟨W, hW⟩ := h.exists_eq (HandlebodyCat.tangle f) (by
          rw [HandlebodyCat.tangle_comp_idClass, HandlebodyCat.idClass_comp_tangle])
        exact ⟨HandlebodyClass.mk W, HandlebodyCat.hom_ext hW⟩⟩
      essSurj := ⟨fun X => ⟨⟨X.genus⟩, ⟨Iso.refl _⟩⟩⟩ }

include h in
/-- **Admissible Kirby tangles are relative 2-handlebodies up to 2-equivalence**, composed by
stacking: every morphism of `Kirby.HandlebodyCat` is the value of a relative 2-handlebody, which is
unique up to 2-equivalence, a composite is the value of a stack, and an identity that of a cylinder.
-/
theorem exists_presentation :
    ∃ F : ∀ {s t : ℕ}, Handlebody s t → (HandlebodyCat.mk s ⟶ HandlebodyCat.mk t),
      (∀ {s t : ℕ} (W W' : Handlebody s t), F W = F W' ↔ W.TwoEquivalent W') ∧
      (∀ {s t : ℕ} (f : HandlebodyCat.mk s ⟶ HandlebodyCat.mk t), ∃ W, F W = f) ∧
      (∀ {s t u : ℕ} (W : Handlebody s t) (W' : Handlebody t u), F (W.stack W') = F W ≫ F W') ∧
      ∀ s : ℕ, F (Handlebody.cylinder s) = 𝟙 _ := by
  refine ⟨fun W => HandlebodyCat.ofTangle (value W) (h.fixed W), fun W W' => ?_, fun f => ?_,
    fun W W' => HandlebodyCat.hom_ext (h.stack W W'), fun s => HandlebodyCat.hom_ext (h.cylinder s)⟩
  · exact ⟨fun e => (h.eq_iff W W').1 (congrArg HandlebodyCat.tangle e),
      fun e => HandlebodyCat.hom_ext ((h.eq_iff W W').2 e)⟩
  · obtain ⟨W, hW⟩ := h.exists_eq (HandlebodyCat.tangle f) (by
      rw [HandlebodyCat.tangle_comp_idClass, HandlebodyCat.idClass_comp_tangle])
    exact ⟨W, HandlebodyCat.hom_ext hW⟩

end IsKirbyValue

end FurtherNotions.RelativeHandlebody

end
