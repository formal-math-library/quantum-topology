import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Basic
import Mathlib.CategoryTheory.ConnectedComponents

/-!
# The linear 2-category of coherent sections

## Main definitions

* `TwoDiagram.sections`: the linear 2-category of coherent sections of a diagram over a category
  with finitely many connected components.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

section Equivalence

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b}

/-- Composition with an equivalence on the left is an equivalence of categories. -/
theorem isEquivalence_precomp (h : Bicategory.IsEquivalence f) (c : B) :
    (precomp c f).IsEquivalence := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := h
  exact ((Equivalence.mkOfAdjointifyCounit η ε).precompEquivalence c).isEquivalence_functor

/-- Composition with an equivalence on the right is an equivalence of categories. -/
theorem isEquivalence_postcomp (h : Bicategory.IsEquivalence f) (c : B) :
    (postcomp c f).IsEquivalence := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := h
  exact ((Equivalence.mkOfAdjointifyCounit η ε).postcompEquivalence c).isEquivalence_functor

/-- Whiskering by an equivalence on the left is injective. -/
theorem whiskerLeft_injective (h : Bicategory.IsEquivalence f) {c : B} {g g' : b ⟶ c} :
    Function.Injective fun η : g ⟶ g' => f ◁ η :=
  have := isEquivalence_precomp h c
  (precomp c f).map_injective

/-- Whiskering by an equivalence on the right is injective. -/
theorem whiskerRight_injective (h : Bicategory.IsEquivalence f) {c : B} {g g' : c ⟶ a} :
    Function.Injective fun η : g ⟶ g' => η ▷ f :=
  have := isEquivalence_postcomp h c
  (postcomp c f).map_injective

end Equivalence

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] {D : TwoDiagram.{w, u} k P}

namespace TwoDiagram.Section

variable {x y : D.Section} {f g : x ⟶ y}

theorem app_eq_zero_iff (η : f ⟶ g) {p q : P} (u : p ⟶ q) : η.app p = 0 ↔ η.app q = 0 := by
  have h := η.naturality u
  constructor
  · intro e
    rw [e, act₂_zero, zero_whiskerRight, Limits.zero_comp, ← Limits.comp_zero, cancel_epi,
      ← whiskerLeft_zero] at h
    exact whiskerLeft_injective (x.isEquivalence u) h.symm
  · intro e
    rw [e, whiskerLeft_zero, Limits.comp_zero, ← Limits.zero_comp, cancel_mono,
      ← zero_whiskerRight, ← act₂_zero] at h
    exact D.act₂_injective u (whiskerRight_injective (y.isEquivalence u) h)

theorem app_eq_zero_of_zigzag (η : f ⟶ g) {p q : P} (h : Zigzag p q) (hp : η.app p = 0) :
    η.app q = 0 := by
  induction h with
  | refl => exact hp
  | tail _ h ih =>
    obtain ⟨⟨u⟩⟩ | ⟨⟨u⟩⟩ := h
    · exact (app_eq_zero_iff η u).1 ih
    · exact (app_eq_zero_iff η u).2 ih

variable (k) in
/-- The value of a 2-morphism at an object. -/
def appLinear (p : P) : (f ⟶ g) →ₗ[k] (f.app p ⟶ g.app p) where
  toFun η := η.app p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finiteDimensional_hom [Finite (ConnectedComponents P)] (f g : x ⟶ y) :
    FiniteDimensional k (f ⟶ g) := by
  have (c : ConnectedComponents P) : Module.Finite k (f.app c.out ⟶ g.app c.out) :=
    (LocallyLinear.homFinite (k := k) _ _).finiteDimensional_hom _ _
  have := Module.Finite.pi (R := k) (M := fun c : ConnectedComponents P =>
    (f.app c.out ⟶ g.app c.out))
  refine FiniteDimensional.of_injective
    (LinearMap.pi fun c : ConnectedComponents P => appLinear k (f := f) (g := g) c.out)
    ((injective_iff_map_eq_zero _).2 fun η h => hom₂_ext fun p => ?_)
  exact app_eq_zero_of_zigzag η (Quotient.exact (Quotient.out_eq (Quotient.mk (Zigzag.setoid P) p)))
    (congrFun h (Quotient.mk (Zigzag.setoid P) p))

instance [Finite (ConnectedComponents P)] : LocallyLinear k D.Section where
  homFinite _ _ := ⟨finiteDimensional_hom⟩
  whiskerLeft_add _ _ _ _ _ := hom₂_ext fun _ => LocallyLinear.whiskerLeft_add (k := k) _ _ _
  whiskerLeft_smul _ _ _ _ _ := hom₂_ext fun _ => LocallyLinear.whiskerLeft_smul _ _ _
  add_whiskerRight _ _ _ := hom₂_ext fun _ => LocallyLinear.add_whiskerRight (k := k) _ _ _
  smul_whiskerRight _ _ _ := hom₂_ext fun _ => LocallyLinear.smul_whiskerRight _ _ _

end TwoDiagram.Section

variable (D) in
/-- The linear 2-category of coherent sections. -/
def TwoDiagram.sections [Finite (ConnectedComponents P)] : LinearTwoCat.{w, u} k where
  Obj := D.Section

end FurtherProofs.CoherentSections
