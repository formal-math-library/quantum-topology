import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Sites.IsSheafFor

/-!
# Extension of sections of injective presheaves

An injective presheaf of modules is flabby: a natural family of sections on a sieve extends to a
section on the whole object.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_map_eq_of_injective`: the extension of a family.
* `FurtherNotions.WebsterWilliamson.exists_map_eq_and_forall_of_injective`: the extension of a section
  from a subobject, with a condition on its support.
-/

open CategoryTheory Opposite

noncomputable section

namespace FurtherNotions.WebsterWilliamson

universe v u

variable {C : Type u} [Category.{v} C] {R : Type v} [Ring R] {I : Cᵒᵖ ⥤ ModuleCat.{v} R}
  [Injective I] {X : C}

/-- A natural family of sections of an injective presheaf of modules on a sieve extends. -/
theorem exists_map_eq_of_injective {T : Sieve X} (x : T.functor ⟶ I ⋙ forget _) :
    ∃ t : I.obj (op X), ∀ (E : C) (e : E ⟶ X) (he : T e),
      I.map e.op t = x.app (op E) ⟨e, he⟩ := by
  let adj := (ModuleCat.adj R).whiskerRight Cᵒᵖ
  let u := ((Functor.whiskeringRight Cᵒᵖ _ _).obj (ModuleCat.free R)).map T.functorInclusion
  have hu (E : Cᵒᵖ) : Mono (u.app E) := (ModuleCat.mono_iff_injective _).2
    (Finsupp.mapDomain_injective fun _ _ h ↦ Subtype.ext h)
  have : Mono u := NatTrans.mono_of_mono_app u
  let r := Injective.factorThru ((adj.homEquiv _ _).symm x) u
  let r' := adj.homEquiv _ _ r
  have hr : T.functorInclusion ≫ r' = x := by
    rw [← adj.homEquiv_naturality_left, Injective.comp_factorThru, Equiv.apply_symm_apply]
  refine ⟨r'.app (op X) (𝟙 X), fun E e he ↦ ?_⟩
  rw [← hr]
  exact (NatTrans.naturality_apply r' e.op (𝟙 X)).symm.trans
    (congrArg (r'.app (op E)) (Category.comp_id e))

/-- A section of an injective presheaf of modules on a subobject `Y` of `X` extends to a section on
`X` that vanishes on a sieve, if it vanishes where it should. -/
theorem exists_map_eq_and_forall_of_injective {Y : C} (f : Y ⟶ X) [Mono f] (T : Sieve X)
    (s : I.obj (op Y)) (hs : ∀ ⦃E : C⦄ (a : E ⟶ Y), T (a ≫ f) → I.map a.op s = 0) :
    ∃ t : I.obj (op X), I.map f.op t = s ∧ ∀ ⦃E : C⦄ (e : E ⟶ X), T e → I.map e.op t = 0 := by
  classical
  let T' : Sieve X := T ⊔ Sieve.generate (Presieve.singleton f)
  let x (E : C) (e : E ⟶ X) : I.obj (op E) :=
    if h : ∃ a : E ⟶ Y, a ≫ f = e then I.map h.choose.op s else 0
  have hx {E : C} (a : E ⟶ Y) : x E (a ≫ f) = I.map a.op s := by
    have h : ∃ b : E ⟶ Y, b ≫ f = a ≫ f := ⟨a, rfl⟩
    rw [show x E (a ≫ f) = I.map h.choose.op s from dif_pos h, (cancel_mono f).1 h.choose_spec]
  have hx' {E : C} (e : E ⟶ X) (he : T e) : x E e = 0 := by
    by_cases h : ∃ a : E ⟶ Y, a ≫ f = e
    · obtain ⟨a, rfl⟩ := h
      rw [hx, hs a he]
    · exact dif_neg h
  have hxn {E E' : C} (g : E' ⟶ E) (e : E ⟶ X) (he : T' e) : x E' (g ≫ e) = I.map g.op (x E e) := by
    rcases he with he | ⟨_, a, _, ⟨⟩, rfl⟩
    · rw [hx' e he, hx' _ (T.downward_closed he g), map_zero]
    · rw [← Category.assoc, hx, hx, ← ConcreteCategory.comp_apply, ← I.map_comp, op_comp]
  obtain ⟨t, ht⟩ := exists_map_eq_of_injective (I := I) (T := T')
    { app E := TypeCat.ofHom fun e : T'.functor.obj E ↦ x E.unop e.1
      naturality E E' g := ConcreteCategory.hom_ext _ _ fun e : T'.functor.obj E ↦
        hxn g.unop e.1 e.2 }
  have hf : T' f := .inr ⟨Y, 𝟙 Y, f, ⟨⟩, Category.id_comp f⟩
  refine ⟨t, (ht Y f hf).trans ?_, fun E e he ↦ (ht E e (.inl he)).trans (hx' e he)⟩
  have h := hx (𝟙 Y)
  rw [Category.id_comp, op_id, I.map_id] at h
  exact h

end FurtherNotions.WebsterWilliamson
