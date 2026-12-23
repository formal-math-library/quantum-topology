import Canon.Lemmas.TensorCat.FreeMod.Boson
import Canon.Lemmas.TensorCat.RightModBridge.FreeNatural
import Canon.Published2.FreeModule.Boson

/-!
# The free module on a boson

In the proofs a morphism between free modules over an algebra `A` is given by its values on the
generators: the category `TensorCat.FreeMod A` has the morphisms `V ⟶ W ⊗ A` as morphisms from `V`
to `W`. It is the category of the official free right modules. The isomorphism of the free module on
a boson `X` with that on the unit object is the official one.

## Main definitions and results

* `Published2.Links.FreeModule.toModules`: the functor to right modules, fully faithful by
  `Published2.Links.FreeModule.fullyFaithfulToModules`.
* `Published2.Links.FreeModule.mapIso_freeIso`: the isomorphisms agree.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj TensorCat

namespace Published2.Links.FreeModule

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The functor from free modules, with morphisms given on generators, to right modules. -/
def toModules (A : C) [MonObj A] : FreeMod A ⥤ RightMod A where
  obj V := (Published2.FreeModule.free A).obj V.obj
  map {_ W} f := RightMod.freeDesc (RightMod.free A W.obj) f.hom
  map_id V := RightMod.free_hom_ext <|
    (RightMod.unit_whiskerRight_act (RightMod.free A V.obj) _).trans (Category.comp_id _).symm
  map_comp {_ W U} f g := RightMod.free_hom_ext <|
    (RightMod.unit_whiskerRight_act (RightMod.free A U.obj) _).trans <|
      (congrArg (· ≫ (RightMod.freeDesc (RightMod.free A U.obj) g.hom).1)
        (RightMod.unit_whiskerRight_act (RightMod.free A W.obj) f.hom).symm).trans
          (Category.assoc _ _ _)

/-- Every morphism of free right modules is given by its value on the generators, and by one value
only. -/
def fullyFaithfulToModules (A : C) [MonObj A] : (toModules A).FullyFaithful where
  preimage {V _} φ := ⟨FreeMod.unit A V.obj ≫ φ.1⟩
  map_preimage {_ W} _ :=
    RightMod.free_hom_ext (RightMod.unit_whiskerRight_act (RightMod.free A W.obj) _)
  preimage_map {_ W} f :=
    FreeMod.hom_ext (RightMod.unit_whiskerRight_act (RightMod.free A W.obj) f.hom)

variable [Preadditive C] {A : C} [MonObj A] {X : C} {r : X ⟶ A} {p : A ⟶ 𝟙_ C} {q : A ⟶ X}
  {ε : X ⊗ X ≅ 𝟙_ C}

/-- The boson is a subobject of the algebra. -/
theorem mono_inclusion (h : IsBosonSum A r p q ε) : Mono r :=
  SplitMono.mono ⟨q, h.r_comp_q⟩

/-- **The isomorphisms agree** for every algebra `A = 𝟙 ⊕ X` in which the product of two elements of
`X` lies in `𝟙` and is given there by the isomorphism `ε : X ⊗ X ≅ 𝟙`. -/
theorem mapIso_freeIso (h : IsBosonSum A r p q ε) :
    haveI := mono_inclusion h
    (toModules A).mapIso h.freeIso = Published2.FreeModule.bosonIso r ε h.mul := by
  refine Iso.ext (Subtype.ext ?_)
  change (r ≫ (λ_ A).inv) ▷ A ≫ (α_ (𝟙_ C) A A).hom ≫ 𝟙_ C ◁ μ[A] = r ▷ A ≫ μ[A] ≫ (λ_ A).inv
  monoidal

end Published2.Links.FreeModule
