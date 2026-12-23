import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.MugerFibre
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Factor

/-!
# Morphisms of contexts over different symmetric categories

A morphism of strings of Witt equivalences over different symmetric multifusion categories is given
by a braided equivalence of these categories, a functor of linear Gray categories and the cells of
its compatibility with the central functors.

## Main definitions

* `FurtherNotions.MugerFibre.functorOf`, `FurtherNotions.MugerFibre.cellOf`: the functor and the cells.

## Main results

* `FurtherNotions.MugerFibre.hom_ext`: morphisms are determined by these.
* `FurtherNotions.MugerFibre.functorOf_comp`, `FurtherNotions.MugerFibre.cellOf_comp`: composites.
-/

universe v₁ u₁ w u

open CategoryTheory Opposite HigherFusion TensorCat
open FurtherProofs FurtherProofs.MultifusionClassification
open FurtherProofs.Cells (mapFun)

namespace FurtherNotions.MugerFibre

section

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {n : ℕ}

/-- The cell of a morphism of contexts at an object of the symmetric category. -/
def contextCell {X Y : ContextOver.{v₁, u₁, w, u} k E n} (f : X ⟶ Y) (i : Fin (n + 1)) (e : E) :=
  Cells.cell ((f.1.compat.iso i).hom.app e)

/-- Morphisms of contexts are equal if their functors and the cells of their isomorphisms are. -/
theorem contexts_hom_ext {X Y : ContextOver.{v₁, u₁, w, u} k E n} {f g : X ⟶ Y}
    (hf : f.1.functor = g.1.functor) (hc : ∀ i e, contextCell f i e = contextCell g i e) :
    f = g := by
  obtain ⟨⟨F, c⟩, hF⟩ := f
  obtain ⟨⟨G, d⟩, hG⟩ := g
  obtain rfl : F = G := hf
  exact InducedWideCategory.Hom.ext (CentralCat.Hom.ext' rfl fun i e =>
    heq_of_eq (Cells.cell_injective (hc i e)))

/-- The cells of the composite of a restricted morphism and another one. -/
theorem contextCell_restrict_comp {E' : Type u₁} [Category.{v₁} E'] [Preadditive E'] [Linear k E']
    [MonoidalCategory E'] [BraidedCategory E'] (t : E ⥤ E') [t.Braided] [t.Additive] [t.Linear k]
    [t.IsEquivalence] {X Y : ContextOver.{v₁, u₁, w, u} k E' n}
    {Z : ContextOver.{v₁, u₁, w, u} k E n} (f : X ⟶ Y) (g : (restrictContexts t n).obj Y ⟶ Z)
    (i : Fin (n + 1)) (e : E) :
    contextCell ((restrictContexts t n).map f ≫ g) i e =
      mapFun (g.1.functor.fn i i) (contextCell f i (t.obj e)) * contextCell g i e := by
  refine (word_comp (restrictHom t f.1) g.1 i e).trans ?_
  exact congrArg (fun θ => mapFun (g.1.functor.fn i i) (Cells.cell θ) * _)
    (restrictIso_app t f.1 i e)

/-- Transports of contexts do not change the functor. -/
theorem functor_eqToHom_comp {X Y Z : ContextOver.{v₁, u₁, w, u} k E n} (h : X = Y) (f : Y ⟶ Z) :
    HEq (eqToHom h ≫ f).1.functor f.1.functor := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

/-- Transports of contexts do not change the cells. -/
theorem contextCell_eqToHom_comp {X Y Z : ContextOver.{v₁, u₁, w, u} k E n} (h : X = Y) (f : Y ⟶ Z)
    (i : Fin (n + 1)) (e : E) : contextCell (eqToHom h ≫ f) i e = contextCell f i e := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

/-- Transports of contexts do not change the functor. -/
theorem functor_comp_eqToHom {X Y Z : ContextOver.{v₁, u₁, w, u} k E n} (f : X ⟶ Y) (h : Y = Z) :
    HEq (f ≫ eqToHom h).1.functor f.1.functor := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

/-- Transports of contexts do not change the cells. -/
theorem contextCell_comp_eqToHom {X Y Z : ContextOver.{v₁, u₁, w, u} k E n} (f : X ⟶ Y) (h : Y = Z)
    (i : Fin (n + 1)) (e : E) : contextCell (f ≫ eqToHom h) i e ≍ contextCell f i e := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

/-- The functor of a transport is the identity. -/
theorem functor_eqToHom {X Y : ContextOver.{v₁, u₁, w, u} k E n} (h : X = Y) :
    HEq (eqToHom h).1.functor (𝟙 X.1.toGrayCat) := by
  subst h
  rfl

/-- The cells of a transport are trivial. -/
theorem contextCell_eqToHom {X Y : ContextOver.{v₁, u₁, w, u} k E n} (h : X = Y) (i : Fin (n + 1))
    (e : E) : contextCell (eqToHom h) i e = 1 := by
  subst h
  exact Cells.cell_id _

end

variable {k : Type 1} [Field k] {n : ℕ} {X Y Z : Grothendieck (contexts k n)}

/-- The functor of linear Gray categories of a morphism. -/
def functorOf (f : X ⟶ Y) : X.fiber.1.toGrayCat ⟶ Y.fiber.1.toGrayCat := f.fiber.1.functor

/-- The cell of a morphism at an object of the symmetric category of its target. -/
def cellOf (f : X ⟶ Y) (i : Fin (n + 1)) (e : Y.base.unop.carrier) := contextCell f.fiber i e

/-- Morphisms are determined by their equivalence, their functor and their cells. -/
theorem hom_ext {f g : X ⟶ Y} (hb : f.base = g.base) (hf : functorOf f = functorOf g)
    (hc : ∀ i e, cellOf f i e = cellOf g i e) : f = g := by
  obtain ⟨b, φ⟩ := f
  obtain ⟨b', ψ⟩ := g
  dsimp only at hb
  subst hb
  exact congrArg _ (contexts_hom_ext hf hc)

/-- The functor of a composite. -/
theorem functorOf_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    functorOf (f ≫ g) = functorOf f ≫ functorOf g := by
  have h := functor_eqToHom_comp (Functor.congr_obj
    (congrArg Cat.Hom.toFunctor ((contexts k n).map_comp f.base g.base)) X.fiber)
    (((contexts k n).map g.base).toFunctor.map f.fiber ≫ g.fiber)
  exact eq_of_heq h

/-- The cells of a composite. -/
theorem cellOf_comp (f : X ⟶ Y) (g : Y ⟶ Z) (i : Fin (n + 1)) (e : Z.base.unop.carrier) :
    cellOf (f ≫ g) i e =
      mapFun ((functorOf g).fn i i) (cellOf f i (g.base.unop.functor.obj e)) * cellOf g i e := by
  have h := contextCell_eqToHom_comp (Functor.congr_obj
    (congrArg Cat.Hom.toFunctor ((contexts k n).map_comp f.base g.base)) X.fiber)
    (((contexts k n).map g.base).toFunctor.map f.fiber ≫ g.fiber) i e
  have h' := contextCell_restrict_comp g.base.unop.functor f.fiber g.fiber i e
  exact h.trans h'

/-- The functor of an identity. -/
theorem functorOf_id (Y : Grothendieck (contexts k n)) : functorOf (𝟙 Y) = 𝟙 _ :=
  eq_of_heq (functor_eqToHom (Functor.congr_obj
    (congrArg Cat.Hom.toFunctor ((contexts k n).map_id Y.base)) Y.fiber))

/-- The cells of an identity. -/
theorem cellOf_id (Y : Grothendieck (contexts k n)) (i : Fin (n + 1)) (e : Y.base.unop.carrier) :
    cellOf (𝟙 Y) i e = 1 :=
  contextCell_eqToHom (Functor.congr_obj
    (congrArg Cat.Hom.toFunctor ((contexts k n).map_id Y.base)) Y.fiber) i e

end FurtherNotions.MugerFibre
