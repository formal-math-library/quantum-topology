import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Factor

/-!
# Isomorphisms under dense morphisms

Let `η : X ⟶ X'` and `f : X ⟶ Z` be morphisms of linear Gray categories with central functors, and
let `η` be dense. A strict functor `X' ⟶ Z` under `X` respects the central functors.

## Main definitions

* `factorHom`: the morphism `X' ⟶ Z`.
* `isoOfDense`: if `f` is dense too and the functor an isomorphism, so is the morphism.
-/

universe w u v₁ u₁

open CategoryTheory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {X X' Z : CentralCat.{w, u} k ι E}
  {η : X ⟶ X'} (hη : IsAdditivelyDense η.functor) {f : X ⟶ Z}

section

variable {Ψ : X'.toGrayCat ⟶ Z.toGrayCat} (h : f.functor = η.functor ≫ Ψ)

/-- A factor of a morphism through a dense one, with a given functor. -/
def factorHom : X' ⟶ Z := factor η Ψ (h ▸ f.compat) hη

theorem comp_factorHom : η ≫ factorHom hη h = f := by
  have key {G : X.toGrayCat ⟶ Z.toGrayCat} (h : f.functor = G) :
      CentralCat.Hom.mk G (h ▸ f.compat) = f := by
    subst h
    rfl
  exact (comp_factor _ _ _ _).trans (key h)

end

/-- The isomorphism with a given functor under two dense morphisms. -/
def isoOfDense (hf : IsAdditivelyDense f.functor) (R : X'.toGrayCat ≅ Z.toGrayCat)
    (h : f.functor = η.functor ≫ R.hom) : X' ≅ Z where
  hom := factorHom hη h
  inv := factorHom hf (R.eq_comp_inv.2 h.symm)
  hom_inv_id := hom_ext_of_comp (η := η) R.hom_inv_id (by
    rw [← Category.assoc, comp_factorHom, comp_factorHom, Category.comp_id])
  inv_hom_id := hom_ext_of_comp (η := f) R.inv_hom_id (by
    rw [← Category.assoc, comp_factorHom, comp_factorHom, Category.comp_id])

theorem hom_heq {X₁ Y₁ Z₁ : CentralCat.{w, u} k ι E} {η₁ : X₁ ⟶ Y₁} {f : X' ⟶ Z} {g : Y₁ ⟶ Z₁}
    (hX : X = X₁) (hY : X' = Y₁) (hZ : Z = Z₁) (hη : η ≍ η₁) (h : f.functor ≍ g.functor)
    (h' : η ≫ f ≍ η₁ ≫ g) : f ≍ g := by
  subst hX hY hZ
  obtain rfl := eq_of_heq hη
  exact heq_of_eq (hom_ext_of_comp (eq_of_heq h) (eq_of_heq h'))

end FurtherProofs.MultifusionClassification
