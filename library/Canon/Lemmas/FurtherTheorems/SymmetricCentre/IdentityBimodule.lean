/-
The functor to the centre of an identity bimodule, and how braided functors carry it.
-/
import Canon.Lemmas.TensorCat.IdentityBimoduleTensor
import Canon.TensorCat.CentralBimoduleIdentity
import Canon.TensorCat.LinearMonoidalCat

/-!
# The identity bimodule of a braided category

* `FurtherTheorems.SymmetricCentre.ε_identity`, `FurtherTheorems.SymmetricCentre.μ_identity`,
  `FurtherTheorems.SymmetricCentre.halfBraiding_identity`: the unit isomorphism, the tensorator and the
  half-braidings of the functor `(a, b) ↦ a ⊗ b` of the identity bimodule.
* `FurtherTheorems.SymmetricCentre.δ_exchange`: braided functors carry these half-braidings to each
  other.
-/

noncomputable section

namespace FurtherTheorems.SymmetricCentre

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

section Exchange

variable {Z Z' : Type*} [Category* Z] [Category* Z'] [MonoidalCategory Z] [MonoidalCategory Z']
  [BraidedCategory Z] [BraidedCategory Z'] (G : Z ⥤ Z') [G.Braided]

/-- A braided functor carries the exchange of `a ⊗ b` and `x` that passes `b` over and `a` under
`x` to the same exchange. -/
theorem μ_exchange (a b x : Z) :
    μ G a b ▷ G.obj x ≫ μ G (a ⊗ b) x ≫ G.map ((α_ a b x).hom ≫ a ◁ (β_ b x).hom ≫
        (α_ a x b).inv ≫ (β_ x a).inv ▷ b ≫ (α_ x a b).hom) =
      ((α_ _ _ _).hom ≫ G.obj a ◁ (β_ (G.obj b) (G.obj x)).hom ≫ (α_ _ _ _).inv ≫
        (β_ (G.obj x) (G.obj a)).inv ▷ G.obj b ≫ (α_ _ _ _).hom) ≫
          G.obj x ◁ μ G a b ≫ μ G x (a ⊗ b) := by
  have hinv : μ G a x ≫ G.map (β_ x a).inv = (β_ (G.obj x) (G.obj a)).inv ≫ μ G x a := by
    rw [Iso.eq_inv_comp, ← Functor.LaxBraided.braided_assoc, ← G.map_comp, Iso.hom_inv_id,
      G.map_id, Category.comp_id]
  simp only [Functor.map_comp, Category.assoc]
  rw [Functor.LaxMonoidal.associativity_assoc, ← μ_natural_right_assoc,
    ← whiskerLeft_comp_assoc, Functor.LaxBraided.braided, whiskerLeft_comp_assoc,
    Functor.LaxMonoidal.associativity_inv_assoc, ← μ_natural_left_assoc,
    ← comp_whiskerRight_assoc, hinv, comp_whiskerRight_assoc, Functor.LaxMonoidal.associativity]

/-- The same compatibility with the inverse tensorator. -/
theorem δ_exchange (a b x : Z) :
    δ G a b ▷ G.obj x ≫ (α_ _ _ _).hom ≫ G.obj a ◁ (β_ (G.obj b) (G.obj x)).hom ≫
        (α_ _ _ _).inv ≫ (β_ (G.obj x) (G.obj a)).inv ▷ G.obj b ≫ (α_ _ _ _).hom =
      μ G (a ⊗ b) x ≫ G.map ((α_ a b x).hom ≫ a ◁ (β_ b x).hom ≫ (α_ a x b).inv ≫
        (β_ x a).inv ▷ b ≫ (α_ x a b).hom) ≫ δ G x (a ⊗ b) ≫ G.obj x ◁ δ G a b := by
  rw [← cancel_epi (μ G a b ▷ G.obj x), Functor.Monoidal.whiskerRight_μ_δ_assoc,
    reassoc_of% μ_exchange G a b x]
  simp only [Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ, Category.comp_id]

end Exchange

section Identity

variable {k : Type w} [Field k] (A : LinearMonoidalCat.{w, v, u} k) [BraidedCategory A]
  [∀ X : A, PreservesFiniteColimits (tensorLeft X)]

/-- The unit isomorphism of the functor `(a, b) ↦ a ⊗ b` underlying the identity bimodule. -/
theorem ε_identity :
    ε ((CentralBimodule.identity A).functor ⋙
        DrinfeldCenter.forget (CentralBimodule.identity A).carrier) =
      (show 𝟙_ A.carrier ⟶ 𝟙_ A.carrier ⊗ 𝟙_ A.carrier from (λ_ (𝟙_ A.carrier)).inv) :=
  (Functor.LaxMonoidal.comp_ε _ _).trans
    ((Category.id_comp _).trans (CentralBimodule.forget_map_ε_identity A))

/-- The tensorator of the functor `(a, b) ↦ a ⊗ b` underlying the identity bimodule. -/
theorem μ_identity (a b c d : A.carrier) :
    μ ((CentralBimodule.identity A).functor ⋙
        DrinfeldCenter.forget (CentralBimodule.identity A).carrier) (a, b) (c, d) =
      tensorμ a b c d :=
  (Functor.LaxMonoidal.comp_μ _ _ _ _).trans
    ((Category.id_comp _).trans (CentralBimodule.μ_functor_identity A a c b d))

/-- The half-braiding of `a ⊗ b` in the identity bimodule passes `b` over and `a` under. -/
theorem halfBraiding_identity (a b x : A.carrier) :
    (DrinfeldCenter.halfBraiding ((CentralBimodule.identity A).functor.obj (a, b)) x).hom =
      (α_ a b x).hom ≫ a ◁ (β_ b x).hom ≫ (α_ a x b).inv ≫ (β_ x a).inv ▷ b ≫
        (α_ x a b).hom :=
  DrinfeldCenter.halfBraiding_tensorObj _ _ _

end Identity

end FurtherTheorems.SymmetricCentre
