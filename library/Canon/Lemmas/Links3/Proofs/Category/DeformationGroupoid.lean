import Canon.Lemmas.Links3.Proofs.TensorCat.DeformationEquivalence
import Canon.Other.Proofs.Lemmas.Category.Deformation
import Canon.Published3.Category.DeformationGroupoid

/-!
# The groupoid of formal deformations

In the proofs the equivalences of formal deformations of a monoidal category are composed and
inverted by hand.  They are the morphisms of the groupoid of formal deformations, and the operations
on them are those of the groupoid.

## Main definitions

* `Published3.Links.DeformationGroupoid.homEquiv`: the equivalences of two formal deformations are
  the morphisms of the groupoid, with the same power series as structure maps.

## Main results

* `Published3.Links.DeformationGroupoid.homEquiv_refl`: the trivial equivalence is the identity.
* `Published3.Links.DeformationGroupoid.homEquiv_trans`: composites agree.
* `Published3.Links.DeformationGroupoid.homEquiv_symm`: inverses agree.
-/

universe v u

open CategoryTheory MonoidalCategory
open Published3.Links.DeformationEquivalence (deformationEquiv)

namespace Published3.Links.DeformationGroupoid

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

attribute [local instance] FormalExtension.deformationGroupoid

/-- **Equivalences of formal deformations.**  The equivalences of two formal deformations are the
morphisms between them in the groupoid of formal deformations, with the same power series as
structure maps. -/
def homEquiv (D₁ D₂ : Canon.FormalDeformation C) :
    Canon.FormalDeformation.Equivalence D₁ D₂ ≃ (deformationEquiv D₁ ⟶ deformationEquiv D₂) where
  toFun e :=
    { tensorIso := fun X Y => (FormalSeries.equivalence C).functor.mapIso (e.μ X Y)
      unitIso := (FormalSeries.equivalence C).functor.mapIso e.ε
      constantTerm := ⟨e.ε_coeff_zero, e.μ_coeff_zero⟩
      naturality := fun f g => e.μ_naturality f g
      associativity := e.associativity
      left_unitality := e.left_unitality
      right_unitality := e.right_unitality }
  invFun e :=
    { μ := fun X Y => (FormalSeries.equivalence C).inverse.mapIso (e.tensorIso X Y)
      ε := (FormalSeries.equivalence C).inverse.mapIso e.unitIso
      μ_coeff_zero := e.constantTerm.2
      ε_coeff_zero := e.constantTerm.1
      μ_naturality := fun f g => e.naturality f g
      associativity := e.associativity
      left_unitality := e.left_unitality
      right_unitality := e.right_unitality }
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The trivial equivalence.**  The trivial equivalence of a formal deformation with itself is its
identity in the groupoid of formal deformations. -/
theorem homEquiv_refl (D : Canon.FormalDeformation C) :
    homEquiv D D (Canon.FormalDeformation.Equivalence.refl D) = 𝟙 (deformationEquiv D) :=
  rfl

variable {D₁ D₂ D₃ : Canon.FormalDeformation C}

/-- **Composites of equivalences.**  The composite of two equivalences of formal deformations is
their composite in the groupoid of formal deformations. -/
theorem homEquiv_trans (e : Canon.FormalDeformation.Equivalence D₁ D₂)
    (f : Canon.FormalDeformation.Equivalence D₂ D₃) :
    homEquiv D₁ D₃ (e.trans f) = homEquiv D₁ D₂ e ≫ homEquiv D₂ D₃ f :=
  rfl

/-- **Inverses of equivalences.**  The inverse of an equivalence of formal deformations is its
inverse in the groupoid of formal deformations. -/
theorem homEquiv_symm (e : Canon.FormalDeformation.Equivalence D₁ D₂) :
    homEquiv D₂ D₁ e.symm = Groupoid.inv (homEquiv D₁ D₂ e) :=
  rfl

end Published3.Links.DeformationGroupoid
