import Canon.Bridge.Proofs.TensorCat.Ribbon
import Canon.Other.Proofs.QuantumInvariant.StateSpace
import Canon.ReshetikhinTuraev.StateSpace

/-!
# The Reshetikhin–Turaev space of a closed surface

Two definitions of the space that the Reshetikhin–Turaev theory of a category assigns to a
closed surface of genus `g` agree: `Canon.rtStateSpace` and `ReshetikhinTuraev.stateSpace`. The
handle objects and the tensor powers from which they are built are the same objects.
-/

namespace Published2.Links.ReshetikhinTuraev

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

/-- The two definitions of the tensor powers of an object give the same objects. -/
theorem tensorPow_eq {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C) (n : ℕ) :
    Canon.tensorPow X n = BraidRep.tensorPow X n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (X ⊗ ·) ih

variable (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]
  [Finite (TensorCat.SimpleClass C)]

instance finite_simpleClass : Finite (Canon.SimpleClass C) :=
  Finite.of_equiv _ TensorCat.otherSimpleClassEquiv.symm

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-- The two definitions of the handle object give the same object. -/
theorem handleObject_eq : Canon.handleObject C = ReshetikhinTuraev.handleObject C :=
  rfl

/-- The space of a closed surface of genus `g` is the same vector space in the two parts of the library: a
morphism from the unit corresponds to the same morphism, its target being the same object. -/
noncomputable def stateSpaceEquiv (k : Type w) [Field k] [Linear k C] (g : ℕ) :
    Canon.rtStateSpace C g ≃ₗ[k] ReshetikhinTuraev.stateSpace k C g :=
  Linear.homCongr k (Iso.refl (𝟙_ C)) (eqToIso (tensorPow_eq (ReshetikhinTuraev.handleObject C) g))

/-- The equivalence changes nothing but the name of the target of a morphism. -/
theorem stateSpaceEquiv_apply (k : Type w) [Field k] [Linear k C] (g : ℕ)
    (f : 𝟙_ C ⟶ Canon.tensorPow (Canon.handleObject C) g) :
    stateSpaceEquiv C k g f =
      f ≫ eqToHom (tensorPow_eq (ReshetikhinTuraev.handleObject C) g) :=
  (Linear.homCongr_apply k (Iso.refl (𝟙_ C)) (eqToIso (tensorPow_eq _ g)) f).trans
    (congrArg (· ≫ eqToHom (tensorPow_eq (ReshetikhinTuraev.handleObject C) g))
      (Category.id_comp f))

end Published2.Links.ReshetikhinTuraev
