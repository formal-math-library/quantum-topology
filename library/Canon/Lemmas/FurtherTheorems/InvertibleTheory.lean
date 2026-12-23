/-
Invertible field theories with values in a symmetric monoidal bicategory.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.EndUnit
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Canon.CategoryTheory.Bicategory.TwoCore
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.TensorCat.InvertibleIso

/-!
# Invertible theories in symmetric monoidal bicategories

A once-extended field theory with values in a symmetric monoidal bicategory `C` is a symmetric
monoidal homomorphism `Z` from a bordism bicategory to `C`.  It is invertible when it is equivalent
to a symmetric monoidal homomorphism with values in the maximal Picard sub-bicategory of `C`.  Then
its value at every closed manifold of codimension one, an endomorphism of the empty manifold, is
invertible.  This holds for homomorphisms from any symmetric monoidal bicategory, so for bordisms
of every dimension with every tangential structure.

## Main results

* `CategoryTheory.Bicategory.isInvertible_map_of_picard`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.Bicategory

open scoped Pseudofunctor.StrongTrans

variable {M : SymMonBicat.{w₁, v₁, u₁}} {C : SymMonBicat.{w₂, v₂, u₂}}

/-- The components of an equivalence of symmetric monoidal homomorphisms are equivalences. -/
theorem SymmetricMonoidalTransformation.IsEquivalence.isEquivalence_app
    {W Z : SymmetricMonoidalHomomorphism M C} {θ : SymmetricMonoidalTransformation W Z}
    (hθ : θ.IsEquivalence) (a : M) : Bicategory.IsEquivalence (θ.app a) := by
  obtain ⟨ψ, ⟨η⟩, ⟨ε⟩⟩ := hθ
  exact ⟨SymmetricMonoidalTransformation.toStrongTrans ψ |>.app a,
    ⟨⟨η.hom.app a, η.inv.app a, congrArg (fun m => m.app a) η.hom_inv_id,
      congrArg (fun m => m.app a) η.inv_hom_id⟩⟩,
    ⟨⟨ε.hom.app a, ε.inv.app a, congrArg (fun m => m.app a) ε.hom_inv_id,
      congrArg (fun m => m.app a) ε.inv_hom_id⟩⟩⟩

/-- If `W` and `Z` are equivalent and `W` carries a 1-morphism to an equivalence, then so does
`Z`. -/
theorem SymmetricMonoidalHomomorphism.IsEquivalentTo.isEquivalence_map_of
    {W Z : SymmetricMonoidalHomomorphism M C} (h : W.IsEquivalentTo Z) {a b : M} {f : a ⟶ b}
    (hf : Bicategory.IsEquivalence (W.map f)) : Bicategory.IsEquivalence (Z.map f) := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨g, hg, -, ⟨e⟩⟩ := (hθ.isEquivalence_app a).exists_inverse
  exact .of_iso (whiskerLeftIso g (θ.naturality f) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso e _ ≪≫
    λ_ _) (hg.comp (hf.comp (hθ.isEquivalence_app b)))

/-- **Invertible once-extended field theories have invertible torus values**, for theories with
values in a symmetric monoidal bicategory `C`.  Let `Z : M → C` be a symmetric monoidal homomorphism
that factors, up to symmetric monoidal equivalence, through the maximal Picard sub-bicategory of
`C`: it is equivalent to a `W` that carries objects to objects with a tensor inverse, 1-morphisms to
equivalences and 2-morphisms to invertible ones.  Then for every 1-morphism `T` from the unit object
`∅` of `M` to itself the value `Z(T)` is an invertible 1-endomorphism of `Z(∅)`; and its conjugate
by the equivalence `1 ≃ Z(∅)` is an invertible object of the monoidal category `End_C(1)`.  When `M`
is a bicategory of bordisms, `T` may be a torus with any structure, or any other closed manifold of
codimension one. -/
theorem isInvertible_map_of_picard (Z W : SymmetricMonoidalHomomorphism M C)
    (hW : (∀ a : M, ∃ b : C,
        Equivalent C (C.monoidal.tensorObj (W.obj a) b) C.monoidal.tensorUnit.unit) ∧
      (∀ (a b : M) (f : a ⟶ b), IsEquivalence (W.map f)) ∧
      ∀ (a b : M) (f g : a ⟶ b) (η : f ⟶ g), IsIso (W.map₂ η))
    (hZ : W.IsEquivalentTo Z)
    (T : M.monoidal.tensorUnit.unit ⟶ M.monoidal.tensorUnit.unit) :
    (∃ g : Z.obj M.monoidal.tensorUnit.unit ⟶ Z.obj M.monoidal.tensorUnit.unit,
        Nonempty (Z.map T ≫ g ≅ 𝟙 _) ∧ Nonempty (g ≫ Z.map T ≅ 𝟙 _)) ∧
      TensorCat.IsInvertible (C := EndMonoidal C.monoidal.tensorUnit.unit)
        (Z.ι.endFunctor.obj (Z.map T)) := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hZ.isEquivalence_map_of (hW.2.1 _ _ T)
  refine ⟨⟨g, ⟨η.symm⟩, ⟨ε⟩⟩, ?_⟩
  have h : TensorCat.IsInvertible (C := EndMonoidal (Z.obj M.monoidal.tensorUnit.unit)) (Z.map T) :=
    .of_tensorIso (Y := (g : EndMonoidal (Z.obj M.monoidal.tensorUnit.unit))) η.symm ε
  exact h.map Z.ι.endFunctor

end CategoryTheory.Bicategory
