/-
Invertible module 2-functors.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.Invertible
import Canon.HigherFusion.FusionTwo.EndMonoidal

/-!
# Invertible module 2-functors

An invertible linear module 2-functor kills no nonzero 1-morphism and preserves simplicity of
identities.

* `HigherFusion.Reduction.isEquivalence_app`: components of equivalences are equivalences.
* `HigherFusion.Reduction.isZero_of_isZero_map`: an invertible 2-functor kills no 1-morphism.
* `HigherFusion.Reduction.simple_id_obj`: it preserves simple identities.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  {A : ModuleTwoCategory MC M}

/-- An invertible 2-morphism of module 2-functors has invertible components. -/
def appIso {F G : LinearModuleEnd k A} {f g : F ⟶ G} (η : f ≅ g) (X : M) :
    f.hom.trans.app X ≅ g.hom.trans.app X where
  hom := η.hom.hom.1.as.app X
  inv := η.inv.hom.1.as.app X
  hom_inv_id := congrArg (fun Γ ↦ Γ.hom.1.as.app X) η.hom_inv_id
  inv_hom_id := congrArg (fun Γ ↦ Γ.hom.1.as.app X) η.inv_hom_id

/-- The components of an equivalence of module 2-functors are equivalences. -/
theorem isEquivalence_app {F G : LinearModuleEnd k A} {f : F ⟶ G} (hf : IsEquivalence f)
    (X : M) : IsEquivalence (f.hom.trans.app X) := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hf
  exact ⟨g.hom.trans.app X, ⟨appIso η X⟩, ⟨appIso ε X⟩⟩

variable [LocallyLinear k M] {F G : LinearModuleEnd k A}
  (h : Equivalent (LinearModuleEnd k A) ((LinearModuleEnd.monoidal k A).tensorObj F G)
    (LinearModuleEnd.monoidal k A).tensorUnit.unit)

include h in
/-- A linear module 2-functor with a one-sided inverse kills no nonzero 1-morphism. -/
theorem isZero_of_isZero_map {x y : M} {p : x ⟶ y} (hp : IsZero (F.1.map p)) : IsZero p := by
  obtain ⟨θ, hθ⟩ := h
  have := G.2
  have := Pseudofunctor.IsLinear.additive (k := k) (F := G.1.toPseudofunctor)
    (F.1.obj x) (F.1.obj y)
  have h0 : IsZero (θ.hom.trans.app x ≫ p) :=
    (isZero_comp_left k ((G.1.toPseudofunctor.mapFunctor _ _).map_isZero hp)
      (θ.hom.trans.app y)).of_iso (θ.hom.trans.naturality p).symm
  obtain ⟨e, -, ⟨ε⟩⟩ := isEquivalence_app hθ x
  exact (isZero_comp_right k e h0).of_iso
    ((λ_ p).symm ≪≫ whiskerRightIso ε.symm p ≪≫ α_ _ _ _)

include h in
/-- An invertible linear module 2-functor preserves simplicity of identities. -/
theorem simple_id_obj (h' : Equivalent (LinearModuleEnd k A)
      ((LinearModuleEnd.monoidal k A).tensorObj G F)
      (LinearModuleEnd.monoidal k A).tensorUnit.unit)
    (hM : IsFiniteSemisimpleTwoCategory M k) (x : M) [Simple (𝟙 x)] :
    Simple (𝟙 (F.1.obj x)) := by
  obtain ⟨θ, hθ⟩ := id h
  have := (hM.isFiniteSemisimple (F.1.obj x) (F.1.obj x)).1.toIsPresemisimple
  have := G.2
  have := Pseudofunctor.IsLinear.additive (k := k) (F := G.1.toPseudofunctor)
    (F.1.obj x) (F.1.obj x)
  let Φ := G.1.toPseudofunctor.mapFunctor (F.1.obj x) (F.1.obj x)
  have hS : Simple (𝟙 (G.1.obj (F.1.obj x))) :=
    @simple_id_of_equivalent M _ _ _ _ ‹Simple (𝟙 x)›
      ⟨θ.hom.trans.app x, isEquivalence_app hθ x⟩
  have : Simple (Φ.obj (𝟙 _)) :=
    @Simple.of_iso _ _ _ _ _ hS (G.1.toPseudofunctor.mapId _)
  refine simple_id_of_detecting Φ (fun p hp ↦ isZero_of_isZero_map h' hp) fun p q h0 ⟨u⟩ ↦ ?_
  exact (Φ.map_isZero h0).of_iso ((ρ_ (Φ.obj p)).symm ≪≫
    whiskerLeftIso _ ((G.1.toPseudofunctor.mapId _).symm ≪≫ u.symm) ≪≫
      (G.1.toPseudofunctor.mapComp p q).symm)

end HigherFusion.Reduction
