/-
The identity of the unit object in symmetric monoidal bicategories equivalent to the oriented
bordism bicategory.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.Bicategory.SymBicatInverse
import Canon.Lemmas.FurtherNotions.FreeSymmetric.EmptyManifold

/-!
# Inverses of the identity of the unit object

In the oriented bordism bicategory the identity 1-morphism of the empty manifold has no
automorphisms but the identity. So in a symmetric monoidal bicategory `F` equivalent to it any
invertible unit and counit between an inverse `j` of the identity 1-morphism of the unit object and
this identity satisfy the triangle identity. In particular this holds in a free symmetric monoidal
bicategory `F(P)` that a presentation theorem identifies with the bordism bicategory.

* `Equivalence.hom_eq_id`: the condition on automorphisms is invariant under equivalence.
* `SymmetricMonoidalHomomorphism.IsEquivalence.hom_eq_id_of_bordism`,
  `SymmetricMonoidalHomomorphism.IsEquivalence.leftZigzagIso_eq_of_bordism`: the two statements
  about `F`.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

section General

variable {B : Type u} [Bicategory.{w, v} B]

/-- If the identity of `a` has no automorphisms but the identity, then neither has the identity of
an object equivalent to `a`. -/
theorem Equivalence.hom_eq_id {a b : B} (e : Bicategory.Equivalence a b)
    (h : ∀ z : 𝟙 a ≅ 𝟙 a, z.hom = 𝟙 (𝟙 a)) (z : 𝟙 b ≅ 𝟙 b) : z.hom = 𝟙 (𝟙 b) := by
  let E := e.postcompEquivalence a
  let E' := e.precompEquivalence b
  have h₁ (y : 𝟙 a ≫ e.hom ≅ 𝟙 a ≫ e.hom) : y.hom = 𝟙 _ :=
    (E.functor.map_preimage (X := 𝟙 a) (Y := 𝟙 a) y.hom).symm.trans
      ((congrArg E.functor.map (h (E.functor.preimageIso (X := 𝟙 a) (Y := 𝟙 a) y))).trans
        (E.functor.map_id _))
  have h₂ := h₁ (λ_ e.hom ≪≫ (ρ_ e.hom).symm ≪≫ whiskerLeftIso e.hom z ≪≫ ρ_ e.hom ≪≫
    (λ_ e.hom).symm)
  refine E'.functor.map_injective (X := 𝟙 b) (Y := 𝟙 b) ?_
  change e.hom ◁ z.hom = e.hom ◁ 𝟙 (𝟙 b)
  rw [whiskerLeft_id]
  calc e.hom ◁ z.hom
      = (ρ_ e.hom).hom ≫ (λ_ e.hom).inv ≫ ((λ_ e.hom).hom ≫ (ρ_ e.hom).inv ≫ e.hom ◁ z.hom ≫
          (ρ_ e.hom).hom ≫ (λ_ e.hom).inv) ≫ (λ_ e.hom).hom ≫ (ρ_ e.hom).inv := by simp
    _ = (ρ_ e.hom).hom ≫ (λ_ e.hom).inv ≫ 𝟙 _ ≫ (λ_ e.hom).hom ≫ (ρ_ e.hom).inv := by
        exact congrArg (fun x => (ρ_ e.hom).hom ≫ (λ_ e.hom).inv ≫ x ≫ (λ_ e.hom).hom ≫
          (ρ_ e.hom).inv) h₂
    _ = 𝟙 _ := by simp

end General

namespace SymmetricMonoidalHomomorphism

variable {F : SymMonBicat.{w, v, u}} {m : ℕ}
  {H : SymmetricMonoidalHomomorphism F (BordismB.BordismBicat m)}

/-- In a symmetric monoidal bicategory equivalent to the oriented bordism bicategory the identity
1-morphism of the unit object has no automorphisms but the identity. -/
theorem IsEquivalence.hom_eq_id_of_bordism (h : H.IsEquivalence)
    (z : 𝟙 F.monoidal.tensorUnit.unit ≅ 𝟙 F.monoidal.tensorUnit.unit) : z.hom = 𝟙 _ := by
  obtain ⟨K, ⟨θ, hθ⟩, ⟨θ', hθ'⟩⟩ := h
  have hb : H.toPseudofunctor.IsBiequivalence :=
    Pseudofunctor.isBiequivalence_of_quasiInverse H.toPseudofunctor K.toPseudofunctor
      θ.toStrongTrans
      ((SymmetricMonoidalTransformation.isEquivalence_iff_isPseudonaturalEquivalence θ).1 hθ)
      θ'.toStrongTrans
      ((SymmetricMonoidalTransformation.isEquivalence_iff_isPseudonaturalEquivalence θ').1 hθ')
  have := hb.2 F.monoidal.tensorUnit.unit F.monoidal.tensorUnit.unit
  refine (H.toPseudofunctor.mapFunctor F.monoidal.tensorUnit.unit
    F.monoidal.tensorUnit.unit).map_injective ?_
  change H.toPseudofunctor.map₂ z.hom = H.toPseudofunctor.map₂ (𝟙 _)
  have hy : (H.toPseudofunctor.mapId _).inv ≫ H.toPseudofunctor.map₂ z.hom ≫
      (H.toPseudofunctor.mapId _).hom = 𝟙 _ :=
    H.ι.hom_eq_id (fun y => Oriented.CobBicat.hom_eq_id_of_empty m y)
      ((H.toPseudofunctor.mapId _).symm ≪≫ H.toPseudofunctor.map₂Iso z ≪≫
        H.toPseudofunctor.mapId _)
  rw [Iso.inv_comp_eq, Category.comp_id] at hy
  rw [H.toPseudofunctor.map₂_id, ← cancel_mono (H.toPseudofunctor.mapId _).hom, Category.id_comp]
  exact hy

/-- In a symmetric monoidal bicategory equivalent to the oriented bordism bicategory every inverse
`j` of the identity 1-morphism of the unit object, with any invertible unit `η` and counit `ε`,
satisfies the triangle identity: it is an adjoint inverse. -/
theorem IsEquivalence.leftZigzagIso_eq_of_bordism (h : H.IsEquivalence)
    {j : F.monoidal.tensorUnit.unit ⟶ F.monoidal.tensorUnit.unit}
    (η : 𝟙 F.monoidal.tensorUnit.unit ≅ 𝟙 F.monoidal.tensorUnit.unit ≫ j)
    (ε : j ≫ 𝟙 F.monoidal.tensorUnit.unit ≅ 𝟙 F.monoidal.tensorUnit.unit) :
    leftZigzagIso η ε = λ_ (𝟙 _) ≪≫ (ρ_ (𝟙 _)).symm := by
  have hz := h.hom_eq_id_of_bordism ((λ_ (𝟙 _)).symm ≪≫ leftZigzagIso η ε ≪≫ ρ_ (𝟙 _))
  ext
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.inv_comp_eq, Category.comp_id] at hz
  rw [Iso.trans_hom, Iso.symm_hom, Iso.eq_comp_inv]
  exact hz

end SymmetricMonoidalHomomorphism

end CategoryTheory.Bicategory
