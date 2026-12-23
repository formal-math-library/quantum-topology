/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.ProjectionFormula

/-!
# Products with fixed factorizations on both sides

If the inclusions `v ↦ a ⊗ v ⊗ c` of factorizations in their products with two fixed ones are
universal, the push-forward of the product is that of the factorization, as functors.

## Main definitions

* `FurtherTheory.sideProduct`: the product with fixed factorizations on both sides.

## Main results

* `FurtherTheory.exists_universal_natTrans`: the inclusions are natural.
* `FurtherTheory.nonempty_comp_leftAdjoint_iso`: the values of two left adjoints.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace
open EquivariantFactorization (IsConstantMap tensorHom tensorHom_field_tmul tensorObj
  ofPotentialEqObj)
open scoped TensorProduct

namespace FurtherTheory

/-- Universal maps to the values of a functor identify the values of two left adjoints. -/
theorem nonempty_comp_leftAdjoint_iso {A C D E : Type*} [Category* A] [Category* C] [Category* D]
    [Category* E] {L : C ⥤ E} {R : E ⥤ C} (adj : L ⊣ R) {L' : D ⥤ E} {R' : E ⥤ D} (adj' : L' ⊣ R')
    {J : D ⥤ C} (e : R' ⋙ J ≅ R) {P : A ⥤ C} {Q : A ⥤ D} (η : P ⟶ Q ⋙ J)
    (h : ∀ M X, Function.Bijective fun f : Q.obj M ⟶ X => η.app M ≫ J.map f) :
    Nonempty (P ⋙ L ≅ Q ⋙ L') := by
  let c : P ⟶ (Q ⋙ L') ⋙ R := η ≫ Functor.whiskerRight (Functor.whiskerLeft Q adj'.unit) J ≫
    Functor.whiskerLeft (Q ⋙ L') e.hom
  let τ : P ⋙ L ⟶ Q ⋙ L' :=
    { app M := (adj.homEquiv _ _).symm (c.app M)
      naturality M M' f := (adj.homEquiv_naturality_left_symm (P.map f) (c.app M')).symm.trans
        ((congrArg _ (c.naturality f)).trans
          (adj.homEquiv_naturality_right_symm (c.app M) ((Q ⋙ L').map f))) }
  have (M : A) : IsIso (τ.app M) := (isIso_iff_coyoneda_map_bijective _).2 fun X =>
    (congrArg Function.Bijective (funext fun f =>
      adj.homEquiv_naturality_right_symm (c.app M) f)).mp
        ((adj.homEquiv _ X).symm.bijective.comp (bijective_comp_map e rfl (fun X =>
          (congrArg Function.Bijective (funext fun f => adj'.homEquiv_unit _ _ f)).mp
            (adj'.homEquiv (Q.obj M) X).bijective) (h M) X))
  have := NatIso.isIso_of_isIso_app τ
  exact ⟨asIso τ⟩

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {Q T Z : BorelSpace G R₀ n ℓ}
  (p : Morphism T Q) {F : Q.Point → ℂ} {F₁ F₂ W : T.Point → ℂ} (A : MixedFactorization T F₁)
  (C : MixedFactorization T F₂) (e : ∀ z, F₁ z + (F (p.toFun z) + F₂ z) = W z)

/-- The product of the pullback of a factorization with fixed ones on both sides. -/
def sideProduct : LargeHomotopyCategory (split := false) Q F ⥤
    LargeHomotopyCategory (split := false) T W :=
  p.pullbackHomotopy ⋙ Prod.sectL _ ((CategoryTheory.Quotient.functor _).obj C) ⋙
    EquivariantHomotopyCategory.tensor _ _ _ ⋙
      Prod.sectR ((CategoryTheory.Quotient.functor _).obj A) _ ⋙
        EquivariantHomotopyCategory.tensor _ _ _ ⋙ EquivariantHomotopyCategory.ofPotentialEq e

variable {A C}

theorem id_field_apply (a : A.carrier) :
    (fun T z => (𝟙 A : A ⟶ A).field T z a) = Forms.single ∅ fun _ => a :=
  (act_const A.sign A.sign _ a).symm.trans (act_idField A.sign_sign _)

/-- The inclusion `v ↦ a ⊗ v ⊗ c` in the product. -/
def sideInclusion (a : A.carrier) (c : C.carrier) (X : MixedFactorization Q F) :
    X.carrier →ₗ[ℂ] A.carrier ⊗[ℂ] (X.carrier ⊗[ℂ] C.carrier) :=
  TensorProduct.mk ℂ A.carrier (X.carrier ⊗[ℂ] C.carrier) a ∘ₗ
    (TensorProduct.mk ℂ X.carrier C.carrier).flip c

variable {p} {a : A.carrier} (ha : A.sign a = a) (c : C.carrier)

include ha in
theorem tmul_field_tmul {F : T.Point → ℂ} {X X' : MixedFactorization T F} (f : X ⟶ X') (U z)
    (v : X.carrier) : a ⊗ₜ[ℂ] (f.field U z v ⊗ₜ[ℂ] c) =
      (tensorHom (𝟙 A) (tensorHom f (𝟙 C))).field U z (a ⊗ₜ (v ⊗ₜ c)) := by
  have h (k : ℕ) : (A.sign ^ k) a = a := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, ha]
  have h₁ := tensorHom_field_tmul f (𝟙 C) v c
  have h₂ := tensorHom_field_tmul (𝟙 A) (tensorHom f (𝟙 C)) a (v ⊗ₜ c)
  rw [id_field_apply, Forms.tensor, Forms.mul_single_empty] at h₁
  rw [id_field_apply, Forms.tensor, Forms.single_empty_mul] at h₂
  exact (congrArg₂ (fun (x : A.carrier) (y : X'.carrier ⊗[ℂ] C.carrier) => x ⊗ₜ[ℂ] y) (h U.card)
    (congrFun (congrFun h₁ U) z)).symm.trans (congrFun (congrFun h₂ U) z).symm

variable {j : Morphism Z T} {q : Morphism Z Q} (hf : ∀ z, q.toFun z = p.toFun (j.toFun z))
  (hc : ∀ k, q.copies k = j.copies (p.copies k)) (e' : ∀ z, F (q.toFun z) = W (j.toFun z))

include ha hf hc in
theorem intertwines_sideInclusion {X X' : MixedFactorization Q F} (f : X ⟶ X') :
    Z.Intertwines (sideInclusion a c X) (sideInclusion a c X') (q.pullbackMap f).field
      (j.pullbackMap (tensorHom (𝟙 A) (tensorHom (p.pullbackMap f) (𝟙 C)))).field := by
  have H : T.Intertwines (sideInclusion a c X) (sideInclusion a c X') (p.comap f.field)
      (tensorHom (𝟙 A) (tensorHom (p.pullbackMap f) (𝟙 C))).field :=
    tmul_field_tmul ha c (p.pullbackMap f)
  have H' := H.comap j
  rw [j.comap_comap_of_comp p q hf hc f.field] at H'
  exact H'

include ha hf hc in
/-- If the inclusions in the products are universal, they are so naturally. -/
theorem exists_universal_natTrans
    (H : ∀ X : MixedFactorization Q F, ∃ k, (∀ v : X.carrier, k v = a ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] c)) ∧
      IsUniversalInclusion (F := W) j (ofPotentialEqObj e' (q.pullbackObj X))
        (ofPotentialEqObj e (tensorObj A (tensorObj (p.pullbackObj X) C))) k) :
    ∃ η : q.pullbackHomotopy ⋙ EquivariantHomotopyCategory.ofPotentialEq e' ⟶
        sideProduct p A C e ⋙ j.pullbackHomotopy,
      ∀ X N, Function.Bijective fun f : (sideProduct p A C e).obj X ⟶ N =>
        η.app X ≫ j.pullbackHomotopy.map f := by
  replace H (X : MixedFactorization Q F) : IsUniversalInclusion (F := W) j
      (ofPotentialEqObj e' (q.pullbackObj X))
      (ofPotentialEqObj e (tensorObj A (tensorObj (p.pullbackObj X) C))) (sideInclusion a c X) := by
    obtain ⟨k, hk, h⟩ := H X
    obtain rfl : k = sideInclusion a c X := LinearMap.ext hk
    exact h
  refine ⟨{ app X := (CategoryTheory.Quotient.functor _).map (H X.as).fst.hom
            naturality X X' f := ?_ }, fun X N => (H X.as).snd N⟩
  obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
  have e := IsConstantMap.hom_comp_eq (H X.as).fst (H X'.as).fst
    (f := (EquivariantFactorization.ofPotentialEq e').map (q.pullbackMap f))
    (g := j.pullbackMap ((EquivariantFactorization.ofPotentialEq e).map
      (tensorHom (𝟙 A) (tensorHom (p.pullbackMap f) (𝟙 C)))))
    (intertwines_sideInclusion ha c hf hc f)
  exact ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans
    ((congrArg (CategoryTheory.Quotient.functor _).map e.symm).trans
      ((CategoryTheory.Quotient.functor _).map_comp _ _))

end FurtherTheory
