/-
The structure of an endofunctor that inverts a half-braiding at the actions.
-/
import Canon.Lemmas.Bicategory.InverseSquareSymmetry
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.CrossJoin
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.UnitTriangles

/-!
# Inverses of half-braidings at the actions

Let `M` be a module 2-category over `C` and let `Y` be a half-braided object among the endofunctors
of `M` over the endofunctors of `M` over `C`. The half-braiding at the actions of the objects of `C`
inverts the structure `restData` of a module 2-functor over `C` on `Y`: on 1-morphisms, and at
tensor products of objects.

* `FurtherProofs.EmergentFermions.crossNat_id`,
  `FurtherProofs.EmergentFermions.legsComm_crossNat`: the naturality of the half-braiding at an
  identity in one variable.
* `FurtherProofs.EmergentFermions.isInverseSquare_crossNat`: the inverse on 1-morphisms.
* `FurtherProofs.EmergentFermions.isInverseSquare_crossJoin`: the inverse at tensor products.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Pseudofunctor (SpanCell)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₁} [Bicategory.{w₁, v₁} Q] {a b c d : Q}

/-- Two squares with identities between their legs agree. -/
theorem core_crossEqOfLegs {f : a ⟶ b} {u : a ⟶ c} {v : b ⟶ d} {g : c ⟶ d} {n m : f ≫ v ≅ u ≫ g}
    (h : LegsComm n m (𝟙 f) (𝟙 g)) : n = m := by
  ext
  simpa [LegsComm] using h.symm

/-- An identity next to an identity drops. -/
theorem core_crossDropFirst (x : a ⟶ b) : (λ_ x).inv ≫ 𝟙 (𝟙 a) ▷ x ≫ (λ_ x).hom = 𝟙 x := by
  simp

/-- A 2-morphism to an identity, next to an identity that drops. -/
theorem core_crossDropSecond {x : a ⟶ a} (η : x ⟶ 𝟙 a) :
    (ρ_ x).inv ≫ η ▷ 𝟙 a ≫ (λ_ (𝟙 a)).hom = η := by
  simp [unitors_equal]

/-- An identity passes to the other side and drops. -/
theorem core_crossTurn (x : a ⟶ b) :
    (ρ_ x).inv ≫ (ρ_ x ≪≫ (λ_ x).symm).hom ≫ 𝟙 (𝟙 a) ▷ x ≫ (λ_ x).hom = 𝟙 x := by
  simp

/-- An identity passes an identity and drops. -/
theorem core_crossTurnId (a : Q) : (λ_ (𝟙 a)).inv ≫ (λ_ (𝟙 a) ≪≫ (ρ_ (𝟙 a)).symm).hom ≫
    𝟙 (𝟙 a) ▷ 𝟙 a ≫ (λ_ (𝟙 a)).hom = 𝟙 _ := by
  simp [unitors_equal]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  (X : HalfBraided (OppEnd.monoidal k (evalModule k A))) {c c' : C} {m m' : M}

/-- The naturality of the half-braiding in both variables, at an identity of the acting object. -/
theorem crossNat_id (c : C) (x : m ⟶ m') : crossNat X (𝟙 c) x = crossObject X c x := by
  have h : SpanCell (crossSource X) A.act (crossSpan X (𝟙 c) x) (objectSpan X c x) (𝟙 _) (𝟙 _) :=
    ((spanCell_order X (𝟙 c) x).comp ((spanCell_exchange X (𝟙 c) x).comp
      (((actionSpan_id X c m).whiskerRight _).comp (SpanCell.leftUnitor_hom _)))).of_eq
      (Prod.ext (core_crossTurnId c) (core_crossTurn x))
      (Prod.ext (core_crossTurnId c) (core_crossTurn (X.obj.1.map x)))
  exact core_crossEqOfLegs (LegsComm.of_eq h ((crossSource X).map₂_id _) (A.act.map₂_id _))

/-- The naturality of the half-braiding in both variables, at an identity of the module. -/
theorem legsComm_crossNat (f : c ⟶ c') (m : M) :
    LegsComm (crossNat X f (𝟙 m)) (crossAction X f m) (𝟙 _)
      (A.actHomIso (Iso.refl f) (X.obj.1.mapId m)).hom := by
  have h : SpanCell (crossSource X) A.act (crossSpan X f (𝟙 m)) (actionSpan X f m) (𝟙 _)
      (𝟙 f ×ₘ (X.obj.1.mapId m).hom) :=
    ((spanCell_order X f (𝟙 m)).comp (((objectSpan_id X c m).whiskerRight _).comp
      (SpanCell.leftUnitor_hom _))).of_eq
      (Prod.ext (core_crossDropFirst f) (core_crossDropSecond (𝟙 (𝟙 m))))
      (Prod.ext (core_crossDropFirst f) (core_crossDropSecond (X.obj.1.mapId m).hom))
  exact LegsComm.of_eq h ((crossSource X).map₂_id _) rfl

/-- **The half-braiding at the actions inverts the structure on 1-morphisms.** -/
theorem isInverseSquare_crossNat (f : c ⟶ c') (x : m ⟶ m') :
    IsInverseSquare (restUnit X c m) (restUnit X c' m') ((restData X).χNat f x)
      (crossNat X f x) := by
  have h : SquareComm _ _ (restUnit X c m).hom (restUnit X c' m').hom :=
    (crossEquivalence X).counit.inv.as.naturality (f ×ₘ x)
  rw [naturality_id_eq_idNat', naturality_comp_eq_pasteNat] at h
  exact h

/-- The triangle identity of the half-braiding at the actions and its inverse. -/
theorem leftZigzag_crossUnit (c : C) (m : M) :
    leftZigzag (crossUnit X c m).hom (restUnit X c m).inv =
      (λ_ (crossApp X c m)).hom ≫ (ρ_ (crossApp X c m)).inv :=
  ((crossEquivalence X).appAdjunction (c, m)).left_triangle

/-- **The half-braiding at a tensor product of actions inverts the mate of the associativity
cell.** -/
theorem isInverseSquare_crossJoin (a b : C) (m : M) :
    IsInverseSquare
      (pasteUnit ((A.actBy a).mapUnitIso (restUnit X b m)) (restUnit X a (A.actObj b m)))
      (restUnit X (MC.tensorObj a b) m)
      (mateSquare (X.obj.1.toPseudofunctor.mapUnitIso (A.assocUnit a b m))
        (actCounit A a b (X.obj.1.obj m)) (restCell X a b m).symm)
      (crossJoin X a b m) :=
  IsInverseSquare.swap
    (ε := (pasteUnit ((A.actBy a).mapUnitIso (restUnit X b m)) (restUnit X a (A.actObj b m))).symm)
    (ε' := (restUnit X (MC.tensorObj a b) m).symm)
    (IsEquivalence.comp (isEquivalence_crossApp X a _)
      (Bicategory.isEquivalence_map (A.actBy a) (isEquivalence_crossApp X b m)))
    (leftZigzag_pasteUnit (leftZigzag_crossUnit X a _)
      (leftZigzag_mapUnitIso (A.actBy a) (leftZigzag_crossUnit X b m)))
    (leftZigzag_crossUnit X (MC.tensorObj a b) m)
    (isInverseSquare_mateSquare (Q := M)
      (leftZigzag_mapUnitIso X.obj.1.toPseudofunctor
        (leftZigzag_inv (ε := (actCounit A a b m).symm) (actAdjunction A a b m).right_triangle))
      (inverseCells_inverseCell _ _ _ (crossJoin X a b m)))

end FurtherProofs.EmergentFermions

end
