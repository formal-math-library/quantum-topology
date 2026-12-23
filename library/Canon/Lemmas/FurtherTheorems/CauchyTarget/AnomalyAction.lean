/-
The action of the anomaly on the cylinder on the objects of a modular category.
-/
import Canon.Lemmas.BordismPresentation.Signature.Algebra.RootedCategory
import Canon.Lemmas.BordismPresentation.Signature.AnomalyLoop

/-!
# The action of the anomaly on the cylinder

The anomaly on the cylinder of a modular object of finite semisimple categories passes the
multiplication, so it acts on `x ⊗ y` as it acts on `x`.  If the unit object is simple, it acts on
all objects by one scalar, the root of the anomaly of the category.

* `FurtherTheorems.CauchyTarget.app_bubble_twist_mulObj`: the action on a product.
* `FurtherTheorems.CauchyTarget.app_bubble_twist_of_simple`: the root of the anomaly.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory TensorCat FinSemisimpleLinCat DeligneSymMonBicat
open BordismPresentation.Planar BordismPresentation.Signature

namespace FurtherTheorems.CauchyTarget

section Loop

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k}

/-- The component of a pair of loops at a pure tensor. -/
theorem app_pairLoop_pure (a b : 𝟙 A ⟶ 𝟙 A) (x y : A) :
    (NatTrans.app (pairLoop V.monoidal.toTensorAssociator a b) (V.box.pure x y) :
      V.box.pure x y ⟶ V.box.pure x y) = V.box.pureHom (NatTrans.app a x) (NatTrans.app b y) := by
  refine (congrArg₂ (· ≫ ·) (V.app_tensorIdIso_inv_pure x y)
    (congrArg₂ (· ≫ ·) (V.app_map₂_pure a b x y) (V.app_tensorIdIso_pure x y))).trans ?_
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  exact Category.comp_id _

variable {m : V.monoidal.tensorObj A A ⟶ A} {w : 𝟙 A ⟶ 𝟙 A}

/-- A loop which passes a 1-cell `m : A ⊗ A → A` onto the first wire acts on `m (x ⊠ y)` as it acts
on `x`. -/
theorem app_mulObj_of_outLoop
    (hw : outLoop m w = inLoop (pairLoop V.monoidal.toTensorAssociator w (𝟙 _)) m) (x y : A) :
    (NatTrans.app w (V.mulObj m x y) : V.mulObj m x y ⟶ V.mulObj m x y) =
      V.mulHom m (NatTrans.app w x) (𝟙 y) := by
  have h := congrArg (fun t => NatTrans.app t (V.box.pure x y)) hw
  refine (((Category.id_comp _).trans (Category.comp_id _)).symm.trans h).trans
    (((Category.id_comp _).trans (Category.comp_id _)).trans ?_)
  exact congrArg m.functor.map (app_pairLoop_pure w (𝟙 _) x y)

/-- A loop which acts on an object by a scalar acts on isomorphic objects by this scalar. -/
theorem app_eq_smul_of_iso {x y : A} (φ : x ≅ y) {a : k}
    (h : (NatTrans.app w x : x ⟶ x) = a • 𝟙 x) : (NatTrans.app w y : y ⟶ y) = a • 𝟙 y := by
  have hφ : (a • 𝟙 x) ≫ φ.hom = φ.hom ≫ (a • 𝟙 y) := by simp
  exact (cancel_epi φ.hom).1 ((NatTrans.naturality w φ.hom).trans
    ((congrArg (· ≫ φ.hom) h).trans hφ))

/-- A loop which passes the multiplication and acts on the unit object by a scalar acts on every
object by this scalar. -/
theorem app_eq_smul_of_outLoop {e : V.monoidal.tensorUnit.unit ⟶ A}
    (hw : outLoop m w = inLoop (pairLoop V.monoidal.toTensorAssociator w (𝟙 _)) m)
    (l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A) {a : k}
    (ha : (NatTrans.app w (e.functor.obj V.unitObj) :
      e.functor.obj V.unitObj ⟶ e.functor.obj V.unitObj) = a • 𝟙 _) (y : A) :
    (NatTrans.app w y : y ⟶ y) = a • 𝟙 y := by
  have h := BordismPresentation.CategoryOfModularObject.pureHom_smul_id (V := V) a 1
    (e.functor.obj V.unitObj) y
  rw [one_smul, mul_one] at h
  exact app_eq_smul_of_iso (V.leftUnitObj m e l y) <|
    (app_mulObj_of_outLoop hw _ y).trans <| (congrArg (V.mulHom m · (𝟙 y)) ha).trans <|
      (congrArg m.functor.map h).trans <|
        (m.functor.map_smul _ _).trans (congrArg _ (m.functor.map_id _))

/-- The anomaly on the cylinder acts on a product `m (x ⊠ y)` as it acts on `x`. -/
theorem app_bubble_twist_mulObj {D : ModularObjectData V.toSymMonBicat} (hD : D.IsRibbon) :
    let A : FinSemisimpleLinCat.{w, v, u} k := D.obj
    let m : V.monoidal.tensorObj A A ⟶ A := D.mul
    let ξ : 𝟙 A ⟶ 𝟙 A := D.bubble D.twist.hom (𝟙 _)
    ∀ x y : A, (NatTrans.app ξ (V.mulObj m x y) : V.mulObj m x y ⟶ V.mulObj m x y) =
      V.mulHom m (NatTrans.app ξ x) (𝟙 y) :=
  app_mulObj_of_outLoop (outLoop_mul_bubble_twist hD)

end Loop

variable {k : Type} [Field k] [IsAlgClosed k] {V : DeligneSymMonBicat.{0, 0, u} k}

/-- For a modular category with simple unit object the anomaly on the cylinder acts on every object
by the root of the anomaly. -/
theorem app_bubble_twist_of_simple {D : ModularObjectData V.toSymMonBicat} (hD : D.IsRibbon)
    {Q : AnomalyRootedModularCat.{0, 0, u} k} (hQ : IsRootedCategoryOfData V D Q)
    (hs : Simple (𝟙_ Q.carrier)) {a : k} (ha : ∀ s, Q.root s = a) :
    let A : FinSemisimpleLinCat.{0, 0, u} k := D.obj
    let ξ : 𝟙 A ⟶ 𝟙 A := D.bubble D.twist.hom (𝟙 _)
    ∀ y : A, (NatTrans.app ξ y : y ⟶ y) = a • 𝟙 y := by
  intro A ξ
  obtain ⟨(E : Q.carrier ≌ A), _, _, ⟨_, _, _, ε, _⟩, -, hr⟩ := hQ
  let i : (Subobject.mk (𝟙 (𝟙_ Q.carrier)) : Q.carrier) ≅ 𝟙_ Q.carrier :=
    Subobject.underlyingIso (𝟙 _)
  have h := hr ⟨_, Simple.of_iso i⟩
  rw [ha] at h
  exact app_eq_smul_of_outLoop (outLoop_mul_bubble_twist hD) D.leftUnit
    (app_eq_smul_of_iso (E.functor.mapIso i ≪≫ ε) h)

end FurtherTheorems.CauchyTarget
