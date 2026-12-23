/-
Multifusion 2-categories with identified centres, and families of multifusion 2-categories whose
centre is the category of super vector spaces.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centred
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.FreeModel

/-!
# Families of multifusion 2-categories

A faithful dominant functor `π : E ⥤ F` of symmetric multifusion categories gives a map of spectra
`Spec F ⟶ Spec E`.  A multifusion 2-category whose centres are identified with `π` is the same as a
family over `Spec E` of multifusion 2-categories with centre `sVect`, in which the simple summands
of the units are the points of `Spec F`.  This file defines both categories.

## Main definitions

* `FurtherProofs.MultifusionClassification.SuperMultifusion`: multifusion 2-categories with centre
  `sVect`, with the action of the parity and the points of their units.
* `FurtherProofs.MultifusionClassification.Identified`: multifusion 2-categories identified with
  `π`.
* `FurtherProofs.MultifusionClassification.Family`: families over a free model of `Spec E`.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

variable (k : Type u) [Field k]

/-! ### Multifusion 2-categories with centre `sVect` -/

/-- Multifusion 2-categories whose central endomorphisms are identified with `sVect`. -/
abbrev SuperMultifusion : Type (u + 1) := Centred k (SuperVec k).1

namespace SuperMultifusion

variable {k}

/-- Precomposition of the central functors with the parity of super vector spaces. -/
def parityAction : IdInvolution (SuperMultifusion k) where
  app X := ⟨(CentralCat.twist (parity k)).app X.toCentralCat,
    LinearGrayCat.Functor.isWeakEquivalence_id _⟩
  naturality Φ := Subtype.ext ((CentralCat.twist (parity k)).naturality Φ.1)
  square X := Subtype.ext ((CentralCat.twist (parity k)).square X.toCentralCat)

/-- The commutative algebra of 2-endomorphisms of the identity of the unit. -/
abbrev Unit (X : SuperMultifusion k) : Type u := End (𝟙_ (X.toCentralCat.toGrayCat.EndUnit 0))

/-- A character of the 2-endomorphisms of the identity of the unit, which is the same as a simple
summand of the unit. -/
structure Point (X : SuperMultifusion k) where
  /-- The linear form. -/
  toFun : X.Unit →ₗ[k] k
  /-- It is multiplicative. -/
  map_mul (a b : X.Unit) : toFun (a ≫ b) = toFun a * toFun b
  /-- It is unital. -/
  map_one : toFun (𝟙 _) = 1

/-- A strict functor on the 2-endomorphisms of the identity of the unit. -/
def unitMap {X Y : SuperMultifusion k} (Φ : X ⟶ Y) (a : X.Unit) : Y.Unit :=
  Functor.LaxMonoidal.ε (Φ.1.functor.endMap 0) ≫ (Φ.1.functor.endMap 0).map a ≫
    Functor.OplaxMonoidal.η (Φ.1.functor.endMap 0)

/-- The identity functor. -/
theorem unitMap_id (X : SuperMultifusion k) (a : X.Unit) : unitMap (𝟙 X) a = a :=
  (Category.id_comp _).trans (Category.comp_id _)

/-- A composite functor. -/
theorem unitMap_comp {X Y Z : SuperMultifusion k} (Φ : X ⟶ Y) (Ψ : Y ⟶ Z) (a : X.Unit) :
    unitMap (Φ ≫ Ψ) a = unitMap Ψ (unitMap Φ a) := by
  have h {X Y : SuperMultifusion k} (Φ : X ⟶ Y) :
    Functor.OplaxMonoidal.η (Φ.1.functor.endMap 0) = eqToHom (Φ.1.functor.endMap_id 0) := rfl
  change _ ≫ ((Φ.1 ≫ Ψ.1).functor.endMap 0).map a ≫ _ = _
  rw [CentralCat.endMap_comp_map]
  simp only [unitMap, h, LinearGrayCat.Functor.endMap_ε, Functor.map_comp, eqToHom_map,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

end SuperMultifusion

variable {k} {E F : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [SymmetricCategory E] [Category.{u} F] [Preadditive F] [Linear k F] [MonoidalCategory F]
  [SymmetricCategory F] (π : E ⥤ F) [π.Braided]

/-! ### Identified multifusion 2-categories -/

/-- A multifusion 2-category with an identification of its centres with `π`. -/
structure Identified where
  /-- The linear Gray monoid with its central functor. -/
  toCentralCat : CentralCat.{u, u} k (Fin 1) E
  /-- The identification. -/
  identification : Identification π toCentralCat

namespace Identified

variable {π}

/-- The morphisms are the weak equivalences over `E` that respect the identifications with `F`. -/
def IsMorphism {X Y : Identified (k := k) π} (Φ : X.toCentralCat ⟶ Y.toCentralCat) : Prop :=
  LinearGrayCat.Functor.IsWeakEquivalence Φ.functor ∧
    ∃ δ : X.identification.centre ⋙ Φ.functor.endMap 0 ≅ Y.identification.centre,
      NatTrans.IsMonoidal δ.hom ∧ ∀ e : E,
        (Φ.functor.endMap 0).map (X.identification.square.hom.app e) ≫ δ.hom.app (π.obj e) =
          (Φ.compat.iso 0).hom.app e ≫ Y.identification.square.hom.app e

/-- The identity functor is a morphism. -/
theorem isMorphism_id (X : Identified (k := k) π) : IsMorphism (𝟙 X.toCentralCat) := by
  refine ⟨LinearGrayCat.Functor.isWeakEquivalence_id _, Functor.rightUnitor X.identification.centre,
    ⟨?_, fun a b => ?_⟩, fun e => ?_⟩
  · rw [Functor.LaxMonoidal.comp_ε, LinearGrayCat.Functor.endMap_ε]
    exact (Category.comp_id _).trans (Category.id_comp _)
  · rw [Functor.LaxMonoidal.comp_μ, LinearGrayCat.Functor.endMap_μ]
    refine ((Category.comp_id _).trans (Category.id_comp _)).trans ?_
    exact ((congrArg (· ≫ _) (MonoidalCategory.id_tensorHom_id _ _)).trans
      (Category.id_comp _)).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Morphisms compose. -/
theorem IsMorphism.comp {X Y Z : Identified (k := k) π} {Φ : X.toCentralCat ⟶ Y.toCentralCat}
    {Ψ : Y.toCentralCat ⟶ Z.toCentralCat} (hΦ : IsMorphism Φ) (hΨ : IsMorphism Ψ) :
    IsMorphism (Φ ≫ Ψ) := by
  obtain ⟨h1, δ, hδ, h2⟩ := hΦ
  obtain ⟨h3, ε, hε, h4⟩ := hΨ
  let ζ := Functor.isoWhiskerLeft X.identification.centre (CentralCat.endMapCompIso Φ Ψ 0) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight δ (Ψ.functor.endMap 0) ≪≫ ε
  refine ⟨h1.comp h3, ζ, ?_, fun e => ?_⟩
  · dsimp only [ζ, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom]
    infer_instance
  · rw [CentralCat.endMap_comp_map, CentralCat.comp_app]
    simp only [ζ, CentralCat.endMapCompIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.associator_inv_app, eqToIso.hom, eqToHom_app,
      Category.assoc, Category.id_comp, eqToHom_trans_assoc, eqToHom_refl]
    have h5 := Functor.map_comp_assoc (Ψ.functor.endMap 0)
      ((Φ.functor.endMap 0).map (X.identification.square.hom.app e)) (δ.hom.app (π.obj e))
      (ε.hom.app (π.obj e))
    rw [h2, Functor.map_comp_assoc, h4] at h5
    exact (congrArg (eqToHom _ ≫ ·) h5.symm).trans ((Category.assoc _ _ _).trans
      (congrArg (eqToHom _ ≫ ·) (Category.assoc _ _ _))).symm

instance : Category (Identified (k := k) π) where
  Hom X Y := {Φ : X.toCentralCat ⟶ Y.toCentralCat // IsMorphism Φ}
  id X := ⟨𝟙 _, isMorphism_id X⟩
  comp Φ Ψ := ⟨Φ.1 ≫ Ψ.1, Φ.2.comp Ψ.2⟩
  id_comp Φ := Subtype.ext (Category.id_comp Φ.1)
  comp_id Φ := Subtype.ext (Category.comp_id Φ.1)
  assoc Φ Ψ Θ := Subtype.ext (Category.assoc Φ.1 Ψ.1 Θ.1)

end Identified

/-! ### Families -/

variable [π.Additive] [π.Linear k] (P : FreeModel k E)

/-- A family of multifusion 2-categories with centre `sVect` over a model of `Spec E`, equivariant
for the parity, in which the simple summands of the units are the points of the fibres of
`Spec F ⟶ Spec E`. -/
structure Family where
  /-- The functor. -/
  functor : P.Obj ⥤ SuperMultifusion k
  /-- It is equivariant. -/
  map_parity (p : P.Obj) : functor.map (P.parity.app p) =
    SuperMultifusion.parityAction.app (functor.obj p)
  /-- The simple summand of the unit of a point of `Spec F`. -/
  point {p : P.Obj} (x : CostructuredArrow (SuperFiberFunctor.restrict (k := k) π)
    (P.fiber.obj p)) : (functor.obj p).Point
  /-- These are all the simple summands, each once. -/
  point_eq_iff {p : P.Obj} (x y : CostructuredArrow (SuperFiberFunctor.restrict (k := k) π)
    (P.fiber.obj p)) : point x = point y ↔ Nonempty (x ⟶ y)
  /-- These are all the simple summands. -/
  exists_point {p : P.Obj} (χ : (functor.obj p).Point) : ∃ x, point x = χ
  /-- The points are natural. -/
  point_map {p q : P.Obj} (f : p ⟶ q) (x : CostructuredArrow
    (SuperFiberFunctor.restrict (k := k) π) (P.fiber.obj p)) (a : (functor.obj p).Unit) :
    (point ((CostructuredArrow.map (P.fiber.map f)).obj x)).toFun
      (SuperMultifusion.unitMap (functor.map f) a) = (point x).toFun a

namespace Family

variable {π P}

instance : Category (Family π P) where
  Hom D D' := {α : D.functor ⟶ D'.functor // ∀ (p : P.Obj) (x : CostructuredArrow
    (SuperFiberFunctor.restrict (k := k) π) (P.fiber.obj p)) (a : (D.functor.obj p).Unit),
      (D'.point x).toFun (SuperMultifusion.unitMap (α.app p) a) = (D.point x).toFun a}
  id D := ⟨𝟙 D.functor, fun _ x a => congrArg (D.point x).toFun (SuperMultifusion.unitMap_id _ a)⟩
  comp α β := ⟨α.1 ≫ β.1, fun p x a => (congrArg _ (SuperMultifusion.unitMap_comp _ _ a)).trans
    ((β.2 p x _).trans (α.2 p x a))⟩
  id_comp α := Subtype.ext (Category.id_comp α.1)
  comp_id α := Subtype.ext (Category.comp_id α.1)
  assoc α β γ := Subtype.ext (Category.assoc α.1 β.1 γ.1)

end Family

end FurtherProofs.MultifusionClassification
