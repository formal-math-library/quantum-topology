/-
Families of multifusion 2-categories with a numbering of the simple summands of the units.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.NumberedFamilies
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Points.Character
import Mathlib.CategoryTheory.Elements

/-!
# Numberings of the simple summands of the units

Let the points of `Spec F` over a free model of `Spec E` be numbered.  Then a family of multifusion
2-categories with identified points is an equivariant functor with a natural bijection of the
numbers with the simple summands of the units.  So the families are the elements of a functor to
sets that inverts all morphisms.

## Main definitions

* `FurtherProofs.MultifusionClassification.PointNumbering`: the natural bijections.
* `FurtherProofs.MultifusionClassification.familyNumberings`: the functor.

## Main results

* `FurtherProofs.MultifusionClassification.isIso_pointNumberings_map`: it inverts all morphisms.
* `FurtherProofs.MultifusionClassification.areEquivalent_family_numberings`: the families are its
  elements.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k]

/-! ### The simple summands of the units -/

namespace SuperMultifusion

variable {X Y Z : SuperMultifusion k}

/-- A weak equivalence is multiplicative on the endomorphisms of the identity of the unit. -/
theorem unitMap_mul (Φ : X ⟶ Y) (a b : X.Unit) :
    unitMap Φ (a ≫ b) = unitMap Φ a ≫ unitMap Φ b := by
  simp [unitMap]

/-- A weak equivalence on the endomorphisms of the identity of the unit. -/
noncomputable def unitEquiv (Φ : X ⟶ Y) : X.Unit ≃ₗ[k] Y.Unit :=
  LinearEquiv.ofBijective
    { toFun := unitMap Φ
      map_add' := fun a b => by
        refine (congrArg (_ ≫ · ≫ _) ((Φ.1.functor.endMap 0).map_add (f := a) (g := b))).trans ?_
        rw [Preadditive.add_comp, Preadditive.comp_add]
        rfl
      map_smul' := fun r a => by
        refine (congrArg (_ ≫ · ≫ _) ((Φ.1.functor.endMap 0).map_smul r a)).trans ?_
        rw [Linear.smul_comp, Linear.comp_smul]
        rfl }
    ((Iso.homCongr (Functor.Monoidal.εIso (Φ.1.functor.endMap 0)).symm
      (Functor.Monoidal.εIso (Φ.1.functor.endMap 0)).symm).bijective.comp
        ((Functor.FullyFaithful.ofFullyFaithful (Φ.1.functor.endMap 0)).map_bijective _ _))

theorem unitEquiv_apply (Φ : X ⟶ Y) (a : X.Unit) : unitEquiv Φ a = unitMap Φ a := rfl

/-- A weak equivalence on the simple summands of the units. -/
noncomputable def Point.equiv (Φ : X ⟶ Y) : X.Point ≃ Y.Point where
  toFun χ :=
    { toFun := χ.toFun ∘ₗ (unitEquiv Φ).symm
      map_mul := fun a b => by
        obtain ⟨a, rfl⟩ := (unitEquiv Φ).surjective a
        obtain ⟨b, rfl⟩ := (unitEquiv Φ).surjective b
        have h : unitEquiv Φ a ≫ unitEquiv Φ b = unitEquiv Φ (a ≫ b) := (unitMap_mul Φ a b).symm
        rw [h]
        simp [χ.map_mul]
      map_one := by
        have h : 𝟙 _ = unitEquiv Φ (𝟙 _) := by simp [unitEquiv_apply, unitMap]
        rw [h]
        exact (congrArg χ.toFun ((unitEquiv Φ).symm_apply_apply _)).trans χ.map_one }
  invFun χ :=
    { toFun := χ.toFun ∘ₗ unitEquiv Φ
      map_mul := fun a b => by
        refine (congrArg χ.toFun (unitMap_mul Φ a b)).trans (χ.map_mul _ _)
      map_one := by
        refine (congrArg χ.toFun ?_).trans χ.map_one
        simp [unitEquiv_apply, unitMap] }
  left_inv χ := Point.ext_toFun fun a => by simp
  right_inv χ := Point.ext_toFun fun a => by simp

theorem Point.equiv_toFun (Φ : X ⟶ Y) (χ : X.Point) (a : X.Unit) :
    (Point.equiv Φ χ).toFun (unitMap Φ a) = χ.toFun a :=
  congrArg χ.toFun ((unitEquiv Φ).symm_apply_apply a)

end SuperMultifusion

/-! ### Numbered simple summands -/

variable {E F : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] [Category.{u} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [SymmetricCategory F] {π : E ⥤ F} [π.Braided] [π.Additive] [π.Linear k]
  {P : FreeModel k E} (N : Numbering π P)

/-- A natural bijection of the numbers of the points over a model with the simple summands of the
units of a family. -/
@[ext]
structure PointNumbering (D : P.Obj ⥤ SuperMultifusion k) where
  /-- The bijections. -/
  equiv (p : P.Obj) : Fin ((N.sheets.obj p).last + 1) ≃ (D.obj p).Point
  /-- They are natural. -/
  equiv_map {p q : P.Obj} (f : p ⟶ q) (i : Fin ((N.sheets.obj p).last + 1)) (a : (D.obj p).Unit) :
    (equiv q (Equiv.toFun (N.sheets.map f) i)).toFun (SuperMultifusion.unitMap (D.map f) a) =
      (equiv p i).toFun a

variable {N}

/-- Numberings are moved along weak equivalences. -/
noncomputable def PointNumbering.map {D D' : P.Obj ⥤ SuperMultifusion k} (α : D ⟶ D')
    (σ : PointNumbering N D) : PointNumbering N D' where
  equiv p := (σ.equiv p).trans (SuperMultifusion.Point.equiv (α.app p))
  equiv_map {p q} f i a := by
    obtain ⟨a, rfl⟩ := (SuperMultifusion.unitEquiv (α.app p)).surjective a
    rw [SuperMultifusion.unitEquiv_apply, ← SuperMultifusion.unitMap_comp, ← α.naturality,
      SuperMultifusion.unitMap_comp]
    refine (SuperMultifusion.Point.equiv_toFun _ _ _).trans ((σ.equiv_map f i a).trans ?_)
    exact (SuperMultifusion.Point.equiv_toFun _ _ _).symm

theorem PointNumbering.map_toFun {D D' : P.Obj ⥤ SuperMultifusion k} (α : D ⟶ D')
    (σ : PointNumbering N D) (p : P.Obj) (i : Fin ((N.sheets.obj p).last + 1))
    (a : (D.obj p).Unit) : ((σ.map α).equiv p i).toFun (SuperMultifusion.unitMap (α.app p) a) =
      (σ.equiv p i).toFun a :=
  SuperMultifusion.Point.equiv_toFun _ _ _

/-- A numbering is determined by the values of its points. -/
theorem PointNumbering.ext_toFun {D : P.Obj ⥤ SuperMultifusion k} {σ τ : PointNumbering N D}
    (h : ∀ p i a, (σ.equiv p i).toFun a = (τ.equiv p i).toFun a) : σ = τ :=
  PointNumbering.ext (funext fun p => Equiv.ext fun i =>
    SuperMultifusion.Point.ext_toFun (h p i))

/-- A moved numbering is determined by the values of its points on the image. -/
theorem PointNumbering.map_eq_iff {D D' : P.Obj ⥤ SuperMultifusion k} (α : D ⟶ D')
    (σ : PointNumbering N D) (τ : PointNumbering N D') : σ.map α = τ ↔ ∀ p i a,
      (τ.equiv p i).toFun (SuperMultifusion.unitMap (α.app p) a) = (σ.equiv p i).toFun a := by
  refine ⟨fun h p i a => h ▸ σ.map_toFun α p i a, fun h => PointNumbering.ext_toFun fun p i a => ?_⟩
  obtain ⟨a, rfl⟩ := (SuperMultifusion.unitEquiv (α.app p)).surjective a
  exact (σ.map_toFun α p i a).trans (h p i a).symm

variable (N)

/-- The numberings of the simple summands of the units, as a functor. -/
noncomputable def pointNumberings : (P.Obj ⥤ SuperMultifusion k) ⥤ Type u where
  obj D := PointNumbering N D
  map α := ↾PointNumbering.map α
  map_id D := by
    refine ConcreteCategory.hom_ext _ _ fun (σ : PointNumbering N _) => ?_
    refine (σ.map_eq_iff (𝟙 D) σ).2 fun p i a => ?_
    rw [NatTrans.id_app, SuperMultifusion.unitMap_id]
  map_comp α β := by
    refine ConcreteCategory.hom_ext _ _ fun (σ : PointNumbering N _) => ?_
    refine (σ.map_eq_iff (α ≫ β) ((σ.map α).map β)).2 fun p i a => ?_
    rw [NatTrans.comp_app, SuperMultifusion.unitMap_comp, PointNumbering.map_toFun,
      PointNumbering.map_toFun]

/-- Weak equivalences move the numberings bijectively. -/
theorem isIso_pointNumberings_map {D D' : P.Obj ⥤ SuperMultifusion k} (α : D ⟶ D') :
    IsIso ((pointNumberings N).map α) := by
  refine (isIso_iff_bijective _).2 ⟨fun (σ τ : PointNumbering N D) h => ?_,
    fun (τ : PointNumbering N D') => ?_⟩
  · have h' := (σ.map_eq_iff α _).1 h
    exact PointNumbering.ext_toFun fun p i a => (h' p i a).symm.trans (τ.map_toFun α p i a)
  · let σ : PointNumbering N D :=
      { equiv := fun p => (τ.equiv p).trans (SuperMultifusion.Point.equiv (α.app p)).symm
        equiv_map := fun {p q} f i a => by
          refine Eq.trans ?_ (τ.equiv_map f i (SuperMultifusion.unitMap (α.app p) a))
          rw [← SuperMultifusion.unitMap_comp, ← α.naturality, SuperMultifusion.unitMap_comp]
          rfl }
    exact ⟨σ, (σ.map_eq_iff α τ).2 fun p i a => rfl⟩

/-- The numberings of the equivariant families. -/
noncomputable abbrev familyNumberings :
    AsSmall.{u + 1} (EquivariantFunctor P.parity (SuperMultifusion.parityAction (k := k))) ⥤
      Type u :=
  AsSmall.down ⋙ ObjectProperty.ι _ ⋙ pointNumberings N

/-- A family over a numbered model is an equivariant functor with a numbering of the simple summands
of the units. -/
noncomputable def toFamilyNumberings : Family π P ⥤ (familyNumberings N).Elements where
  obj D := ⟨⟨⟨D.functor, D.map_parity⟩⟩, ⟨D.number N, D.number_map N⟩⟩
  map {D D'} α := ⟨⟨ObjectProperty.homMk α.1⟩, (PointNumbering.map_eq_iff _ _ _).2 fun p i =>
    α.2 p (N.point i)⟩

instance : (toFamilyNumberings N).Faithful where
  map_injective h := Subtype.ext (congrArg (fun t => t.1.down.hom) h)

instance : (toFamilyNumberings N).Full where
  map_surjective {D D'} g := by
    have h := (PointNumbering.map_eq_iff (D := D.functor) (D' := D'.functor) g.1.down.hom
      ⟨D.number N, D.number_map N⟩ ⟨D'.number N, D'.number_map N⟩).1 g.2
    refine ⟨⟨g.1.down.hom, fun p x a => ?_⟩, rfl⟩
    obtain ⟨i, hi⟩ := N.exists_hom x
    rw [(D.point_eq_iff _ _).2 hi, (D'.point_eq_iff _ _).2 hi]
    exact h p i a

instance : (toFamilyNumberings N).EssSurj where
  mem_essImage := by
    rintro ⟨⟨K⟩, (σ : PointNumbering N K.obj)⟩
    choose ι hι using fun p => N.exists_hom (p := p)
    have h1 {t : SuperFiberFunctor k E} {x y : CostructuredArrow
        (SuperFiberFunctor.restrict (k := k) π) t} (f : x ⟶ y) : Nonempty (y ⟶ x) :=
      ⟨CostructuredArrow.homMk (Groupoid.inv f.left) (by
        rw [← cancel_epi ((SuperFiberFunctor.restrict (k := k) π).map f.left),
          ← Functor.map_comp_assoc]
        simp)⟩
    have hι' {p : P.Obj} {x : CostructuredArrow (SuperFiberFunctor.restrict (k := k) π)
        (P.fiber.obj p)} {i : Fin ((N.sheets.obj p).last + 1)} (f : x ⟶ N.point i) : ι p x = i :=
      (N.eq_of_hom ((h1 f).some ≫ (hι _ x).some)).symm
    let D : Family π P :=
      { functor := K.obj
        map_parity := K.property
        point := fun {p} x => σ.equiv p (ι p x)
        point_eq_iff := fun {p} x y => by
          rw [(σ.equiv p).apply_eq_iff_eq]
          refine ⟨fun h => ?_, fun ⟨f⟩ => hι' (f ≫ (hι _ y).some)⟩
          exact ⟨(hι _ x).some ≫ eqToHom (congrArg _ h) ≫ (h1 (hι _ y).some).some⟩
        exists_point := fun {p} χ => ⟨N.point ((σ.equiv p).symm χ), by
          rw [hι' (𝟙 _), Equiv.apply_symm_apply]⟩
        point_map := fun {p q} f x a => by
          rw [hι' ((CostructuredArrow.map (P.fiber.map f)).map (hι _ x).some ≫
              (N.nonempty_map f (ι p x)).some)]
          exact σ.equiv_map f (ι p x) a }
    refine ⟨D, ⟨eqToIso (congrArg (Sigma.mk _) ?_)⟩⟩
    exact PointNumbering.ext_toFun fun p i a => congrArg (fun j => (σ.equiv p j).toFun a)
      (hι' (𝟙 (N.point i)))

/-- **Families over a numbered model are equivariant functors with a numbering** of the simple
summands of the units. -/
theorem areEquivalent_family_numberings :
    AreEquivalent (nerve (Family π P)) (nerve (familyNumberings N).Elements) :=
  have := (⟨inferInstance, inferInstance, inferInstance⟩ : (toFamilyNumberings N).IsEquivalence)
  areEquivalent_nerve.{max 1 u, u + 1} (toFamilyNumberings N)

end FurtherProofs.MultifusionClassification
