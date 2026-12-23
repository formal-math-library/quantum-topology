/-
The actions of tensor products and of the unit on the endomorphisms of an object of a linear Gray
category.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Along
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Composite
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Dual

/-!
# The actions of tensor products and of the unit

A linear Gray category over `E` has an action `centralAct X x : E ⥤ (x ⟶ x)` on the endomorphisms of
each object.  It is monoidal, and the morphisms over `E` respect this.

* `FurtherProofs.MultifusionClassification.actMul`: the action of a tensor product.
* `FurtherProofs.MultifusionClassification.map_actMul`,
  `FurtherProofs.MultifusionClassification.map_centralActUnit`: morphisms over `E` respect them.
* `FurtherProofs.MultifusionClassification.actMul_restricted`,
  `FurtherProofs.MultifusionClassification.centralActUnit_restricted`: the actions after
  restriction.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory HigherFusion TensorCat
open Functor.LaxMonoidal

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {X Y : CentralCat.{w, u} k ι E} {i j : ι}

/-- The action of a tensor product. -/
def actMul (X : CentralCat.{w, u} k ι E) (x : X.toGrayCat.hom i j) (a b : E) :
    (centralAct X x).obj a ≫ (centralAct X x).obj b ≅ (centralAct X x).obj (a ⊗ b) :=
  Functor.Monoidal.μIso (X.central.fn i ⋙ X.toGrayCat.actRight x) a b

/-- The action of a tensor product as a cell. -/
theorem cell_actMul (x : X.toGrayCat.hom i j) (a b : E) : cell (actMul X x a b).hom =
    cell ((X.toGrayCat.actRight x).map (μ (X.central.fn i) a b)) :=
  cell_eqToHom_comp (X.toGrayCat.actRight_comp x _ _).symm _

/-- The isomorphism between the actions as a cell. -/
theorem cell_centralActIso (Φ : X ⟶ Y) (x : X.toGrayCat.hom i j) (a : E) :
    cell ((centralActIso Φ x).hom.app a) =
      cell ((Y.toGrayCat.actRight (Φ.functor.obj i j x)).map ((Φ.compat.iso i).hom.app a)) :=
  (congrArg cell (centralActIso_hom_app Φ x a)).trans (cell_eqToHom_comp _ _)

/-- A morphism over `E` respects the actions of tensor products. -/
theorem map_actMul (Φ : X ⟶ Y) (x : X.toGrayCat.hom i j) (a b : E) :
    ((Φ.functor.fn i j).map x x).map (actMul X x a b).hom ≫ (centralActIso Φ x).hom.app (a ⊗ b) =
      eqToHom ((Φ.functor.fn i j).map_comp _ _) ≫
        Bicategory.whiskerRight ((centralActIso Φ x).hom.app a) _ ≫
          Bicategory.whiskerLeft _ ((centralActIso Φ x).hom.app b) ≫
            (actMul Y (Φ.functor.obj i j x) a b).hom := by
  let R := Y.toGrayCat.actRight (Φ.functor.obj i j x)
  let K := Φ.functor.endMap i
  let m : (X.central.fn i).obj a ≫ (X.central.fn i).obj b ⟶ (X.central.fn i).obj (a ⊗ b) :=
    μ (X.central.fn i) a b
  let m' : (Y.central.fn i).obj a ≫ (Y.central.fn i).obj b ⟶ (Y.central.fn i).obj (a ⊗ b) :=
    μ (Y.central.fn i) a b
  let v (c : E) : K.obj ((X.central.fn i).obj c) ⟶ (Y.central.fn i).obj c :=
    (Φ.compat.iso i).hom.app c
  have h₁ : K.map m ≫ v (a ⊗ b) = eqToHom (Φ.functor.endMap_comp i _ _) ≫
      Bicategory.whiskerRight (v a) _ ≫ Bicategory.whiskerLeft _ (v b) ≫ m' := by
    have h := (Φ.compat.isMonoidal i).tensor a b
    rw [comp_μ, LinearGrayCat.Functor.endMap_μ, Category.assoc, MonoidalCategory.tensorHom_def,
      Category.assoc] at h
    refine Eq.trans ?_ (congrArg (eqToHom (Φ.functor.endMap_comp i _ _) ≫ ·) h)
    exact ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)).symm
  have h₂ : cell (((Φ.functor.fn i j).map x x).map (actMul X x a b).hom) =
      cell (R.map (K.map m)) := by
    have h := Functor.congr_hom (Φ.functor.actRight_comp_fn x) m
    refine Eq.trans ?_ ((congrArg cell h).trans
      ((cell_eqToHom_comp _ _).trans (cell_comp_eqToHom _ _)))
    refine (congrArg cell (((Φ.functor.fn i j).map x x).map_comp
      (eqToHom (X.toGrayCat.actRight_comp x _ _).symm) ((X.toGrayCat.actRight x).map m))).trans ?_
    rw [eqToHom_map]
    exact cell_eqToHom_comp _ _
  have h₃ : cell (R.map (Bicategory.whiskerRight (v a) (K.obj ((X.central.fn i).obj b)))) =
      cell (Bicategory.whiskerRight ((centralActIso Φ x).hom.app a)
        (((Φ.functor.fn i j).map x x).obj ((centralAct X x).obj b))) := by
    rw [actRight_map_whiskerRight, cell_eqToHom_comp, cell_comp_eqToHom]
    exact cell_whiskerRight (cell_centralActIso Φ x a).symm (congrArg arr
      (Functor.congr_obj (Φ.functor.actRight_comp_fn x) ((X.central.fn i).obj b))).symm
  have h₄ : cell (R.map (Bicategory.whiskerLeft ((Y.central.fn i).obj a) (v b))) =
      cell (Bicategory.whiskerLeft ((centralAct Y (Φ.functor.obj i j x)).obj a)
        ((centralActIso Φ x).hom.app b)) := by
    rw [actRight_map_whiskerLeft, cell_eqToHom_comp, cell_comp_eqToHom]
    exact cell_whiskerLeft rfl (cell_centralActIso Φ x b).symm
  apply eq_of_cell
  refine (cell_comp h₂ (cell_centralActIso Φ x (a ⊗ b))).trans ?_
  refine (congrArg cell (R.map_comp (K.map m) (v (a ⊗ b)))).symm.trans
    ((congrArg (fun t => cell (R.map t)) h₁).trans ?_)
  rw [R.map_comp, R.map_comp, R.map_comp, eqToHom_map, cell_eqToHom_comp, cell_eqToHom_comp]
  exact cell_comp h₃ (cell_comp h₄ (cell_actMul _ a b).symm)

/-- The action of the unit as a cell. -/
theorem cell_centralActUnit (x : X.toGrayCat.hom i j) : cell (centralActUnit X x).hom =
    cell ((X.toGrayCat.actRight x).map (ε (X.central.fn i))) :=
  cell_eqToHom_comp (actRight_obj_id x).symm _

/-- A morphism over `E` respects the actions of the unit. -/
theorem map_centralActUnit (Φ : X ⟶ Y) (x : X.toGrayCat.hom i j) :
    ((Φ.functor.fn i j).map x x).map (centralActUnit X x).hom ≫
        (centralActIso Φ x).hom.app (𝟙_ E) =
      eqToHom ((Φ.functor.fn i j).map_id x) ≫ (centralActUnit Y (Φ.functor.obj i j x)).hom := by
  let R := Y.toGrayCat.actRight (Φ.functor.obj i j x)
  let K := Φ.functor.endMap i
  have h₁ : cell (((Φ.functor.fn i j).map x x).map (centralActUnit X x).hom) =
      cell (R.map (K.map (ε (X.central.fn i)))) := by
    have h := Functor.congr_hom (Φ.functor.actRight_comp_fn x) (ε (X.central.fn i))
    refine Eq.trans ?_ ((congrArg cell h).trans
      ((cell_eqToHom_comp _ _).trans (cell_comp_eqToHom _ _)))
    refine (congrArg cell (((Φ.functor.fn i j).map x x).map_comp
      (eqToHom (actRight_obj_id x).symm) ((X.toGrayCat.actRight x).map (ε _)))).trans ?_
    rw [eqToHom_map]
    exact cell_eqToHom_comp _ _
  have h₂ := (Φ.compat.isMonoidal i).unit
  rw [comp_ε, LinearGrayCat.Functor.endMap_ε, Category.assoc] at h₂
  apply eq_of_cell
  refine (cell_comp h₁ (cell_centralActIso Φ x (𝟙_ E))).trans ?_
  refine (congrArg cell (R.map_comp (K.map (ε (X.central.fn i))) _)).symm.trans ?_
  rw [cell_eqToHom_comp, cell_centralActUnit, ← h₂]
  refine ((congrArg cell (R.map_comp _ _)).trans ?_).symm
  rw [eqToHom_map]
  exact cell_eqToHom_comp _ _

/-- The action of a tensor product after restriction. -/
theorem actMul_restricted {E' : Type u₂} [Category.{v₂} E'] [Preadditive E'] [Linear k E']
    [MonoidalCategory E'] [BraidedCategory E'] (t : E ⥤ E') [t.Braided] [t.Additive] [t.Linear k]
    (Y : CentralCat.{w, u} k ι E') (x : Y.toGrayCat.hom i j) (a b : E) :
    (actMul (restricted t Y) x a b).hom =
      (actMul Y x (t.obj a) (t.obj b)).hom ≫ (centralAct Y x).map (μ t a b) :=
  (congrArg (μ (Y.toGrayCat.actRight x) _ _ ≫ ·)
    ((Y.toGrayCat.actRight x).map_comp (μ (Y.central.fn i) _ _) _)).trans
      (Category.assoc _ _ _).symm

/-- The action of the unit after restriction. -/
theorem centralActUnit_restricted {E' : Type u₂} [Category.{v₂} E'] [Preadditive E'] [Linear k E']
    [MonoidalCategory E'] [BraidedCategory E'] (t : E ⥤ E') [t.Braided] [t.Additive] [t.Linear k]
    (Y : CentralCat.{w, u} k ι E') (x : Y.toGrayCat.hom i j) :
    (centralActUnit (restricted t Y) x).hom =
      (centralActUnit Y x).hom ≫ (centralAct Y x).map (ε t) :=
  (congrArg (ε (Y.toGrayCat.actRight x) ≫ ·)
    ((Y.toGrayCat.actRight x).map_comp (ε (Y.central.fn i)) _)).trans (Category.assoc _ _ _).symm

end FurtherProofs.MultifusionClassification
