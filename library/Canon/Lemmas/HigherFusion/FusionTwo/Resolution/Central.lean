import Canon.HigherFusion.FusionTwo.Classification.Multifusion.Central
import Canon.Lemmas.HigherFusion.FusionTwo.Resolution.Extension

/-!
# Resolutions and central functors

The functor of values and the extension of strict functors respect central functors.

## Main definitions

* `HigherFusion.CentralCat.counit X`: the functor of values, over `E`.
* `HigherFusion.CentralCat.extend f`: the extension of a morphism from a resolution.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory

namespace HigherFusion.LinearGrayCat

open FurtherProofs (Cells)

variable {k : Type w} [Field k] {ι : Type} {D D' : LinearGrayCat.{w, u} k ι}
  (F : D.resolution.left ⟶ D') {i j : ι}

/-- The value of the image of an endomorphism of the empty word. -/
theorem endMap_extend_obj (z : D.resolution.left.EndUnit i) :
    ((Functor.endMap (extend F) i).obj z).1 = (Functor.endMap F i).obj z :=
  (Functor.congr_obj (Functor.endMap_comp_eq (extend F) (counit D') i) z).symm

theorem elt_endMap_extend {z z' : D.resolution.left.EndUnit i} (θ : z ⟶ z') :
    Word.elt ((Functor.endMap (extend F) i).map θ) = Cells.cell ((Functor.endMap F i).map θ) :=
  (congrArg (Cells.mapFun (Functor.fn (counit D') i i)) (Cells.cell_endMap (extend F) θ)).trans
    (Cells.cell_endMap F θ).symm

section Lift

variable {C : Type u₂} [Category.{v₂} C] {P : C ⥤ D.resolution.left.EndUnit i}
  {P' : C ⥤ D'.EndUnit i}
  (α : P ⋙ Functor.endMap F i ≅ P')

/-- The component of a lifted isomorphism. -/
def liftApp (c : C) :
    (Functor.endMap (extend F) i).obj (P.obj c) ≅ (endSection D' i).obj (P'.obj c) :=
  isoMk (eqToIso (endMap_extend_obj F (P.obj c)) ≪≫ α.app c)

theorem elt_liftApp (c : C) : Word.elt (liftApp F α c).hom = Cells.cell (α.hom.app c) :=
  (Cells.cell_comp _ _).trans ((congrArg (· * _)
    (Cells.cell_eqToHom (endMap_extend_obj F (P.obj c)))).trans (one_mul _))

/-- An isomorphism of functors to the endomorphisms of a unit, on the resolution. -/
def liftIso : P ⋙ Functor.endMap (extend F) i ≅ P' ⋙ endSection D' i :=
  NatIso.ofComponents (liftApp F α) fun {c d} a => by
    refine Word.ext_elt ((Word.elt_comp _ _).trans (Eq.trans ?_ (Word.elt_comp _ _).symm))
    refine (congrArg₂ (· * ·) (elt_endMap_extend F _) (elt_liftApp F α d)).trans (Eq.trans ?_
      (congrArg (· * _) (elt_liftApp F α c)).symm)
    exact (Cells.cell_comp _ _).symm.trans ((congrArg Cells.cell (α.hom.naturality a)).trans
      (Cells.cell_comp _ _))

theorem elt_liftIso (c : C) : Word.elt ((liftIso F α).hom.app c) = Cells.cell (α.hom.app c) :=
  elt_liftApp F α c

variable [MonoidalCategory C] [P.LaxMonoidal] [P'.LaxMonoidal]

/-- A lifted isomorphism is monoidal if the given one is. -/
theorem isMonoidal_liftIso (h : NatTrans.IsMonoidal α.hom) :
    NatTrans.IsMonoidal (liftIso F α).hom where
  unit := by
    rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, LinearGrayCat.Functor.endMap_ε,
      Category.assoc]
    have h' := congrArg Cells.cell h.unit
    rw [Functor.LaxMonoidal.comp_ε, LinearGrayCat.Functor.endMap_ε, Category.assoc] at h'
    have h'' := ((Cells.cell_comp _ _).trans (congrArg₂ (· * ·) (Cells.cell_eqToHom _)
      (Cells.cell_comp _ _))).symm.trans h'
    refine Word.ext_elt (((Word.elt_comp _ _).trans (congrArg₂ (· * ·) (Word.elt_eqToHom _)
      ((Word.elt_comp _ _).trans (congrArg₂ (· * ·) (elt_endMap_extend F _)
        (elt_liftIso F α _))))).trans (Eq.trans ?_ (Word.elt_comp _ _).symm))
    exact h''.trans ((one_mul _).symm.trans (congrArg (· * _) (Cells.cell_id _).symm))
  tensor X Y := by
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, LinearGrayCat.Functor.endMap_μ,
      Category.assoc, MonoidalCategory.tensorHom_def]
    have h' := congrArg Cells.cell (h.tensor X Y)
    rw [Functor.LaxMonoidal.comp_μ, LinearGrayCat.Functor.endMap_μ, Category.assoc,
      MonoidalCategory.tensorHom_def] at h'
    have h'' := ((Cells.cell_comp _ _).trans (congrArg₂ (· * ·) (Cells.cell_eqToHom _)
      (Cells.cell_comp _ _))).symm.trans (h'.trans ((Cells.cell_comp _ _).trans
        (congrArg (· * _) ((Cells.cell_comp _ _).trans (congrArg₂ (· * ·)
          (Cells.right_cell _ _).symm (Cells.left_cell _ _).symm)))))
    refine Word.ext_elt (((Word.elt_comp _ _).trans (congrArg₂ (· * ·) (Word.elt_eqToHom _)
      ((Word.elt_comp _ _).trans (congrArg₂ (· * ·) (elt_endMap_extend F _)
        (elt_liftIso F α _))))).trans (h''.trans (Eq.trans ?_
          ((Word.elt_comp _ _).trans (congrArg₂ (· * ·) ((Word.elt_comp _ _).trans
            (congrArg₂ (· * ·) (Word.elt_whiskerRight _ _) (Word.elt_whiskerLeft _ _)))
              (Word.elt_comp _ _))).symm)))
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (congrArg₂ (fun p s => Cells.right p s) (endMap_extend_obj F _) (elt_liftIso F α X)).symm
      (congrArg _ (elt_liftIso F α Y)).symm)
      ((congrArg (· * _) (Cells.cell_id _)).trans (one_mul _)).symm

end Lift

section Value

variable {C : Type u₂} [Category.{v₂} C] (P : C ⥤ D.EndUnit i)

/-- The values of endomorphisms of the empty word. -/
def valueIso : (P ⋙ endSection D i) ⋙ Functor.endMap (counit D) i ≅ P := Iso.refl P

theorem isMonoidal_valueIso [MonoidalCategory C] [P.LaxMonoidal] :
    NatTrans.IsMonoidal (valueIso P).hom where
  unit := by
    rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, LinearGrayCat.Functor.endMap_ε]
    refine (Category.comp_id _).trans ?_
    refine (Category.id_comp _).trans ?_
    exact Category.id_comp _
  tensor X Y := by
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, LinearGrayCat.Functor.endMap_μ]
    refine (Category.comp_id _).trans ((Category.id_comp _).trans ((Category.id_comp _).trans ?_))
    exact ((congrArg (· ≫ _) (MonoidalCategory.id_tensorHom_id _ _)).trans
      (Category.id_comp _)).symm

end Value

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {J : D.CentralFunctor E} {J' : D'.CentralFunctor E}

/-- The extension of a strict functor is compatible with central functors if the functor is. -/
def extendCompat (c : CentralFunctor.Compat F J.resolution J') :
    CentralFunctor.Compat (extend F) J.resolution J'.resolution where
  iso i := liftIso F (c.iso i)
  isMonoidal i := isMonoidal_liftIso F (c.iso i) (c.isMonoidal i)
  halfBraiding e i j x := by
    have h := congrArg Cells.cell (c.halfBraiding e x)
    simp only [Cells.cell_comp, Cells.cell_eqToHom, one_mul, Cells.cell_actLeft,
      Cells.cell_actRight] at h
    refine Word.ext_elt (((Word.elt_comp _ _).trans (congrArg₂ (· * ·) rfl
      ((Word.elt_comp _ _).trans (congrArg₂ (· * ·) (Word.elt_eqToHom _)
        ((elt_actLeft _ _).trans (congrArg _ (elt_liftIso F (c.iso j) e))))))).trans (Eq.trans ?_
      ((Word.elt_comp _ _).trans (congrArg₂ (· * ·) (Word.elt_eqToHom _)
        ((Word.elt_comp _ _).trans (congrArg₂ (· * ·) ((elt_actRight _ _).trans
          (congrArg _ (elt_liftIso F (c.iso i) e))) (elt_wordBraiding J' e _))))).symm))
    rw [one_mul, one_mul]
    exact h

section Comp

variable {C : Type u₂} [Category.{v₂} C] {D D' D'' : LinearGrayCat.{w, u} k ι} {Φ : D ⟶ D'}
  {Ψ : D' ⟶ D''} {P : C ⥤ D.EndUnit i} {P' : C ⥤ D'.EndUnit i} {P'' : C ⥤ D''.EndUnit i}
  (α : P ⋙ LinearGrayCat.Functor.endMap Φ i ≅ P') (β : P' ⋙ LinearGrayCat.Functor.endMap Ψ i ≅ P'')

/-- The comparison of values for a composite of strict functors. -/
def compIso : P ⋙ LinearGrayCat.Functor.endMap (Φ ≫ Ψ) i ≅ P'' :=
  CategoryTheory.Functor.isoWhiskerLeft P (LinearGrayCat.Functor.endMapCompIso Φ Ψ i) ≪≫
    (CategoryTheory.Functor.associator P _ _).symm ≪≫
      CategoryTheory.Functor.isoWhiskerRight α _ ≪≫ β

omit [Category.{v₂} C] in
theorem cell_endMap_comp (Φ : D ⟶ D') (Ψ : D' ⟶ D'') {z z' : D.EndUnit i} (θ : z ⟶ z') :
    Cells.cell ((LinearGrayCat.Functor.endMap (Φ ≫ Ψ) i).map θ) =
      Cells.mapFun (LinearGrayCat.Functor.fn Ψ i i)
        (Cells.cell ((LinearGrayCat.Functor.endMap Φ i).map θ)) :=
  (Cells.cell_endMap (Φ ≫ Ψ) θ).trans
    (congrArg (Cells.mapFun (LinearGrayCat.Functor.fn Ψ i i)) (Cells.cell_endMap Φ θ)).symm

theorem cell_compIso (c : C) : Cells.cell ((compIso α β).hom.app c) =
    Cells.mapFun (LinearGrayCat.Functor.fn Ψ i i) (Cells.cell (α.hom.app c)) *
      Cells.cell (β.hom.app c) := by
  have h : (compIso α β).hom.app c =
      eqToHom (Functor.congr_obj (LinearGrayCat.Functor.endMap_comp_eq Φ Ψ i) _) ≫
        (LinearGrayCat.Functor.endMap Ψ i).map (α.hom.app c) ≫ β.hom.app c := by
    simp [compIso, LinearGrayCat.Functor.endMapCompIso]
  rw [h, Cells.cell_comp, Cells.cell_comp, Cells.cell_eqToHom, one_mul, Cells.cell_endMap]

theorem isMonoidal_compIso [MonoidalCategory C] [P.LaxMonoidal] [P'.LaxMonoidal] [P''.LaxMonoidal]
    (hα : NatTrans.IsMonoidal α.hom) (hβ : NatTrans.IsMonoidal β.hom) :
    NatTrans.IsMonoidal (compIso α β).hom := by
  dsimp only [compIso, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.isoWhiskerLeft_hom,
    CategoryTheory.Functor.isoWhiskerRight_hom]
  infer_instance

end Comp

end HigherFusion.LinearGrayCat

namespace HigherFusion.CentralCat

open LinearGrayCat
open FurtherProofs (Cells)

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E]

/-- The functor of values, over `E`. -/
def counit (X : CentralCat.{w, u} k ι E) : X.resolution ⟶ X where
  functor := X.toGrayCat.counit
  compat :=
    { iso := fun i => valueIso (X.central.fn i)
      isMonoidal := fun i => isMonoidal_valueIso (X.central.fn i)
      halfBraiding := fun e i j x => by
        refine Cells.cell_injective ((Cells.cell_comp _ _).trans (Eq.trans ?_
          (Cells.cell_comp _ _).symm))
        refine (congrArg₂ (· * ·) (elt_wordBraiding X.central e x) ((Cells.cell_comp _ _).trans
          (congrArg₂ (· * ·) (Cells.cell_eqToHom _) ((congrArg Cells.cell
            (CategoryTheory.Functor.map_id _ _)).trans (Cells.cell_id _))))).trans (Eq.trans ?_
              (congrArg₂ (· * ·) (Cells.cell_eqToHom _) ((Cells.cell_comp _ _).trans
                (congrArg (· * _) ((congrArg Cells.cell (CategoryTheory.Functor.map_id _ _)).trans
                  (Cells.cell_id _))))).symm)
        rw [one_mul, one_mul, one_mul, mul_one]
        rfl }

variable {X Y Z : CentralCat.{w, u} k ι E}

/-- The extension of a morphism from a resolution to the resolution of the target. -/
def extend (f : X.resolution ⟶ Y) : X.resolution ⟶ Y.resolution where
  functor := LinearGrayCat.extend f.functor
  compat := extendCompat f.functor f.compat

/-- Morphisms to a resolution are equal if their functors and the values of their isomorphisms
are. -/
theorem ext_resolution {f g : X ⟶ Y.resolution} (h : f.functor = g.functor)
    (h' : ∀ i e, Word.elt ((f.compat.iso i).hom.app e) = Word.elt ((g.compat.iso i).hom.app e)) :
    f = g := by
  obtain ⟨F, c⟩ := f
  obtain ⟨G, d⟩ := g
  obtain rfl : F = G := h
  exact Hom.ext' rfl fun i e => heq_of_eq (Word.ext_elt (h' i e))

theorem elt_extend (f : X.resolution ⟶ Y) (i : ι) (e : E) :
    Word.elt (((extend f).compat.iso i).hom.app e) = Cells.cell ((f.compat.iso i).hom.app e) :=
  elt_liftIso f.functor (f.compat.iso i) e

/-- The extension of the functor of values is the identity. -/
theorem extend_counit : extend (counit X) = 𝟙 X.resolution :=
  ext_resolution LinearGrayCat.extend_counit fun i e =>
    (elt_extend (counit X) i e).trans ((Cells.cell_id _).trans
      (congrArg (Cells.mapFun (LinearGrayCat.Functor.fn X.toGrayCat.counit i i))
        (Cells.cell_compatIso_id X.resolution i e)).symm)

/-- The values of the extension are those of the morphism. -/
theorem extend_comp_counit (f : X.resolution ⟶ Y) : extend f ≫ counit Y = f :=
  Cells.centralHom_ext rfl fun i e =>
    (Cells.cell_compatIso_comp _ _ i e).trans ((congrArg₂ (· * ·) (elt_extend f i e)
      (Cells.cell_id _)).trans (mul_one _))

/-- The extension of a composite with an extension is the composite of the extensions. -/
theorem extend_extend_comp (f : X.resolution ⟶ Y) (g : Y.resolution ⟶ Z) :
    extend (extend f ≫ g) = extend f ≫ extend g :=
  ext_resolution (LinearGrayCat.extend_extend_comp f.functor g.functor) fun i e => by
    refine (elt_extend _ i e).trans ((Cells.cell_compatIso_comp _ _ i e).trans ?_)
    refine Eq.trans ?_ (congrArg (Cells.mapFun (LinearGrayCat.Functor.fn Z.toGrayCat.counit i i))
      (Cells.cell_compatIso_comp (extend f) (extend g) i e)).symm
    refine Eq.trans ?_ (map_mul _ _ _).symm
    exact congrArg (_ * ·) (elt_extend g i e).symm

end HigherFusion.CentralCat
