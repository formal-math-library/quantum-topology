/-
Families of torsors as sections of the prestack of torsors.
-/
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.SectionDescent
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.Equivalence

/-!
# Sections of the prestack of torsors over the points of a chart

The maps over the algebras from the nerve of a category of points to the points of the prestack of
locally trivial torsors, along the values in `R`, are the nerve of the category of sections
(`InfinityCat.sectionsToMapOver`). This category is that of families of torsors, hence that of
torsors with connection on the chart.

## Main results

* `LanglandsStatement.ProjectiveLine.TorsorFamily.isEquivalence_toSmallSection`
-/

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open DerivedGeometry.ClassicalPrestack HopfAlgebra InfinityCat
open scoped TensorProduct

universe u

namespace LanglandsStatement.ProjectiveLine

variable {k : Type u} [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  (R : Type u) [CommRing R] [Algebra k R] (E : ObjectProperty (LinePoint k))

/-- The values in `R` of the points, between small categories. -/
abbrev smallValues : AsSmall.{u + 1} E.FullSubcategory ⥤ AsSmall.{u + 1} (CommAlgCat.{u} k) :=
  AsSmall.down ⋙ (E.ι ⋙ values R) ⋙ AsSmall.up

/-- The category of sections of the torsors along the values. -/
abbrev TorsorSection : Type (u + 1) :=
  SectionCat (torsors k H).smallProjection (smallValues R E)

variable {H R E}

namespace TorsorFamily

/-- The section of a family. -/
def toSmallSectionObj (S : TorsorFamily H R E) : TorsorSection H R E :=
  ⟨downSmall.{u} ⋙ S.toSectionObj ⋙ upSmall.{u}, rfl⟩

variable (H R E) in
/-- Families as sections. -/
def toSmallSection : TorsorFamily H R E ⥤ TorsorSection H R E where
  obj S := S.toSmallSectionObj
  map α := ⟨Functor.whiskerLeft downSmall.{u} (Functor.whiskerRight (toSection.map α) upSmall.{u}),
    fun _ ↦ rfl⟩
  map_id _ := rfl
  map_comp α β := SectionCat.Hom.ext <| NatTrans.ext <| funext fun x ↦
    (congrArg upSmall.{u}.map (congr_app (toSection.map_comp α β) (downSmall.{u}.obj x))).trans
      (upSmall.{u}.map_comp _ _)

instance faithful_toSmallSection : (toSmallSection H R E).Faithful where
  map_injective {S S'} _ _ h := hom_ext fun z ↦
    congrArg (fun g : S.toSmallSectionObj ⟶ S'.toSmallSectionObj ↦
      (downSmall.{u}.map (g.app.app (upSmall.{u}.obj z))).map.toAlgHom) h

/-- The map of torsors of a map of sections at a point. -/
def sectionHomApp {S S' : TorsorFamily H R E} (g : S.toSmallSectionObj ⟶ S'.toSmallSectionObj)
    (z : E.FullSubcategory) :
    AffineTorsor.Hom (AlgHom.id k (R ⊗[k] z.obj.alg)) (S.torsor z) (S'.torsor z) where
  toAlgHom := (downSmall.{u}.map (g.app.app (upSmall.{u}.obj z))).map.toAlgHom
  isEquivariant := (downSmall.{u}.map (g.app.app (upSmall.{u}.obj z))).map.isEquivariant
  map_algebraMap x := by
    refine ((downSmall.{u}.map (g.app.app (upSmall.{u}.obj z))).map.map_algebraMap x).trans ?_
    refine (congrArg (algebraMap (R ⊗[k] z.obj.alg) (S'.torsor z).A) ?_ :)
    have hw := congrArg downSmall.{u}.map (g.w (upSmall.{u}.obj z))
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hw) x

instance full_toSmallSection : (toSmallSection H R E).Full where
  map_surjective {S S'} g := ⟨⟨sectionHomApp g, fun {z w} f ↦
      congrArg (fun m : (S.toSectionObj.obj z : LocallyTrivialTorsor k H) ⟶ S'.toSectionObj.obj w ↦
        m.map.toAlgHom)
        (congrArg downSmall.{u}.map (g.app.naturality (upSmall.{u}.map f))).symm⟩,
    SectionCat.Hom.ext <| NatTrans.ext <| funext fun x ↦ ULift.ext _ _ <|
      LocallyTrivialTorsor.Hom.ext (congrArg (downSmall.{u}.map ·) (g.w x)).symm rfl⟩

end TorsorFamily

namespace TorsorSection

variable (t : TorsorSection H R E) (z : E.FullSubcategory)

/-- The torsor of a section at a point. -/
def point : LocallyTrivialTorsor k H :=
  downSmall.{u}.obj (t.toFunctor.obj (upSmall.{u}.obj z))

/-- Its algebra is the value. -/
theorem point_base : (t.point z).base = (values R).obj z.obj :=
  congrArg downSmall.{u}.obj (Functor.congr_obj t.comp_eq (upSmall.{u}.obj z))

/-- The torsor moved to the value. -/
def toValue : t.point z ⟶ ⟨(values R).obj z.obj,
    (t.point z).torsor.baseChange (eqToHom (t.point_base z)).hom,
    (t.point z).isLocallyTrivial.of_hom ((t.point z).torsor.baseChangeHom _)⟩ :=
  ⟨eqToHom (t.point_base z), (t.point z).torsor.baseChangeHom _⟩

variable {z} {w : E.FullSubcategory} (f : z ⟶ w)

/-- The map of a section along a map of points. -/
def pointMap : t.point z ⟶ t.point w :=
  downSmall.{u}.map (t.toFunctor.map (upSmall.{u}.map f))

/-- Its map of algebras is that of values. -/
theorem pointMap_base :
    (t.pointMap f).base ≫ eqToHom (t.point_base w) =
      eqToHom (t.point_base z) ≫ (values R).map f.hom := by
  have h := congrArg downSmall.{u}.map (Functor.congr_hom t.comp_eq (upSmall.{u}.map f))
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map] at h
  refine (congrArg (· ≫ eqToHom (t.point_base w)) h).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg₂ (· ≫ ·) rfl ?_)
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl))).trans (Category.comp_id _))

/-- The map moved to the values. -/
theorem existsUnique_valueMap :
    ∃! e : AffineTorsor.Hom (valuesMap R f.hom)
      ((t.point z).torsor.baseChange (eqToHom (t.point_base z)).hom)
      ((t.point w).torsor.baseChange (eqToHom (t.point_base w)).hom),
      e.toAlgHom.comp (t.toValue z).map.toAlgHom =
        (t.toValue w).map.toAlgHom.comp (t.pointMap f).map.toAlgHom :=
  (t.toValue z).map.existsUnique_extend
    (χ' := ((eqToHom (t.point_base z)) ≫ (values R).map f.hom).hom) (fun _ ↦ rfl)
    ((t.toValue w).map.comp (t.pointMap f).map fun x ↦
      (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (t.pointMap_base f)) x).symm)

/-- The family of a section. -/
def family : TorsorFamily H R E where
  torsor z := (t.point z).torsor.baseChange (eqToHom (t.point_base z)).hom
  isLocallyTrivial z :=
    (t.point z).isLocallyTrivial.of_hom ((t.point z).torsor.baseChangeHom _)
  map f := (t.existsUnique_valueMap f).choose
  map_id z := by
    let T : AffineTorsor k H (R ⊗[k] z.obj.alg) :=
      (t.point z).torsor.baseChange (eqToHom (t.point_base z)).hom
    refine congrArg AffineTorsor.Hom.toAlgHom ((t.toValue z).map.extend_unique
      (e' := (⟨AlgHom.id k _, (AffineTorsor.Hom.id T).isEquivariant, fun x ↦
        (congrArg (algebraMap _ T.A) (ChartConnection.valuesMap_id z.obj x)).symm⟩ :
          AffineTorsor.Hom (valuesMap R (𝟙 z : z ⟶ z).hom) T T))
      ((t.existsUnique_valueMap (𝟙 z)).choose_spec.1.trans ?_))
    have : t.pointMap (𝟙 z) = 𝟙 (t.point z) := by
      rw [pointMap]
      exact (congrArg downSmall.{u}.map ((congrArg t.toFunctor.map (upSmall.{u}.map_id z)).trans
        (t.toFunctor.map_id _))).trans (downSmall.{u}.map_id _)
    rw [this]
    rfl
  map_comp {z w v} f g := by
    refine congrArg AffineTorsor.Hom.toAlgHom ((t.toValue z).map.extend_unique
      (e' := (t.existsUnique_valueMap g).choose.comp (t.existsUnique_valueMap f).choose
        (χ := valuesMap R (f ≫ g).hom) (ChartConnection.valuesMap_comp f.hom g.hom))
      ((t.existsUnique_valueMap (f ≫ g)).choose_spec.1.trans ?_))
    have : t.pointMap (f ≫ g) = t.pointMap f ≫ t.pointMap g :=
      (congrArg downSmall.{u}.map ((congrArg t.toFunctor.map (upSmall.{u}.map_comp f g)).trans
        (t.toFunctor.map_comp _ _))).trans (downSmall.{u}.map_comp _ _)
    rw [this]
    refine AlgHom.ext fun a ↦ ?_
    exact (DFunLike.congr_fun (t.existsUnique_valueMap g).choose_spec.1
      ((t.pointMap f).map.toAlgHom a)).symm.trans
        (congrArg (t.existsUnique_valueMap g).choose.toAlgHom
          (DFunLike.congr_fun (t.existsUnique_valueMap f).choose_spec.1 a).symm)

/-- The torsor moved to the value is the same torsor. -/
theorem isIso_toValue (z : E.FullSubcategory) : IsIso (t.toValue z) := by
  obtain ⟨e, he, -⟩ := (t.toValue z).map.existsUnique_extend
    (χ := (eqToHom (t.point_base z).symm).hom) (χ' := AlgHom.id k (t.point z).base)
    (fun x ↦ (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
      ((eqToHom_trans (t.point_base z) (t.point_base z).symm).trans (eqToHom_refl _ rfl))) x).symm)
    (AffineTorsor.Hom.id (t.point z).torsor)
  have h₁ : eqToHom (t.point_base z) ≫ eqToHom (t.point_base z).symm = 𝟙 _ :=
    (eqToHom_trans _ _).trans (eqToHom_refl _ rfl)
  have h₂ : eqToHom (t.point_base z).symm ≫ eqToHom (t.point_base z) = 𝟙 _ :=
    (eqToHom_trans _ _).trans (eqToHom_refl _ rfl)
  refine ⟨⟨⟨eqToHom (t.point_base z).symm, e⟩, LocallyTrivialTorsor.Hom.ext h₁ he,
    LocallyTrivialTorsor.Hom.ext h₂ ?_⟩⟩
  exact congrArg AffineTorsor.Hom.toAlgHom ((t.toValue z).map.extend_unique
    (e := (t.toValue z).map.comp e (χ := (𝟙 ((values R).obj z.obj) : _ ⟶ _).hom)
      fun x ↦ (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h₂) x).symm)
    (e' := ⟨AlgHom.id k _, (AffineTorsor.Hom.id _).isEquivariant, fun _ ↦ rfl⟩)
    (AlgHom.ext fun a ↦ congrArg (t.toValue z).map.toAlgHom (DFunLike.congr_fun he a)))

/-- The torsor moved to the value, as an isomorphism. -/
def toValueIso (z : E.FullSubcategory) :
    t.point z ≅ t.family.toSectionObj.obj z :=
  @asIso _ _ _ _ (t.toValue z) (t.isIso_toValue z)

/-- The section is that of its family. -/
def familyIso : t ≅ t.family.toSmallSectionObj :=
  let hom : t ⟶ t.family.toSmallSectionObj :=
    ⟨{ app := fun x ↦ upSmall.{u}.map (t.toValueIso (downSmall.{u}.obj x)).hom
       naturality := fun x y f ↦ congrArg upSmall.{u}.map (LocallyTrivialTorsor.Hom.ext
         (t.pointMap_base (downSmall.{u}.map f))
         (t.existsUnique_valueMap (downSmall.{u}.map f)).choose_spec.1.symm) },
     fun x ↦ eqToHom_map upSmall.{u} (t.point_base (downSmall.{u}.obj x))⟩
  let inv : t.family.toSmallSectionObj ⟶ t :=
    ⟨{ app := fun x ↦ upSmall.{u}.map (t.toValueIso (downSmall.{u}.obj x)).inv
       naturality := fun x y f ↦ by
         have h := congrArg downSmall.{u}.map (hom.app.naturality f)
         refine congrArg upSmall.{u}.map (?_ : (t.family.toSectionObj.map (downSmall.{u}.map f)) ≫
           (t.toValueIso (downSmall.{u}.obj y)).inv =
             (t.toValueIso (downSmall.{u}.obj x)).inv ≫ t.pointMap (downSmall.{u}.map f))
         rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
         exact h.symm },
     fun x ↦ by
       have h := congrArg LocallyTrivialTorsor.Hom.base
         (t.toValueIso (downSmall.{u}.obj x)).hom_inv_id
       have hb : (t.toValueIso (downSmall.{u}.obj x)).inv.base =
           eqToHom (t.point_base (downSmall.{u}.obj x)).symm :=
         (cancel_epi (eqToHom (t.point_base (downSmall.{u}.obj x)))).1
           (h.trans ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl)).symm)
       exact (congrArg upSmall.{u}.map hb).trans (eqToHom_map _ _)⟩
  { hom := hom
    inv := inv
    hom_inv_id := SectionCat.Hom.ext <| NatTrans.ext <| funext fun x ↦
      ((upSmall.{u}.map_comp _ _).symm.trans (congrArg upSmall.{u}.map
        (t.toValueIso (downSmall.{u}.obj x)).hom_inv_id)).trans (upSmall.{u}.map_id _)
    inv_hom_id := SectionCat.Hom.ext <| NatTrans.ext <| funext fun x ↦
      ((upSmall.{u}.map_comp _ _).symm.trans (congrArg upSmall.{u}.map
        (t.toValueIso (downSmall.{u}.obj x)).inv_hom_id)).trans (upSmall.{u}.map_id _) }

end TorsorSection

namespace TorsorFamily

instance essSurj_toSmallSection : (toSmallSection H R E).EssSurj where
  mem_essImage t := ⟨TorsorSection.family t, ⟨(TorsorSection.familyIso t).symm⟩⟩

instance isEquivalence_toSmallSection : (toSmallSection H R E).IsEquivalence where

end TorsorFamily

end LanglandsStatement.ProjectiveLine

end
