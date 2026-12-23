import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.ChartMap.RestrictPoint

/-!
# Inverse images of bundles with connection along composites

For maps `a : V ⟶ U` and `c : U ⟶ X` of separated schemes the inverse image along `a` of the
inverse image along `c` of a bundle with connection is that along `a ≫ c`, by the isomorphism
that commutes with the maps to the bundle.

## Main definitions

* `LanglandsSpectral.restrictTransIso`: the isomorphism.

## Main results

* `LanglandsSpectral.restrictTransIso_hom`: it commutes with the maps to the bundle.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Opposite
open ClassicalLanglands
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstMap)

namespace LanglandsSpectral

section

variable {k : CommRingCat.{u}} {V U X : Over (Spec k)} [IsSeparated V.hom]
  [SmoothOfRelativeDimension 1 V.hom] [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom]
  [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] (a : V ⟶ U) (c : U ⟶ X) {G : Over (Spec k)} [GrpObj G]
  (A : LocalSystemPoint X G)

omit [IsSeparated V.hom] [SmoothOfRelativeDimension 1 V.hom] [SmoothOfRelativeDimension 1 U.hom]
    [SmoothOfRelativeDimension 1 X.hom] in
/-- The maps of neighbourhoods compose. -/
theorem firstMap_trans : firstMap a ≫ firstMap c = firstMap (a ≫ c) := by
  refine Over.OverMorphism.ext ?_
  change Scheme.diagonalNeighbourhood.firstMapLeft a ≫
    Scheme.diagonalNeighbourhood.firstMapLeft c = Scheme.diagonalNeighbourhood.firstMapLeft _
  rw [← cancel_mono (Scheme.diagonalNeighbourhood.ι X.hom 1)]
  simp only [Scheme.diagonalNeighbourhood.firstMapLeft, Category.assoc,
    Scheme.diagonalNeighbourhood.lift_ι, Scheme.diagonalNeighbourhood.lift_ι_assoc]
  refine congrArg (Scheme.diagonalNeighbourhood.ι V.hom 1 ≫ ·) ?_
  refine pullback.hom_ext ?_ ?_ <;> rw [Category.assoc]
  · exact (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst_assoc _ _ _ _).trans
      ((Category.assoc _ _ _).trans (pullback.lift_fst _ _ _).symm))
  · exact (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd_assoc _ _ _ _).trans
      ((Category.assoc _ _ _).trans (pullback.lift_snd _ _ _).symm))

/-- Spectra of identities act trivially. -/
theorem whiskerLeft_map_id (Y : Over (Spec k)) (R : CommAlgCat.{u} k) :
    Y ◁ (algSpec k).map (𝟙 R).op = 𝟙 _ := by
  simp

/-- Spectra of identities compose to the identity. -/
theorem whiskerLeft_map_id_comp (Y : Over (Spec k)) (R : CommAlgCat.{u} k) :
    Y ◁ (algSpec k).map (𝟙 R).op ≫ Y ◁ (algSpec k).map (𝟙 R).op = 𝟙 _ := by
  simp

/-- Maps of torsors over inverse maps that exchange two maps to a third torsor are inverse. -/
theorem mapOver_comp_eq_id {Y W W' : Over (Spec k)} {f : W ⟶ Y} {f' : W' ⟶ Y} {P : SchemeTorsor G Y}
    {Q : SchemeTorsor G W'} {R : SchemeTorsor G W} {g : W' ⟶ W} {g' : W ⟶ W'}
    (m : SchemeTorsor.MapOver g Q R) (m' : SchemeTorsor.MapOver g' R Q) (hg : g' ≫ g = 𝟙 W)
    (e : SchemeTorsor.MapOver f R P) (e' : SchemeTorsor.MapOver f' Q P)
    (h : m.hom ≫ e.hom = e'.hom) (h' : m'.hom ≫ e'.hom = e.hom) : m'.hom ≫ m.hom = 𝟙 R.tot := by
  refine e.isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, h, h', Category.id_comp]
  · rw [Category.assoc, m.isPullback.w, m'.isPullback.w_assoc, hg, Category.comp_id,
      Category.id_comp]

/-- Maps of bundles with connection are inverse if their maps of algebras and of torsors are. -/
theorem localSystemHom_comp_eq_id {B C : LocalSystemPoint X G} (m : B ⟶ C) (n : C ⟶ B)
    (h : m.toBunHom.map ≫ n.toBunHom.map = 𝟙 B.toBunPoint.algebra)
    (h' : n.toBunHom.torsor.hom ≫ m.toBunHom.torsor.hom = 𝟙 B.toBunPoint.torsor.tot) :
    m ≫ n = 𝟙 B :=
  LocalSystemPoint.Hom.ext (BunPoint.Hom.ext h h')

/-- The composite of the maps of the iterated inverse image to the bundle. -/
abbrev restrictTransMap :
    SchemeTorsor.MapOver (LocalSystemPoint.restrictBaseMap (a ≫ c) A)
      (LocalSystemPoint.restrictObj a (LocalSystemPoint.restrictObj c A)).toBunPoint.torsor
      A.toBunPoint.torsor :=
  (LocalSystemPoint.restrictMap a (LocalSystemPoint.restrictObj c A)).compOver
    (LocalSystemPoint.restrictMap c A) (comp_whiskerRight a c _).symm

/-- The composite commutes with the connections. -/
theorem restrictTransMap_commutes :
    (restrictTransMap a c A).Commutes (firstMap (a ≫ c) ▷ _)
      (LocalSystemPoint.firstMap_whiskerRight_snd (a ≫ c) A)
      (LocalSystemPoint.firstMap_whiskerRight_fst (a ≫ c) A)
      (LocalSystemPoint.restrictConnection a (LocalSystemPoint.restrictObj c A)).iso
      A.connection.iso :=
  (LocalSystemPoint.restrictMap_commutes a (LocalSystemPoint.restrictObj c A)).compOver
    (LocalSystemPoint.restrictMap_commutes c A) _
    (((congrArg (· ▷ _) (firstMap_trans a c)).symm).trans (comp_whiskerRight _ _ _)) _ _

/-- The map from the iterated inverse image to that along the composite. -/
def restrictTransHom :
    LocalSystemPoint.restrictObj a (LocalSystemPoint.restrictObj c A) ⟶
      LocalSystemPoint.restrictObj (a ≫ c) A :=
  ⟨⟨𝟙 A.toBunPoint.algebra, (restrictTransMap a c A).lift (LocalSystemPoint.restrictMap (a ≫ c) A)
      _ ((congrArg (· ≫ LocalSystemPoint.restrictBaseMap (a ≫ c) A) (whiskerLeft_map_id V _)).trans
        (Category.id_comp _))⟩,
    SchemeTorsor.MapOver.Commutes.of_comp (m := restrictTransMap a c A)
      (n := LocalSystemPoint.restrictMap (a ≫ c) A) (g'' := firstMap (a ≫ c) ▷ _)
      ((congrArg (· ≫ LocalSystemPoint.restrictBaseMap (a ≫ c) A) (whiskerLeft_map_id V _)).trans
        (Category.id_comp _))
      (SchemeTorsor.MapOver.lift_hom_fst _ _ _
        ((congrArg (· ≫ LocalSystemPoint.restrictBaseMap (a ≫ c) A) (whiskerLeft_map_id V _)).trans
          (Category.id_comp _))).symm
      ((congrArg (· ≫ firstMap (a ≫ c) ▷ _) (whiskerLeft_map_id (firstOver V) _)).trans
        (Category.id_comp _)).symm
      (restrictTransMap_commutes a c A) (LocalSystemPoint.restrictMap_commutes (a ≫ c) A)⟩

/-- The map back. -/
def restrictTransInv :
    LocalSystemPoint.restrictObj (a ≫ c) A ⟶
      LocalSystemPoint.restrictObj a (LocalSystemPoint.restrictObj c A) :=
  ⟨⟨𝟙 A.toBunPoint.algebra, (LocalSystemPoint.restrictMap (a ≫ c) A).lift (restrictTransMap a c A)
      _ ((congrArg (· ≫ LocalSystemPoint.restrictBaseMap (a ≫ c) A) (whiskerLeft_map_id V _)).trans
        (Category.id_comp _))⟩,
    SchemeTorsor.MapOver.Commutes.of_comp (m := LocalSystemPoint.restrictMap (a ≫ c) A)
      (n := restrictTransMap a c A) (g'' := firstMap (a ≫ c) ▷ _)
      ((congrArg (· ≫ LocalSystemPoint.restrictBaseMap (a ≫ c) A) (whiskerLeft_map_id V _)).trans
        (Category.id_comp _))
      (SchemeTorsor.MapOver.lift_hom_fst _ _ _
        ((congrArg (· ≫ LocalSystemPoint.restrictBaseMap (a ≫ c) A) (whiskerLeft_map_id V _)).trans
          (Category.id_comp _))).symm
      ((congrArg (· ≫ firstMap (a ≫ c) ▷ _) (whiskerLeft_map_id (firstOver V) _)).trans
        (Category.id_comp _)).symm
      (LocalSystemPoint.restrictMap_commutes (a ≫ c) A) (restrictTransMap_commutes a c A)⟩

/-- The map commutes with the maps to the bundle. -/
theorem restrictTransHom_hom :
    (restrictTransHom a c A).toBunHom.torsor.hom ≫ (restrictTransMap a c A).hom =
      (LocalSystemPoint.restrictMap (a ≫ c) A).hom :=
  SchemeTorsor.MapOver.lift_hom_fst _ _ _
    ((congrArg (· ≫ LocalSystemPoint.restrictBaseMap (a ≫ c) A) (whiskerLeft_map_id V _)).trans
      (Category.id_comp _))

/-- The map back commutes with the maps to the bundle. -/
theorem restrictTransInv_hom :
    (restrictTransInv a c A).toBunHom.torsor.hom ≫ (LocalSystemPoint.restrictMap (a ≫ c) A).hom =
      (restrictTransMap a c A).hom :=
  SchemeTorsor.MapOver.lift_hom_fst _ _ _
    ((congrArg (· ≫ LocalSystemPoint.restrictBaseMap (a ≫ c) A) (whiskerLeft_map_id V _)).trans
      (Category.id_comp _))

/-- **Inverse images along composites.** -/
def restrictTransIso :
    LocalSystemPoint.restrictObj a (LocalSystemPoint.restrictObj c A) ≅
      LocalSystemPoint.restrictObj (a ≫ c) A where
  hom := restrictTransHom a c A
  inv := restrictTransInv a c A
  hom_inv_id := localSystemHom_comp_eq_id (restrictTransHom a c A) (restrictTransInv a c A)
    (Category.id_comp (𝟙 A.toBunPoint.algebra))
    (mapOver_comp_eq_id (restrictTransHom a c A).toBunHom.torsor
      (restrictTransInv a c A).toBunHom.torsor (whiskerLeft_map_id_comp V A.toBunPoint.algebra)
      (restrictTransMap a c A) (LocalSystemPoint.restrictMap (a ≫ c) A)
      (restrictTransHom_hom a c A) (restrictTransInv_hom a c A))
  inv_hom_id := localSystemHom_comp_eq_id (restrictTransInv a c A) (restrictTransHom a c A)
    (Category.id_comp (𝟙 A.toBunPoint.algebra))
    (mapOver_comp_eq_id (restrictTransInv a c A).toBunHom.torsor
      (restrictTransHom a c A).toBunHom.torsor (whiskerLeft_map_id_comp V A.toBunPoint.algebra)
      (LocalSystemPoint.restrictMap (a ≫ c) A) (restrictTransMap a c A)
      (restrictTransInv_hom a c A) (restrictTransHom_hom a c A))

/-- It commutes with the maps to the bundle. -/
theorem restrictTransIso_hom :
    (restrictTransIso a c A).hom.toBunHom.torsor.hom ≫
        (LocalSystemPoint.restrictMap a (LocalSystemPoint.restrictObj c A)).hom ≫
          (LocalSystemPoint.restrictMap c A).hom =
      (LocalSystemPoint.restrictMap (a ≫ c) A).hom :=
  restrictTransHom_hom a c A

end

end LanglandsSpectral

end
