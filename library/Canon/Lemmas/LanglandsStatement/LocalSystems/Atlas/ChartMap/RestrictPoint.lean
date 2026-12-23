import Canon.Lemmas.ClassicalLanglands.IdealSheafComap
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.LocalSystemLifts

/-!
# Inverse images of bundles with connection along maps of the curve

A map `j : U ⟶ X` of separated schemes over `k` carries the first neighbourhood of the diagonal of
`U` to that of `X`.  So a bundle with connection on `X_R` has an inverse image on `U_R`, functorial
over algebras; for an open immersion it is the restriction.

## Main definitions

* `AlgebraicGeometry.Scheme.diagonalNeighbourhood.firstMap j`
* `ClassicalLanglands.LocalSystemPoint.restrict j G`: the functor of inverse images.

## Main results

* `ClassicalLanglands.LocalSystemPoint.restrict_toAlgebra`: it lies over algebras.
* `ClassicalLanglands.LocalSystemPoint.restrictMap_commutes`: the map to the bundle commutes with
  the connections.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace AlgebraicGeometry.Scheme.diagonalNeighbourhood

variable {B : Scheme.{u}} {U X : Over B} [IsSeparated U.hom]
  [SmoothOfRelativeDimension 1 U.hom] [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] (j : U ⟶ X)

/-- The map of self-products of `j`. -/
abbrev selfMap : pullback U.hom U.hom ⟶ pullback X.hom X.hom :=
  pullback.map U.hom U.hom X.hom X.hom j.left j.left (𝟙 B)
    ((Category.comp_id _).trans (Over.w j).symm) ((Category.comp_id _).trans (Over.w j).symm)

omit [IsSeparated U.hom] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 U.hom]
    [SmoothOfRelativeDimension 1 X.hom] in
/-- The map of self-products commutes with the diagonals. -/
theorem diagonal_selfMap :
    pullback.diagonal U.hom ≫ selfMap j = j.left ≫ pullback.diagonal X.hom := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, pullback.diagonal_fst, Category.comp_id]
    exact (congrArg (pullback.diagonal U.hom ≫ ·) (pullback.lift_fst _ _ _)).trans
      (pullback.diagonal_fst_assoc _ _)
  · rw [Category.assoc, Category.assoc, pullback.diagonal_snd, Category.comp_id]
    exact (congrArg (pullback.diagonal U.hom ≫ ·) (pullback.lift_snd _ _ _)).trans
      (pullback.diagonal_snd_assoc _ _)

omit [IsSeparated U.hom] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 U.hom]
    [SmoothOfRelativeDimension 1 X.hom] in
/-- The square of the ideal of the diagonal of `X` vanishes on the neighbourhood in `U`. -/
theorem ker_pow_le_selfMap :
    (pullback.diagonal X.hom).ker ^ (1 + 1) ≤ (ι U.hom 1 ≫ selfMap j).ker := by
  have h : (pullback.diagonal X.hom).ker.comap (selfMap j) ≤ (pullback.diagonal U.hom).ker := by
    rw [← IdealSheafData.le_map_iff_comap_le, IdealSheafData.map_ker, diagonal_selfMap]
    exact j.left.le_ker_comp _
  rw [← IdealSheafData.map_ker, IdealSheafData.le_map_iff_comap_le, IdealSheafData.comap_pow]
  refine le_trans (fun V => ?_) (ker_pow_le_ker_ι U.hom 1)
  rw [IdealSheafData.ideal_pow, IdealSheafData.ideal_pow]
  exact Ideal.pow_right_mono (h V) (1 + 1)

/-- The map of first neighbourhoods, as schemes. -/
def firstMapLeft : diagonalNeighbourhood U.hom 1 ⟶ diagonalNeighbourhood X.hom 1 :=
  lift X.hom 1 (ι U.hom 1 ≫ selfMap j) (ker_pow_le_selfMap j)

omit [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- It commutes with the first projections. -/
@[reassoc]
theorem firstMapLeft_fst : firstMapLeft j ≫ fst X.hom 1 = fst U.hom 1 ≫ j.left := by
  rw [firstMapLeft, fst, lift_ι_assoc, fst, Category.assoc, Category.assoc]
  exact congrArg (ι U.hom 1 ≫ ·) (pullback.lift_fst _ _ _)

omit [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- It commutes with the second projections. -/
@[reassoc]
theorem firstMapLeft_snd : firstMapLeft j ≫ snd X.hom 1 = snd U.hom 1 ≫ j.left := by
  rw [firstMapLeft, snd, lift_ι_assoc, snd, Category.assoc, Category.assoc]
  exact congrArg (ι U.hom 1 ≫ ·) (pullback.lift_snd _ _ _)

omit [SmoothOfRelativeDimension 1 U.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- It commutes with the diagonals. -/
theorem diag_firstMapLeft : diag U.hom 1 ≫ firstMapLeft j = j.left ≫ diag X.hom 1 := by
  rw [← cancel_mono (ι X.hom 1), firstMapLeft, Category.assoc, lift_ι, Category.assoc, diag_ι,
    diag_ι_assoc, diagonal_selfMap]

/-- **The map of first neighbourhoods of the diagonals.** -/
def firstMap : firstOver U ⟶ firstOver X :=
  Over.homMk (firstMapLeft j)
    ((firstMapLeft_fst_assoc j X.hom).trans (congrArg (fst U.hom 1 ≫ ·) (Over.w j)))

omit [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- It commutes with the first projections. -/
@[reassoc]
theorem firstMap_firstFst : firstMap j ≫ firstFst X = firstFst U ≫ j :=
  Over.OverMorphism.ext (firstMapLeft_fst j)

omit [SmoothOfRelativeDimension 1 U.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- It commutes with the second projections. -/
@[reassoc]
theorem firstMap_firstSnd : firstMap j ≫ firstSnd X = firstSnd U ≫ j :=
  Over.OverMorphism.ext (firstMapLeft_snd j)

omit [SmoothOfRelativeDimension 1 U.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- It commutes with the diagonals. -/
@[reassoc]
theorem firstDiag_firstMap : firstDiag U ≫ firstMap j = j ≫ firstDiag X :=
  Over.OverMorphism.ext (diag_firstMapLeft j)

end AlgebraicGeometry.Scheme.diagonalNeighbourhood

open AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood

namespace ClassicalLanglands.LocalSystemPoint

variable {k : CommRingCat.{u}} {U X : Over (Spec k)} [IsSeparated U.hom]
  [SmoothOfRelativeDimension 1 U.hom] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  (j : U ⟶ X) {G : Over (Spec k)} [GrpObj G] (A : LocalSystemPoint X G)

/-- The map of products with the parameters. -/
abbrev restrictBaseMap : U ⊗ (algSpec k).obj (op A.toBunPoint.algebra) ⟶
    X ⊗ (algSpec k).obj (op A.toBunPoint.algebra) :=
  j ▷ (algSpec k).obj (op A.toBunPoint.algebra)

/-- The inverse image of the bundle, with its map to the bundle. -/
abbrev restrictMap :
    SchemeTorsor.MapOver (restrictBaseMap j A) (A.toBunPoint.torsor.pullback (restrictBaseMap j A))
      A.toBunPoint.torsor :=
  .ofPullback _ _

omit [SmoothOfRelativeDimension 1 U.hom] in
/-- The map of neighbourhoods, with the second projections. -/
theorem firstMap_whiskerRight_snd :
    firstMap j ▷ (algSpec k).obj (op A.toBunPoint.algebra) ≫ firstSnd X ▷ _ =
      firstSnd U ▷ (algSpec k).obj (op A.toBunPoint.algebra) ≫ restrictBaseMap j A := by
  rw [← comp_whiskerRight, ← comp_whiskerRight, firstMap_firstSnd]

omit [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom] in
/-- The map of neighbourhoods, with the first projections. -/
theorem firstMap_whiskerRight_fst :
    firstMap j ▷ (algSpec k).obj (op A.toBunPoint.algebra) ≫ firstFst X ▷ _ =
      firstFst U ▷ (algSpec k).obj (op A.toBunPoint.algebra) ≫ restrictBaseMap j A := by
  rw [← comp_whiskerRight, ← comp_whiskerRight, firstMap_firstFst]

/-- The inverse image of the connection. -/
def restrictConnection :
    (A.toBunPoint.torsor.pullback (restrictBaseMap j A)).ConnectionAlongFst where
  iso := ((restrictMap j A).exists_commutes (firstMap j ▷ _) (firstMap_whiskerRight_snd j A)
    (firstMap_whiskerRight_fst j A) A.connection.iso).choose
  iso_diag := ((restrictMap j A).exists_commutes (firstMap j ▷ _) (firstMap_whiskerRight_snd j A)
    (firstMap_whiskerRight_fst j A) A.connection.iso).choose_spec.isIdOnSection
      (d := firstDiag X ▷ _) (by rw [← comp_whiskerRight, ← comp_whiskerRight, firstDiag_firstMap])
      _ _ _ _ A.connection.iso_diag

/-- **The inverse image of a bundle with connection.** -/
def restrictObj : LocalSystemPoint U G where
  toBunPoint := ⟨A.toBunPoint.algebra, A.toBunPoint.torsor.pullback (restrictBaseMap j A)⟩
  connection := restrictConnection j A

omit [SmoothOfRelativeDimension 1 U.hom] in
/-- **The map to the bundle commutes with the connections.** -/
theorem restrictMap_commutes :
    (restrictMap j A).Commutes (firstMap j ▷ _) (firstMap_whiskerRight_snd j A)
      (firstMap_whiskerRight_fst j A) (restrictConnection j A).iso A.connection.iso :=
  ((restrictMap j A).exists_commutes (firstMap j ▷ _) (firstMap_whiskerRight_snd j A)
    (firstMap_whiskerRight_fst j A) A.connection.iso).choose_spec

variable {A} {C : LocalSystemPoint X G} (m : A ⟶ C)

/-- The inverse image of a map of bundles. -/
def restrictBunHom : (restrictObj j A).toBunPoint ⟶ (restrictObj j C).toBunPoint where
  map := m.toBunHom.map
  torsor := (restrictMap j A).lift ((restrictMap j C).compOver m.toBunHom.torsor rfl)
    (U ◁ (algSpec k).map m.toBunHom.map.op) (whisker_exchange j _)

/-- It lies over the map of bundles. -/
theorem restrictBunHom_hom :
    (restrictBunHom j m).torsor.hom ≫ (restrictMap j A).hom =
      (restrictMap j C).hom ≫ m.toBunHom.torsor.hom :=
  SchemeTorsor.MapOver.lift_hom_fst _ _ _ (whisker_exchange j _)

/-- Inverse images of composites. -/
theorem restrictBunHom_comp {E : LocalSystemPoint X G} (n : C ⟶ E) :
    restrictBunHom j (m ≫ n) = restrictBunHom j m ≫ restrictBunHom j n := by
  refine BunPoint.Hom.ext rfl
    (Eq.trans ?_ (BunPoint.torsor_hom_comp (restrictBunHom j m) (restrictBunHom j n)).symm)
  refine (restrictMap j A).isPullback.hom_ext ?_ ?_
  · refine (restrictBunHom_hom j (m ≫ n)).trans ?_
    have h₁ := restrictBunHom_hom j m
    have h₂ := restrictBunHom_hom j n
    exact (((congrArg ((restrictBunHom j n).torsor.hom ≫ ·) h₁).trans
      (Category.assoc _ _ _).symm).trans ((congrArg (· ≫ m.toBunHom.torsor.hom) h₂).trans
        (Category.assoc _ _ _))).symm.trans (Category.assoc _ _ _).symm
  · refine (restrictBunHom j (m ≫ n)).torsor.isPullback.w.trans ?_
    refine (congrArg (_ ≫ ·) (whiskerLeft_algSpec_comp U (restrictBunHom j m)
      (restrictBunHom j n))).trans ?_
    exact ((((Category.assoc _ _ _).trans (congrArg ((restrictBunHom j n).torsor.hom ≫ ·)
      (restrictBunHom j m).torsor.isPullback.w)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ U ◁ (algSpec k).map m.toBunHom.map.op)
          (restrictBunHom j n).torsor.isPullback.w).trans (Category.assoc _ _ _))))).symm

variable (U X G) in
/-- **Inverse images along `j`, functorial over algebras.** -/
def restrict : LocalSystemPoint X G ⥤ LocalSystemPoint U G where
  obj A := restrictObj j A
  map {A C} m := ⟨restrictBunHom j m,
    SchemeTorsor.MapOver.Commutes.of_comp (n := (restrictMap j C).compOver m.toBunHom.torsor rfl)
      (g'' := firstMap j ▷ _ ≫ firstOver X ◁ (algSpec k).map m.toBunHom.map.op)
      (w₂'' := by
        rw [Category.assoc, whisker_exchange, reassoc_of% firstMap_whiskerRight_snd j C]; rfl)
      (w₁'' := by
        rw [Category.assoc, whisker_exchange, reassoc_of% firstMap_whiskerRight_fst j C]; rfl)
      (whisker_exchange j _) (restrictBunHom_hom j m).symm (whisker_exchange (firstMap j) _).symm
      (restrictMap_commutes j A)
      ((restrictMap_commutes j C).compOver m.comm rfl rfl _ _)⟩
  map_id A := Hom.ext (BunPoint.Hom.ext rfl ((restrictMap j A).isPullback.hom_ext
    ((restrictBunHom_hom j (𝟙 A)).trans ((Category.comp_id _).trans (Category.id_comp _).symm))
    (by
      refine (restrictBunHom j (𝟙 A)).torsor.isPullback.w.trans ?_
      rw [show (restrictBunHom j (𝟙 A)).map = 𝟙 _ from rfl]
      simp
      exact (Category.id_comp _).symm)))
  map_comp m n := Hom.ext (restrictBunHom_comp j m n)

/-- It lies over algebras. -/
theorem restrict_toAlgebra : restrict U X j G ⋙ toAlgebra U G = toAlgebra X G :=
  rfl

end ClassicalLanglands.LocalSystemPoint

end
