import Canon.DerivedGeometry.SchemePoints
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.LocalSystemLifts
import Mathlib.CategoryTheory.Elements

/-!
# The bundles with connection of a family

A torsor `P` on `X × S` with a connection along `X` gives, functorially in the points `Spec R ⟶ S`,
bundles with connection on the `X_R`.

## Main definitions

* `LanglandsSpectral.pullbackPoints P c`: the functor.

## Main results

* `LanglandsSpectral.pullbackPoints_toAlgebra`: it lies over algebras.
* `LanglandsSpectral.pullbackPointToFamily_commutes`: the maps to the family carry the connections.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.diagonalNeighbourhood ClassicalLanglands

namespace LanglandsSpectral

variable {k : CommRingCat.{u}} {X G S : Over (Spec k)} [GrpObj G] [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  (P : SchemeTorsor G (X ⊗ S)) (c : P.ConnectionAlongFst)

/-- The points of `S` over algebras. -/
abbrev SchemePoint (S : Over (Spec k)) : Type (u + 1) :=
  ((Scheme.schemePoints k).obj S).Elements

/-- A point of `S`, as a map of schemes. -/
abbrev pointMap (a : SchemePoint S) : (algSpec k).obj (op a.1) ⟶ S :=
  a.2

/-- The map of a map of points. -/
theorem pointMap_comp {a b : SchemePoint S} (f : a ⟶ b) (Y : Over (Spec k)) :
    Y ◁ (algSpec k).map f.1.op ≫ Y ◁ pointMap a = Y ◁ pointMap b := by
  rw [← MonoidalCategory.whiskerLeft_comp]
  exact congrArg (Y ◁ ·) f.2

/-- The inverse image of the family at a point, with its map to the family. -/
abbrev pullbackPointToFamily (a : SchemePoint S) :
    SchemeTorsor.MapOver (X ◁ pointMap a) (P.pullback (X ◁ pointMap a)) P :=
  .ofPullback _ _

/-- The connection of the inverse image at a point. -/
def pullbackPointConnection (a : SchemePoint S) :
    (P.pullback (X ◁ pointMap a)).ConnectionAlongFst where
  iso := ((pullbackPointToFamily P a).exists_commutes (firstOver X ◁ pointMap a)
    (whisker_exchange (firstSnd X) _) (whisker_exchange (firstFst X) _) c.iso).choose
  iso_diag := ((pullbackPointToFamily P a).exists_commutes (firstOver X ◁ pointMap a)
    (whisker_exchange (firstSnd X) _) (whisker_exchange (firstFst X) _)
      c.iso).choose_spec.isIdOnSection (d := firstDiag X ▷ S)
      (whisker_exchange (firstDiag X) _).symm _ _ _ _ c.iso_diag

omit [SmoothOfRelativeDimension 1 X.hom] in
/-- The maps to the family carry the connections. -/
theorem pullbackPointToFamily_commutes (a : SchemePoint S) :
    (pullbackPointToFamily P a).Commutes (firstOver X ◁ pointMap a)
      (whisker_exchange (firstSnd X) _) (whisker_exchange (firstFst X) _)
      (pullbackPointConnection P c a).iso c.iso :=
  ((pullbackPointToFamily P a).exists_commutes (firstOver X ◁ pointMap a)
    (whisker_exchange (firstSnd X) _) (whisker_exchange (firstFst X) _) c.iso).choose_spec

/-- The bundle with connection at a point. -/
def pullbackPoint (a : SchemePoint S) : LocalSystemPoint X G where
  toBunPoint := ⟨a.1, P.pullback (X ◁ pointMap a)⟩
  connection := pullbackPointConnection P c a

/-- The map of bundles of a map of points. -/
def pullbackPointBunHom {a b : SchemePoint S} (f : a ⟶ b) :
    (pullbackPoint P c a).toBunPoint ⟶ (pullbackPoint P c b).toBunPoint where
  map := f.1
  torsor := (pullbackPointToFamily P a).lift (pullbackPointToFamily P b)
    (X ◁ (algSpec k).map f.1.op) (pointMap_comp f X)

/-- It lies over the family. -/
theorem pullbackPointBunHom_hom {a b : SchemePoint S} (f : a ⟶ b) :
    (pullbackPointBunHom P c f).torsor.hom ≫ (pullbackPointToFamily P a).hom =
      (pullbackPointToFamily P b).hom :=
  SchemeTorsor.MapOver.lift_hom_fst _ _ _ (pointMap_comp f X)

/-- The maps of bundles of composites. -/
theorem pullbackPointBunHom_comp {a b e : SchemePoint S} (f : a ⟶ b) (g : b ⟶ e) :
    pullbackPointBunHom P c (f ≫ g) = pullbackPointBunHom P c f ≫ pullbackPointBunHom P c g := by
  refine BunPoint.Hom.ext rfl (Eq.trans ?_
    (BunPoint.torsor_hom_comp (pullbackPointBunHom P c f) (pullbackPointBunHom P c g)).symm)
  refine (pullbackPointToFamily P a).isPullback.hom_ext ?_ ?_
  · exact (pullbackPointBunHom_hom P c (f ≫ g)).trans
      (((Category.assoc _ _ _).trans ((congrArg ((pullbackPointBunHom P c g).torsor.hom ≫ ·)
        (pullbackPointBunHom_hom P c f)).trans (pullbackPointBunHom_hom P c g))).symm)
  · exact (pullbackPointBunHom P c (f ≫ g)).torsor.isPullback.w.trans
      ((congrArg (_ ≫ ·) (LocalSystemPoint.whiskerLeft_algSpec_comp X
        (pullbackPointBunHom P c f) (pullbackPointBunHom P c g))).trans
        (((Category.assoc _ _ _).trans ((congrArg ((pullbackPointBunHom P c g).torsor.hom ≫ ·)
          (pullbackPointBunHom P c f).torsor.isPullback.w).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ X ◁ (algSpec k).map f.1.op)
              (pullbackPointBunHom P c g).torsor.isPullback.w).trans
              (Category.assoc _ _ _))))).symm))

/-- **The bundles with connection of a family at the points of its parameters.** -/
def pullbackPoints : SchemePoint S ⥤ LocalSystemPoint X G where
  obj := pullbackPoint P c
  map {a b} f := ⟨pullbackPointBunHom P c f,
    SchemeTorsor.MapOver.Commutes.of_comp (pointMap_comp f X)
      (pullbackPointBunHom_hom P c f).symm (pointMap_comp f (firstOver X)).symm
      (pullbackPointToFamily_commutes P c a) (pullbackPointToFamily_commutes P c b)⟩
  map_id a := LocalSystemPoint.Hom.ext (BunPoint.Hom.ext rfl
    ((pullbackPointToFamily P a).isPullback.hom_ext
      ((pullbackPointBunHom_hom P c (𝟙 a)).trans (Category.id_comp _).symm)
      ((pullbackPointBunHom P c (𝟙 a)).torsor.isPullback.w.trans
        ((congrArg (_ ≫ ·) (LocalSystemPoint.whiskerLeft_algSpec_id X
          (pullbackPoint P c a).toBunPoint)).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm)))))
  map_comp f g := LocalSystemPoint.Hom.ext (pullbackPointBunHom_comp P c f g)

/-- It lies over algebras. -/
theorem pullbackPoints_toAlgebra :
    pullbackPoints P c ⋙ LocalSystemPoint.toAlgebra X G =
      CategoryOfElements.π ((Scheme.schemePoints k).obj S) :=
  rfl

end LanglandsSpectral
