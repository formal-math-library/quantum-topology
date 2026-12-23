import Canon.ClassicalLanglands.Picard.Maps
import Canon.Lemmas.SatakeTheory.DerivedFoundations.ClassicalFibration

/-!
# Pairs of points of schemes

The prestack in groupoids of a product of two schemes is the product of their prestacks.

## Main definitions

* `ClassicalLanglands.schemeMap f`: the map of prestacks of a morphism of schemes.
* `ClassicalLanglands.schemePair V W`: pairs of points as points of the product.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DerivedGeometry
open DerivedGeometry.ClassicalPrestack

noncomputable section

namespace ClassicalLanglands

variable {k : CommRingCat.{u}} {U V W : Over (Spec k)}

/-- The map of points of a morphism of schemes. -/
def schemeMap (f : V ⟶ W) :
    (schemePrestack V).toBasedCategory ⥤ᵇ (schemePrestack W).toBasedCategory :=
  ofFunctorMap ((Scheme.schemePoints k).map f)

theorem schemeMap_comp (f : U ⟶ V) (g : V ⟶ W) :
    schemeMap (f ≫ g) = (schemeMap f).comp (schemeMap g) := by
  rw [schemeMap, Functor.map_comp]
  rfl

/-- Points over isomorphic algebras are moved alike by a square of algebras. -/
private theorem point_square {R R' S S' : CommAlgCat.{u} k} (i : R ≅ S) (j : R' ≅ S') {f : R ⟶ R'}
    {g : S ⟶ S'} (h : f ≫ j.hom = i.hom ≫ g) {b : (algSpec k).obj (.op S) ⟶ W}
    {b' : (algSpec k).obj (.op S') ⟶ W} (hb : (algSpec k).map g.op ≫ b = b') :
    (algSpec k).map f.op ≫ (algSpec k).map i.inv.op ≫ b = (algSpec k).map j.inv.op ≫ b' := by
  rw [← hb, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← op_comp, ← op_comp,
    (Iso.inv_comp_eq i).2 (((Iso.eq_comp_inv j).2 h).trans (Category.assoc _ _ _))]

variable (V W)

/-- A pair of points is a point of the product. -/
def schemePair : ((schemePrestack V).prod (schemePrestack W)).toBasedCategory ⥤ᵇ
    (schemePrestack (V ⊗ W)).toBasedCategory where
  obj P := ⟨P.fst.1, lift P.fst.2 ((algSpec k).map P.iso.inv.op ≫ P.snd.2)⟩
  map {P Q} φ := ⟨φ.fst.1, (comp_lift _ _ _).trans
    (congrArg₂ lift φ.fst.2 (point_square P.iso Q.iso φ.w φ.snd.2))⟩
  w := rfl

/-- The first point of a pair. -/
theorem nonempty_schemePair_fst : Nonempty ((schemePair V W).comp (schemeMap (fst V W)) ⟶
    fiberProductFst (schemePrestack V).toFinal (schemePrestack W).toFinal) :=
  ⟨{ app P := ⟨𝟙 P.fst.1, ((congrArg (· ≫ _) ((algSpec k).map_id _)).trans
        (Category.id_comp _)).trans (lift_fst P.fst.2 _)⟩
     naturality _ _ _ := Subtype.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
     isHomLift' P := IsHomLift.of_fac' _ _ _ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id (𝟙 P.fst.1))).symm }⟩

/-- The second point of a pair. -/
theorem nonempty_schemePair_snd : Nonempty ((schemePair V W).comp (schemeMap (snd V W)) ⟶
    fiberProductSnd (schemePrestack V).toFinal (schemePrestack W).toFinal) :=
  ⟨{ app P := ⟨P.iso.hom, (congrArg (_ ≫ ·) (lift_snd P.fst.2 _)).trans
        (((algSpec k).mapIso P.iso.op).hom_inv_id_assoc _)⟩
     naturality _ _ φ := Subtype.ext φ.w
     isHomLift' P := IsHomLift.of_fac' _ _ _ rfl P.base_eq
        ((SatakeTheory.DerivedFoundations.prod_iso_hom P).trans
          ((Category.id_comp _).trans (Category.id_comp _)).symm) }⟩

end ClassicalLanglands

end
