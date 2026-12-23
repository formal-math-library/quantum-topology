import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Canon.Lemmas.LanglandsStatement.Hecke.DiscMaps
import Canon.Lemmas.LanglandsStatement.Hecke.PuncturedAt

/-!
# The affine schemes of punctured discs in the product

For a smooth projective curve the affine scheme of the functions on a punctured disc is the open
piece of the disc off the punctured graphs; its maps to the product commute with restriction.

## Main definitions

* `LanglandsStatement.PuncturedDiscData.toDisc`: this open immersion into the disc.

## Main results

* `LanglandsStatement.PuncturedDiscData.opensRange_toDisc`
* `LanglandsStatement.PuncturedDiscData.toDisc_comp`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands

namespace LanglandsStatement.PuncturedDiscData

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {D : PuncturedDiscData X}
  {i : Spec (discRing D.tuple) ⟶ pullback X.hom (testScheme D.algebra).hom}
  (hi : IsDiscInclusion D.tuple i)

/-- The inclusion of a punctured disc, as the affine scheme of its functions, into the disc. -/
def toDisc : testScheme (functionsFunctor.obj D) ⟶ discTupleOver i :=
  Over.homMk (hi.isAffineOpen_puncturedAt (I := {p // p ∈ D.points}) D.puncturedLabels).fromSpec
    (by
      show _ ≫ i ≫ (X ⊗ testScheme D.algebra).hom = Spec.map D.functionsStructureMap
      let hV := hi.isAffineOpen_puncturedAt (I := {p // p ∈ D.points}) D.puncturedLabels
      have hV' : hV.fromSpec = Spec.map (toPuncturedAt D.tuple D.puncturedLabels) := by
        refine ((isAffineOpen_top (Spec (discRing D.tuple))).map_fromSpec hV
          (homOfLE le_top).op).symm.trans ?_
        rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
        exact (Spec.map_comp _ _).symm
      refine (congrArg (· ≫ _) hV').trans ((congrArg (_ ≫ ·) hi.comp_hom).trans ?_)
      exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map (Category.assoc _ _ _)))

instance : IsOpenImmersion (toDisc hi).left :=
  IsAffineOpen.isOpenImmersion_fromSpec _

/-- Its range is the disc off the punctured graphs. -/
theorem opensRange_toDisc :
    (toDisc hi).left.opensRange =
      puncturedAt D.tuple (Set.range (Subtype.val : D.puncturedLabels → {p // p ∈ D.points})) :=
  (IsAffineOpen.opensRange_fromSpec _).trans
    (congrArg (puncturedAt D.tuple) Subtype.range_val).symm

variable {D' : PuncturedDiscData X}
  {i' : Spec (discRing D'.tuple) ⟶ pullback X.hom (testScheme D'.algebra).hom}
  (hi' : IsDiscInclusion D'.tuple i')

/-- Restriction of punctured discs lies over the change of test scheme. -/
theorem toDisc_comp (f : D ⟶ D') :
    testHom (functionsFunctor.map f) ≫ toDisc hi ≫ discTupleOverι i =
      toDisc hi' ≫ discTupleOverι i' ≫ X ◁ testHom f.map := by
  refine Over.OverMorphism.ext ?_
  have ht : testMap (X := X) (testHom f.map) = (X ◁ testHom f.map).left := by
    apply pullback.hom_ext
    · exact ((pullback.lift_fst _ _ _).trans (Category.comp_id _)).trans
        (Over.whiskerLeft_left_fst _).symm
    · exact (pullback.lift_snd _ _ _).trans (Over.whiskerLeft_left_snd _).symm
  show Spec.map (functionsMap f) ≫ _ ≫ i = _ ≫ i' ≫ _
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ i) (IsAffineOpen.SpecMap_appLE_fromSpec (Spec.map (isSubtuple f).discMap)
    (hi.isAffineOpen_puncturedAt (I := {p // p ∈ D.points}) D.puncturedLabels)
    (hi'.isAffineOpen_puncturedAt (I := {p // p ∈ D'.points}) D'.puncturedLabels)
    (puncturedAt_le f))).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (hi.discMap_comp (isSubtuple f) hi').trans (congrArg (i' ≫ ·) ht)

end LanglandsStatement.PuncturedDiscData
