import Canon.Lemmas.LanglandsSpectral.SL.Dilatation.Proofs.LiftedMaps

/-!
# Extending maps out of an extension to the discs

A simplex of maps out of a cell extension `P` of `A` into `X` over `x` extends to one between the
discs `P[x, e]` and `X[x, e]`, by the pullback square of discs.

## Main definitions and results

* `LanglandsSpectral.Dilatation.discExtend`, with `discExtend_collapse`.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory
  DerivedGeometry DerivedGeometry.CellExtension CommDGAlgCat CoherentNerve InfinityCat
  InfinityCat.KanExtensions
open LanglandsSpectral.SliceNerve

noncomputable section

namespace LanglandsSpectral.Dilatation

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A X : (semifreeAlgebras k).Obj}
  {g : zeroCycles A.1}

variable (g) in
/-- The disc of a cell extension, on the image of `g`. -/
abbrev extensionDisc (P : CellExtension A.1) : (semifreeAlgebras k).Obj :=
  discObj (semifreeTotal P) (zeroCyclesMap P.incl g)

variable (g) in
/-- The map of discs along a cell extension. -/
abbrev extensionDiscMap (P : CellExtension A.1) : discObj A g ⟶ extensionDisc g P :=
  homOfMap (X := discObj A g) (Y := extensionDisc g P) (discMap P.incl rfl)

/-- The square of discs, on maps. -/
theorem isPullback_preHom_discMap (P : CellExtension A.1) (Z : (semifreeAlgebras k).Obj) :
    IsPullback (preHom (extensionDiscMap g P) Z)
      (preHom (homOfMap (X := semifreeTotal P) (Y := extensionDisc g P) (discIncl _)) Z)
      (preHom (homOfMap (X := A) (Y := discObj A g) (discIncl g)) Z)
      (preHom (homOfMap (X := A) (Y := semifreeTotal P) P.incl) Z) :=
  isPullback_preHom (A := A) (B := discObj A g) (C := semifreeTotal P) (P := extensionDisc g P)
    (isPullback_mapsPrecomp_discMap (φ := P.incl) rfl Z.1)

variable (x : A.1 ⟶ X.1) {gX : zeroCycles X.1} (hx : zeroCyclesMap x g = gX)
  (P : CellExtension A.1)

/-- A map out of `P` over `x`, extended to the discs. -/
def discExtend :
    homFibre (homOfMap (X := A) (Y := semifreeTotal P) P.incl) (homOfMap x) ⟶
      liftedHom (extensionDisc g P) (discObj X gX) :=
  (isPullback_preHom_discMap P (discObj X gX)).lift
    (SSet.const (mapVertex (homOfMap (X := discObj A g) (Y := discObj X gX) (discMap x hx))))
    (pullback.fst _ _ ≫
      postHom _ (homOfMap (X := X) (Y := discObj X gX) (discIncl gX))) (by
      rw [Category.assoc, postHom_preHom, pullback.condition_assoc, const_postHom,
        const_preHom, SSet.comp_const]
      exact congrArg (fun e : A ⟶ discObj X gX => SSet.const (mapVertex e))
        ((homOfMap_comp_eq (X := A) (Y := discObj A g) (Z := discObj X gX)
          (discIncl_discMap hx)).trans (homOfMap_comp _ _)))

theorem discExtend_discMap :
    discExtend x hx P ≫ preHom (extensionDiscMap g P) (discObj X gX) =
      SSet.const (mapVertex (homOfMap (X := discObj A g) (Y := discObj X gX) (discMap x hx))) :=
  IsPullback.lift_fst _ _ _ _

theorem discExtend_discIncl :
    discExtend x hx P ≫ preHom (homOfMap (X := semifreeTotal P) (Y := extensionDisc g P)
        (discIncl _)) (discObj X gX) =
      pullback.fst _ _ ≫ postHom _ (homOfMap (X := X) (Y := discObj X gX) (discIncl gX)) :=
  IsPullback.lift_snd _ _ _ _

/-- The extension lies over the maps out of `P`. -/
theorem discExtend_collapse :
    discExtend x hx P ≫ postHom _ (homOfMap (X := discObj X gX) (Y := X) (collapse gX)) =
      pullback.fst _ _ ≫ preHom (homOfMap (X := extensionDisc g P) (Y := semifreeTotal P)
        (collapse _)) X := by
  let a := homOfMap (X := A) (Y := semifreeTotal P) P.incl
  let c := homOfMap (X := discObj A g) (Y := A) (collapse g)
  refine (isPullback_preHom_discMap P X).hom_ext ?_ ?_
  · have h₁ : extensionDiscMap g P ≫
        homOfMap (X := extensionDisc g P) (Y := semifreeTotal P) (collapse _) = c ≫ a :=
      (homOfMap_comp_eq (discMap_collapse rfl)).trans (homOfMap_comp _ _)
    have h₂ : homOfMap (X := discObj A g) (Y := discObj X gX) (discMap x hx) ≫
        homOfMap (X := discObj X gX) (Y := X) (collapse gX) = c ≫ homOfMap x :=
      (homOfMap_comp_eq (discMap_collapse hx)).trans (homOfMap_comp _ _)
    rw [Category.assoc, postHom_preHom, ← Category.assoc, discExtend_discMap, const_postHom,
      Category.assoc, ← preHom_comp, h₁, h₂, preHom_comp, pullback.condition_assoc, const_preHom,
      SSet.comp_const]
  · rw [Category.assoc, postHom_preHom, ← Category.assoc, discExtend_discIncl,
      Category.assoc, Category.assoc, ← preHom_comp]
    refine congrArg (pullback.fst _ _ ≫ ·) ?_
    rw [homOfMap_comp_eq (discIncl_collapse (zeroCyclesMap P.incl g)), preHom_homOfMap,
      postHom_homOfMap, postHom_homOfMap]
    refine (Functor.map_comp _ _ _).symm.trans (congrArg SSet.uliftFunctor.{u + 1, u}.map ?_)
    rw [← mapsPostcomp_comp, discIncl_collapse]
    refine Eq.trans ?_ (mapsPrecomp_id X.1).symm
    ext d φ
    apply (mapsUnderFormsEquiv P.total X.1 d).injective
    exact (mapsUnderFormsEquiv_postcomp _ d φ).trans
      (by rw [tensorFormsHom_id]; exact Category.comp_id _)

end LanglandsSpectral.Dilatation
