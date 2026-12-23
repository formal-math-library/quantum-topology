/-
The cocone of a factorization homology of marked surfaces at a surface without marks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedKanUniversal
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedPairDetect
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.UnmarkedKanExtension

/-!
# The cocone at a surface is the colimit cocone of factorization homology

Let `𝔾` be a map from marked surfaces to presentable linear categories.  The cocone `surfaceTaut S`
has as legs the functors that `𝔾` assigns to the embeddings of unions of discs in the surface `S`
without marks.  It is the cocone whose universal property defines factorization homology: the
tautological cocone on the discs over `S` (`InfinityCat.subcomplexOverCocone`), followed by the
functor that `𝔾` gives on surfaces without marks.

The values of `𝔾` are families of one category; here they are replaced by this category.

## Main results

* `Published2.Links.FactorizationHomology.imageTri_surfaceMap_surfaceCocone`: the functors and
  isomorphisms of `surfaceTaut S` are the values of `𝔾` at the triangles of embeddings of discs in
  `S`.
* `Published2.Links.FactorizationHomology.isUniversal_surfaceCocone`: if the functor on surfaces is
  a factorization homology, then `surfaceTaut S` is universal among the cocones on the unions of
  discs in `S`, for every small surface `S`.
-/

universe w

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.OperadicNerve
open FactorizationHomology FactorizationHomology.Bridge FactorizationHomology.Bridge.DiskFunctor
open FactorizationHomology.Bridge.DiskFunctor.LinearStructure
open PrTensor PrTensor.PrOp.Fam MarkedPointSurface

noncomputable section

namespace Published2.Links.FactorizationHomology

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}

/-- The path of embeddings of surfaces without marks among those that hit every mark. -/
abbrev unmarkedPath {X Y Z : Surface.{w + 1} false} {f : X ⟶ Y} {g : Y ⟶ Z} {e : X ⟶ Z}
    (γ : Path e (f ≫ g)) :
    Path (unmarkedCovered.map e) (unmarkedCovered.map f ≫ unmarkedCovered.map g) :=
  (γ.map (continuous_induced_rng.2 (continuous_unmarkedFunctor_map X Z) :
    Continuous fun f : X ⟶ Z => unmarkedCovered.map f)).cast rfl (unmarkedCovered.map_comp f g).symm

/-- The morphism of one-member families of an embedding of surfaces without marks. -/
theorem famFunctor_unmarked_single {X Y : Surface.{w + 1} false} (f : X ⟶ Y) :
    (famFunctor (U' := MarkedPointSurface.forget.{w + 1})
        (hC' := MarkedPointSurface.continuous_comp.{w + 1})
        (hC := Surface.continuous_comp.{w + 1} false) unmarkedFunctor).map
      ((Fam.single (U := Surface.forget.{w + 1} false) (hC := Surface.continuous_comp.{w + 1} false)
        fun {_ _} f => Surface.injective_forget_false_map f).map f) =
      (coveredSingle.map (unmarkedCovered.map f)).1 := by
  refine Subtype.ext (funext fun i => ?_)
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

/-- A triangle of embeddings of surfaces without marks is one of embeddings that hit every mark. -/
theorem unmarkedUnderlying_underTriangle {X Y Z : Surface.{w + 1} false} (f : X ⟶ Y) (g : Y ⟶ Z)
    {e : X ⟶ Z} (γ : Path e (f ≫ g)) :
    unmarkedUnderlying.app (op ⦋2⦌)
        (underTriangle (fun {_ _} f => Surface.injective_forget_false_map f) f g γ) =
      coveredToMarked.app (op ⦋2⦌) (underTriangle injective_coveredForget_map
        (unmarkedCovered.map f) (unmarkedCovered.map g) (unmarkedPath γ)) := by
  refine Subtype.ext (Subtype.ext (Eq.trans ?_ (coveredToMarked_underTriangle _ _ _).symm))
  exact (nerveMap_triangle continuous_unmarkedFunctor_map _ _ _).trans
    (OperadicNerve.triangle_congr (famFunctor_unmarked_single f) (famFunctor_unmarked_single g)
      fun t => by exact famFunctor_unmarked_single (γ t))

variable (𝔾) in
/-- The map that `𝔾` gives on surfaces without marks. -/
abbrev surfaceMap : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶ PrOp.{w} k :=
  unmarkedUnderlying ≫ (underlying (Mkd2Op.{w + 1}).2).ι ≫ 𝔾

/-- The value at a triangle of embeddings of surfaces without marks is the value at the same
triangle of embeddings that hit every mark. -/
theorem imageTri_surfaceMap {X Y Z : Surface.{w + 1} false} (f : X ⟶ Y) (g : Y ⟶ Z)
    {e : X ⟶ Z} (γ : Path e (f ≫ g)) :
    imageTri (surfaceMap 𝔾) (underTriangle (fun {_ _} f => Surface.injective_forget_false_map f)
        f g γ) (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) =
      imageTri (coveredMap 𝔾) (underTriangle injective_coveredForget_map
        (unmarkedCovered.map f) (unmarkedCovered.map g) (unmarkedPath γ))
        (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) :=
  congrArg (fun τ : (underlying (Mkd2Op.{w + 1}).2 : SSet.{w + 2}) _⦋2⦌ =>
    imageTri ((underlying (Mkd2Op.{w + 1}).2).ι ≫ 𝔾) τ (by decide : (0 : Fin 3) ≤ 1)
      (by decide : (1 : Fin 3) ≤ 2)) (unmarkedUnderlying_underTriangle f g γ)

variable (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)

/-- The category at a surface without marks. -/
abbrev surfaceValue (S : Surface.{w + 1} false) : Pr.{w, w, w + 1} k :=
  markedSingleValue h (unmarkedCovered.obj S)

/-- The functor that `𝔾` gives on the unions of discs: `surfaceReading 𝔾`, with every one-member
family of categories replaced by its member. -/
def surfaceFunctor :
    DiskFunctor.{w, w + 1} (Surface.continuous_comp.{w + 1} false) (Surface.IsDiskUnion false) :=
  (surfaceReading 𝔾).conj (fun U => Cat.of (surfaceValue h U.1).carrier)
    (fun U => oneIncl (readObj_coveredSingle h (unmarkedCovered.obj U.1)))
    (fun U => oneEval (readObj_coveredSingle h (unmarkedCovered.obj U.1)))
    (fun _ => oneIncl_comp_oneEval _) (fun _ => oneEval_comp_oneIncl _)

/-- The functors of embeddings of unions of discs are cocontinuous and linear. -/
theorem good_surfaceFunctor {X Y : {X : Surface.{w + 1} false // X.IsDiskUnion false}}
    (f : X.1 ⟶ Y.1) :
    IsCocontinuousLinear (D := surfaceValue h X.1) (E := surfaceValue h Y.1)
      (((surfaceFunctor h).map X Y).obj ⟨f⟩) :=
  additive_linear_preservesColimits_oneMap (readObj_coveredSingle h (unmarkedCovered.obj X.1))
    (readObj_coveredSingle h (unmarkedCovered.obj Y.1)) _
    (index_readHom_coveredSingle h (unmarkedCovered.map f))

/-- The presentable linear structures of the values. -/
def surfaceLinear : (surfaceFunctor h).LinearStructure k where
  preadditive X := (asPresentable (surfaceValue h X.1)).preadditive
  linear X := (asPresentable (surfaceValue h X.1)).linear
  isLocallyPresentable X := (asPresentable (surfaceValue h X.1)).isLocallyPresentable
  map_additive f := (good_surfaceFunctor h f).1
  map_linear f := (good_surfaceFunctor h f).2.1
  map_preservesColimits f := (good_surfaceFunctor h f).2.2

/-- The functors of the identities are the identities. -/
theorem isStrictId_surfaceFunctor : (surfaceFunctor h).IsStrictId :=
  DiskFunctor.IsStrictId.conj _ _ _ _ _ _
    (DiskFunctor.IsStrictId.comap _ _ _ _ (isStrictId_markedReading 𝔾))

/-- The cocone `surfaceTaut S`, with every one-member family of categories replaced by its
member. -/
def surfaceCocone (S : Surface.{w + 1} false) :
    (surfaceFunctor h).PathCocone S (surfaceValue h S).carrier :=
  DiskFunctor.PathCocone.conj (F := surfaceReading 𝔾)
    (fun U => Cat.of (surfaceValue h U.1).carrier)
    (fun U => oneIncl (readObj_coveredSingle h (unmarkedCovered.obj U.1)))
    (fun U => oneEval (readObj_coveredSingle h (unmarkedCovered.obj U.1)))
    (fun _ => oneIncl_comp_oneEval _) (fun _ => oneEval_comp_oneIncl _)
    ((surfaceTaut S).postcomp (oneEval (readObj_coveredSingle h (unmarkedCovered.obj S))))

/-- The legs of the cocone are cocontinuous and linear. -/
theorem isLinearLeg_surfaceCocone (S : Surface.{w + 1} false)
    (X : {X : Surface.{w + 1} false // X.IsDiskUnion false}) (f : X.1 ⟶ S) :
    (surfaceLinear h).IsLinearLeg (E := asPresentable (surfaceValue h S))
      ((surfaceCocone h S).cocone.leg X f) := by
  obtain ⟨h₁, h₂, h₃⟩ := additive_linear_preservesColimits_oneMap
    (readObj_coveredSingle h (unmarkedCovered.obj X.1))
    (readObj_coveredSingle h (unmarkedCovered.obj S)) _
    (index_readHom_coveredSingle h (unmarkedCovered.map f))
  exact ⟨h₁, h₂, h₃⟩

/-- **The cocone consists of the values at the embeddings of discs.**  Let `a : D ⟶ D'` be an
embedding of unions of discs, `f' : D' ⟶ S` and `f : D ⟶ S` embeddings in a surface, and `γ` a path
from `f` to the composite of `a` and `f'`.  The value of `𝔾` at this triangle consists of the
functor of `a`, the legs of `surfaceTaut S` at `f'` and `f`, and the isomorphism of `surfaceTaut S`
given by `γ`. -/
theorem imageTri_surfaceMap_surfaceCocone {S : Surface.{w + 1} false}
    {D D' : {X : Surface.{w + 1} false // X.IsDiskUnion false}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ S)
    {f : D.1 ⟶ S} (γ : Path f (a ≫ f')) :
    imageTri (surfaceMap 𝔾) (underTriangle (fun {_ _} f => Surface.injective_forget_false_map f)
        a f' γ) (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) =
      coconeTriangle (surfaceCocone h S) (isLinearLeg_surfaceCocone h S)
        (Path.Homotopic.Quotient.mk γ) :=
  (imageTri_surfaceMap a f' γ).trans (imageTri_coveredMap_eq h (unmarkedCovered.map a)
    (unmarkedCovered.map f') (unmarkedPath γ) _ _ _ _ fun x => ⟨congrArg (fun Φ => Φ.obj x)
      (congrArg (fun Ψ => ((oneIncl (readObj_coveredSingle h (unmarkedCovered.obj D.1)) ⋙
        Hom.functor (readHom (markedData 𝔾) (X := ⟨unmarkedOne.obj D.1, trivial⟩)
          (Y := ⟨unmarkedOne.obj D'.1, trivial⟩) (unmarkedOne.map a))) ⋙ Ψ) ⋙
          Hom.functor (readHom (markedData 𝔾) (X := ⟨unmarkedOne.obj D'.1, trivial⟩)
            (Y := ⟨unmarkedOne.obj S, trivial⟩) (unmarkedOne.map f')) ⋙
            oneEval (readObj_coveredSingle h (unmarkedCovered.obj S)))
      (oneEval_comp_oneIncl (readObj_coveredSingle h (unmarkedCovered.obj D'.1))).symm), by
    refine (NatTrans.comp_app _ _ x).trans ?_
    refine (congrArg₂ (· ≫ ·) rfl (DiskFunctor.PathCocone.conjCell_hom_app
      (F := surfaceReading 𝔾)
      (fun U => Cat.of (surfaceValue h U.1).carrier)
      (fun U => oneIncl (readObj_coveredSingle h (unmarkedCovered.obj U.1)))
      (fun U => oneEval (readObj_coveredSingle h (unmarkedCovered.obj U.1)))
      (fun _ => oneEval_comp_oneIncl _) _ a f' (a ≫ f') rfl x)).trans ?_
    exact (congrArg (_ ≫ ·) (congrArg (· ≫ _) (Category.comp_id _))).trans
      (Category.assoc _ _ _).symm⟩)

/-- At unions of discs the map has the triangles of the functor read from it. -/
theorem imageTri_surfaceMap_taut {D D' D'' : {X : Surface.{w + 1} false // X.IsDiskUnion false}}
    (a : D.1 ⟶ D'.1) (b : D'.1 ⟶ D''.1) {c : D.1 ⟶ D''.1} (α : Path c (a ≫ b)) :
    imageTri (surfaceMap 𝔾) (underTriangle (fun {_ _} f => Surface.injective_forget_false_map f)
        a b α) (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) =
      sideTriangle (Pick.taut (L := surfaceLinear h) (Large := IsLargeSurface.{w + 1, w}) D''
        (not_isLargeSurface_of_isDiskUnion D''.2)) (Path.Homotopic.Quotient.mk α) :=
  (imageTri_surfaceMap a b α).trans (imageTri_coveredMap_eq h (unmarkedCovered.map a)
    (unmarkedCovered.map b) (unmarkedPath α) _ _ _ _ fun x => ⟨congrArg (fun Φ => Φ.obj x)
      (congrArg (fun Ψ => ((oneIncl (readObj_coveredSingle h (unmarkedCovered.obj D.1)) ⋙
        Hom.functor (readHom (markedData 𝔾) (X := ⟨unmarkedOne.obj D.1, trivial⟩)
          (Y := ⟨unmarkedOne.obj D'.1, trivial⟩) (unmarkedOne.map a))) ⋙ Ψ) ⋙
          Hom.functor (readHom (markedData 𝔾) (X := ⟨unmarkedOne.obj D'.1, trivial⟩)
            (Y := ⟨unmarkedOne.obj D''.1, trivial⟩) (unmarkedOne.map b)) ⋙
            oneEval (readObj_coveredSingle h (unmarkedCovered.obj D''.1)))
      (oneEval_comp_oneIncl (readObj_coveredSingle h (unmarkedCovered.obj D'.1))).symm), by
    refine (NatTrans.comp_app _ _ x).trans ?_
    refine Eq.trans (congrArg₂ (· ≫ ·) rfl (NatTrans.comp_app _ _ x)) ?_
    rw [eqToIso.hom]
    exact (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (eqToHom_app _ x))).trans
      (Category.assoc _ _ _).symm⟩)

/-- **For a factorization homology the cocone is universal.**  Suppose that the functor `F` which
`𝔾` gives on surfaces without marks is the factorization homology with coefficients in a disk
algebra `A`.  Then at every small surface `S` the cocone `surfaceTaut S` is universal among the
cocones on the unions of discs in `S`. -/
theorem isUniversal_surfaceCocone {A : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}
    {F : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
      (underlying (PrOp.proj.{w} k) : SSet.{w + 2})}
    (hF : F ≫ (underlying (PrOp.proj k)).ι = surfaceMap 𝔾)
    (hFH : IsSurfaceFactorizationHomology.{w + 1, w} false false (PrOp.proj k) A F)
    (S : Surface.{w + 1} false) [hS : Small.{w} S] :
    (surfaceLinear h).IsUniversal (D := asPresentable (surfaceValue h S)) (surfaceCocone h S) := by
  obtain ⟨pick, hpick⟩ := exists_pick (surfaceLinear h)
  refine isUniversal_of_isColimitCocone_map (fun {_ _} f => Surface.injective_forget_false_map f)
    (surfaceMap 𝔾) pt_mem_disks_iff rfl (fun {_ _} f => isLargeSurface_of_hom f) pick
    (fun D => not_isLargeSurface_of_isDiskUnion D.2) hpick (isStrictId_surfaceFunctor h)
    (fun {_ _ _} a b {_} α => imageTri_surfaceMap_taut h a b α) (not_not.2 hS) (surfaceCocone h S)
    (isLinearLeg_surfaceCocone h S)
    (fun {_ _} a f' {_} γ => imageTri_surfaceMap_surfaceCocone h a f' γ) ?_
    (m := Mfld2Op.vertex S)
    (h := subcomplexOverCocone (Mfld2Op.{w + 1} false).2 (Disk2Op.{w + 1} false false)
      (Mfld2Op.vertex S) ≫ F) (x := F.app _ (Mfld2Op.vertex S)) ?_ ?_ (hFH.2.2 S hS)
  · refine Eq.trans ?_ (readObj_coveredSingle h (unmarkedCovered.obj S))
    refine Eq.symm ((CellMap.obj_eq_family _ _).trans ?_)
    refine (congrArg (fun G : (coveringPart.{w}.sub : SSet.{w + 2}) ⟶ PrOp.{w} k =>
      PrOp.family (G.app (op ⦋0⦌) (partVertex (P := coveringPart.{w})
        ⟨unmarkedOne.obj S, trivial⟩))) (CellMap.toHom_ofHom 𝔾)).trans ?_
    exact congrArg PrOp.family (congrArg (𝔾.app (op ⦋0⦌)) (congrArg Subtype.val
      (unmarkedUnderlying_vertex S)).symm)
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hF)
  · exact congrArg (fun g : _ ⟶ PrOp.{w} k => g.app (op ⦋0⦌) (Mfld2Op.vertex S)) hF

end Published2.Links.FactorizationHomology

end
