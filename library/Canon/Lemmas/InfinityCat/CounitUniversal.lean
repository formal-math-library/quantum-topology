import Canon.InfinityCat.OppositeEdge
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.TwoCellComponents
import Canon.Lemmas.InfinityCat.UniversalArrowIso

/-!
# Counits as universal arrows

For an adjunction `f ⊣ g` of quasicategories and an object `y` an edge `ε : f N ⟶ y` that is the
image of an isomorphism `N ≅ g y` followed by the counit is a universal arrow of the opposite of
`f`: composition with it identifies `Map(M, N)` with `Map(f M, y)`.

See more: Lurie, *Higher topos theory*, Proposition 5.2.2.8.

## Main results

* `InfinityCat.TwoCells.isUniversalArrow_opEdge_of_counit`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.TwoCells

attribute [local instance] homCategoryQCat

variable {C D : SSet.QCat.{u}} {f : C ⟶ D} {g : D ⟶ C}

/-- An edge with the class of the image of an isomorphism followed by the counit is a universal
arrow of the opposite functor. -/
theorem isUniversalArrow_opEdge_of_counit (a : Bicategory.Adjunction f g) (y : D.obj _⦋0⦌)
    {N : C.obj _⦋0⦌} (m : Edge N (g.hom.app _ y)) (hm : IsInvertibleEdge m)
    (ε : Edge (f.hom.app _ N) y)
    (hε : HomotopyCategory.homMk ε.toTruncated =
      HomotopyCategory.homMk (m.map f.hom).toTruncated ≫ app a.counit y) :
    IsUniversalArrow (d := opObjEquiv.symm N) (opFunctor.map f.hom) (opEdge ε) := by
  have : Quasicategory C.obj := C.property
  have : Quasicategory D.obj := D.property
  have : Quasicategory C.obj.op := JoyalHorn.quasicategory_op
  have : Quasicategory D.obj.op := JoyalHorn.quasicategory_op
  obtain ⟨u, u₀, u₁, hu⟩ := exists_twoCell_eq a.unit
  obtain ⟨c, c₀, c₁, hc⟩ := exists_twoCell_eq a.counit
  let adj : InfinityCat.Adjunction f g :=
    { unit := u
      counit := c
      ι₀_unit := u₀
      ι₁_unit := u₁
      ι₀_counit := c₀
      ι₁_counit := c₁
      left_triangle := (leftZigzag_twoCell_iff u c u₀ u₁ c₀ c₁).1
        (by rw [hu, hc]; exact a.left_triangle)
      right_triangle := (rightZigzag_twoCell_iff u c u₀ u₁ c₀ c₁).1
        (by rw [hu, hc]; exact a.right_triangle) }
  let e : Edge (f.hom.app _ (g.hom.app _ y)) y := componentEdge (f := g ≫ f) (g := 𝟙 D) c c₀ c₁ y
  obtain ⟨e', he', huniv⟩ := adj.op.isUnitTransformation.2.2 (opObjEquiv.symm y)
  have he : IsUniversalArrow (d := opObjEquiv.symm (g.hom.app _ y)) (opFunctor.map f.hom)
      (opEdge e) := by
    obtain rfl : e' = opEdge e := Edge.ext (he'.trans (congrArg (fun z => opObjEquiv.symm (c.app _ z))
      (Prod.ext (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => D.obj.map φ.op y) (Subsingleton.elim _ _))
        (asOrderHom_injective fun i => by fin_cases i <;> rfl))))
    exact huniv
  have hε' : HomotopyCategory.homMk ε.toTruncated =
      HomotopyCategory.homMk (m.map f.hom).toTruncated ≫ HomotopyCategory.homMk e.toTruncated := by
    refine hε.trans (congrArg (_ ≫ ·) ?_)
    rw [← hc]
    exact app_twoCell c c₀ c₁ y
  obtain ⟨s⟩ := (nonempty_compStruct_iff (m.map f.hom) e ε).2 hε'.symm
  obtain ⟨t⟩ := nonempty_compStruct_opEdge s
  have := (isInvertibleEdge_iff_isIso_homMk (opEdge m)).1
    ((isInvertibleEdge_iff_edge _).1 hm.opEdge)
  refine he.of_homMk_eq (opEdge m) ?_
  refine ((nonempty_compStruct_iff _ _ _).1 ⟨t.ofEq rfl ?_ rfl⟩)
  exact congrArg Edge.edge (opEdge_map f.hom m).symm

end InfinityCat.TwoCells
