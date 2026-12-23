import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.Associator

/-!
# The inverse of the associator of a dicategory object

The inverses of the associators of 1-cells of a dicategory object give 2-morphisms that move the
brackets of a threefold composite to the left. They form squares with three 2-morphisms side by
side, and these satisfy the laws of a transformation between pseudofunctors.

* `FurtherNotions.DicategoryAssociator.inverseTight`: the inverse of the associator of three 1-cells.
* `FurtherNotions.DicategoryAssociator.backSquare`: the square of three 2-morphisms; its laws are
  `backSquare_naturality`, `backSquare_id` and `backSquare_comp`.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory AlgebraicTricategory
open StatementNotions StatementNotions.HomBicategory StatementNotions.HomotopyOneCategory
open scoped CategoryTheory.Prod

namespace FurtherNotions.DicategoryAssociator

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c d : ZeroCell C}

/-- The inverse of the associator of three 1-cells, as an isomorphism over identities. -/
def inverseTight (D : HomBicategory C a b) (F : HomBicategory C b c) (G : HomBicategory C c d) :
    Tight (hcomp D (hcomp F G)) (hcomp (hcomp D F) G) :=
  ⟨(assocTight D F G).1.symm, (assocTight D F G).2.1.mapIsoInv, (assocTight D F G).2.2.mapIsoInv⟩

/-- The 2-morphism that it gives is an equivalence. -/
instance isIso_homMk_inverseTight (D : HomBicategory C a b) (F : HomBicategory C b c)
    (G : HomBicategory C c d) : IsIso (homMk (inverseTight D F G).companion) :=
  have s := (assocTight D F G).2
  have s' := (inverseTight D F G).2
  ⟨homMk (assocOne D F G), homMk_companion_comp_symm _ s'.1 s'.2 s.1 s.2,
    homMk_companion_comp_symm _ s.1 s.2 s'.1 s'.2⟩

/-- 3-morphisms that correspond along isomorphisms of 2-cells do so along the inverses. -/
theorem corresponds_symm {D E D' E' : HomBicategory C a b} {f g : D ⟶ E} {f' g' : D' ⟶ E'}
    {p : f.1 ≅ f'.1} {q : g.1 ≅ g'.1} {x : f ⟶ g} {y : f' ⟶ g'} (h : Corresponds p.hom q.hom x y) :
    Corresponds p.symm.hom q.symm.hom y x := by
  have h : x.1 ≫ q.hom = p.hom ≫ y.1 := h
  show y.1 ≫ q.inv = p.inv ≫ x.1
  rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {D D' D'' : HomBicategory C a b} {F F' F'' : HomBicategory C b c}
  {G G' G'' : HomBicategory C c d}

/-- The inverse of the associator of three 2-morphisms is over the inverses of the associators of
1-cells. -/
theorem isOver_assocCell_symm (f : D ⟶ D') (g : F ⟶ F') (h : G ⟶ G') :
    IsOver (inverseTight D F G).1.hom (inverseTight D' F' G').1.hom (assocCell f g h).symm.hom :=
  (isOver_assocCell f g h).inv

/-- The square of three 2-morphisms, from brackets on the right to brackets on the left. -/
def backSquare (f : D ⟶ D') (g : F ⟶ F') (h : G ⟶ G') :
    beside f (beside g h) ≫ (inverseTight D' F' G').companion ≅
      (inverseTight D F G).companion ≫ beside (beside f g) h :=
  companionCell (inverseTight D F G) (inverseTight D' F' G') (assocCell f g h).symm
    (isOver_assocCell_symm f g h)

/-- It is natural in 3-morphisms. -/
theorem backSquare_naturality {f f' : D ⟶ D'} {g g' : F ⟶ F'} {h h' : G ⟶ G'} (x : f ⟶ f')
    (y : g ⟶ g') (z : h ⟶ h') :
    besideMap x (besideMap y z) ▷ (inverseTight D' F' G').companion ≫ (backSquare f' g' h').hom =
      (backSquare f g h).hom ≫ (inverseTight D F G).companion ◁ besideMap (besideMap x y) z :=
  companionCell_naturality _ _ (corresponds_symm (corresponds_assocCell_naturality x y z))

/-- It is compatible with identities. -/
theorem backSquare_id (D : HomBicategory C a b) (F : HomBicategory C b c)
    (G : HomBicategory C c d) :
    (backSquare (𝟙 D) (𝟙 F) (𝟙 G)).hom ≫ (inverseTight D F G).companion ◁
        ((assocSource (composition C) a b c d).mapId ((D, F), G)).hom =
      ((assocTarget (composition C) a b c d).mapId ((D, F), G)).hom ▷
        (inverseTight D F G).companion ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  have k := corresponds_symm (f := beside (beside (𝟙 D) (𝟙 F)) (𝟙 G))
    (g := 𝟙 (hcomp (hcomp D F) G)) (f' := beside (𝟙 D) (beside (𝟙 F) (𝟙 G)))
    (g' := 𝟙 (hcomp D (hcomp F G))) (q := C.id₂.toFunctor.mapIso (assocTight D F G).1)
    (corresponds_assocCell_id D F G)
  have h := companionCell_naturality (isOver_assocCell_symm (𝟙 D) (𝟙 F) (𝟙 G))
    (p' := C.id₂.toFunctor.mapIso (inverseTight D F G).1) (f' := 𝟙 (hcomp D (hcomp F G)))
    (g' := 𝟙 (hcomp (hcomp D F) G)) (isOver_idMap (inverseTight D F G).1.hom) k
  rw [assocTarget_mapId]
  exact h.symm.trans (congrArg (_ ≫ ·) (companionCell_idMap (inverseTight D F G)))

/-- It is compatible with composites. -/
theorem backSquare_comp (f : D ⟶ D') (f' : D' ⟶ D'') (g : F ⟶ F') (g' : F' ⟶ F'')
    (h : G ⟶ G') (h' : G' ⟶ G'') :
    (backSquare (f ≫ f') (g ≫ g') (h ≫ h')).hom ≫ (inverseTight D F G).companion ◁
        ((assocSource (composition C) a b c d).mapComp ((f ×ₘ g) ×ₘ h) ((f' ×ₘ g') ×ₘ h')).hom =
      ((assocTarget (composition C) a b c d).mapComp ((f ×ₘ g) ×ₘ h) ((f' ×ₘ g') ×ₘ h')).hom ▷
          (inverseTight D'' F'' G'').companion ≫ (α_ _ _ _).hom ≫
        beside f (beside g h) ◁ (backSquare f' g' h').hom ≫ (α_ _ _ _).inv ≫
          (backSquare f g h).hom ▷ beside (beside f' g') h' ≫ (α_ _ _ _).hom := by
  have w := isOver_assocCell_symm f g h
  have w' := isOver_assocCell_symm f' g' h'
  have k := companionCell_naturality (isOver_assocCell_symm (f ≫ f') (g ≫ g') (h ≫ h'))
    (f' := beside f (beside g h) ≫ beside f' (beside g' h'))
    (g' := beside (beside f g) h ≫ beside (beside f' g') h')
    (p' := stackIso (assocCell f g h).symm (assocCell f' g' h').symm (w.composable w'))
    (w.stack w') (corresponds_symm (q := stackIso (assocCell f g h) (assocCell f' g' h')
      ((isOver_assocCell f g h).composable (isOver_assocCell f' g' h')))
      (corresponds_assocCell_comp f f' g g' h h'))
  rw [assocTarget_mapComp]
  exact k.symm.trans (congrArg (_ ≫ ·) (companionCell_stack w w'))

end FurtherNotions.DicategoryAssociator
