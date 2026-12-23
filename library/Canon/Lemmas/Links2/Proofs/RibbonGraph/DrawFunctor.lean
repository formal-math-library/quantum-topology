import Canon.Lemmas.FurtherNotions.Proofs.StandardCoupons
import Canon.Published2.GraphRibbon

/-!
# The ribbon category of expressions and the ribbon category of drawings

The official ribbon category of coloured ribbon graphs, `Published2.GraphRibbon.ribbonStructure`,
has expressions in elementary graphs as morphisms, up to the moves. The proofs also use the ribbon
category `RibbonDiagramB.OtherBridge.classRibbonCategory` of linear combinations of ribbon diagrams
over the square, up to motions of space. Drawing the expressions is a functor from the first
category to the second one. It carries the braiding, the duals and the twist of the first to those
of the second, and two expressions have one image only if they are related by the moves.

The coupons of an expression are drawn between rows that are bracketed to the right: a motion of
space keeps the places at which the ribbons are attached to a coupon, and these depend on the
bracketing.

## Main definitions and results

* `Published2.Links.RibbonGraph.drawFunctor`: the functor, braided by
  `Published2.Links.RibbonGraph.braidedDrawFunctor`.
* `Published2.Links.RibbonGraph.drawFunctor_map_twist`: it carries the twist to the twist.
* `Published2.Links.RibbonGraph.drawFunctor_map_coevaluation`,
  `Published2.Links.RibbonGraph.drawFunctor_map_evaluation`: it carries the duals to the duals.
* `Published2.Links.RibbonGraph.faithful_drawFunctor`: it is faithful.
-/

universe w v u

open CategoryTheory MonoidalCategory RibbonGraphB
open RibbonDiagramB RibbonDiagramB.OtherBridge FurtherNotions.StandardCoupons

noncomputable section

namespace Published2.Links.RibbonGraph

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (k : Type w) [CommRing k]

attribute [local instance] RibbonCat.monoidalCategory RibbonCat.braidedCategory
  RibbonCat.rightRigidCategory classRibbonCategory

variable {C} in
/-- The product of the points of a row of signed colours. -/
abbrev drawRow (X : GraphCat C) : RibbonCat k C := (classReading k).row X

/-- The functor from expressions in elementary graphs to ribbon diagrams over the square: a row of
signed colours goes to the product of its points, the class of an expression to the class of the
drawings of the expression with its coupons between rows that are bracketed to the right. -/
def drawFunctor : GraphCat C ⥤ RibbonCat k C where
  obj X := drawRow k X
  map {X Y} f := Quotient.liftOn (s := GraphCat.isotopy X Y) f
    (fun T => (classReading k).value (standard T))
    fun _ _ h => (drawnReading k).value_eq_of_rowsValue_eq (value_standard_eq h)
  map_id _ := rfl
  map_comp f g := by
    obtain ⟨T, rfl⟩ := GraphCat.Hom.mk_surjective f
    obtain ⟨T', rfl⟩ := GraphCat.Hom.mk_surjective g
    rfl

/-- The functor is strictly monoidal. -/
instance monoidalDrawFunctor : (drawFunctor C k).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun {X Y} f Z => by
        obtain ⟨T, rfl⟩ := GraphCat.Hom.mk_surjective f
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact (tensorHom_id _ _).symm
      μIso_hom_natural_right := fun {X Y} Z f => by
        obtain ⟨T, rfl⟩ := GraphCat.Hom.mk_surjective f
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact (id_tensorHom _ _).symm
      associativity := fun X Y Z => by
        show 𝟙 (drawRow k X ⊗ drawRow k Y) ▷ drawRow k Z ≫ 𝟙 _ ≫
            (α_ (drawRow k X) (drawRow k Y) (drawRow k Z)).hom =
          (α_ (drawRow k X) (drawRow k Y) (drawRow k Z)).hom ≫
            drawRow k X ◁ 𝟙 (drawRow k Y ⊗ drawRow k Z) ≫ 𝟙 _
        simp
      left_unitality := fun X => by
        show (λ_ (drawRow k X)).hom = 𝟙 (𝟙_ _) ▷ drawRow k X ≫ 𝟙 _ ≫ (λ_ (drawRow k X)).hom
        simp
      right_unitality := fun X => by
        show (ρ_ (drawRow k X)).hom = drawRow k X ◁ 𝟙 (𝟙_ _) ≫ 𝟙 _ ≫ (ρ_ (drawRow k X)).hom
        simp }

/-- It carries the crossings of rows to the crossings of ribbon diagrams. -/
instance braidedDrawFunctor : (drawFunctor C k).Braided where
  braided X Y := by
    show 𝟙 _ ≫ (β_ (drawRow k X) (drawRow k Y)).hom =
      (β_ (drawRow k X) (drawRow k Y)).hom ≫ 𝟙 _
    simp

/-- **The twists agree**: a full turn of the strands of a row is drawn by the twist of the product
of its points. -/
theorem drawFunctor_map_twist (X : GraphCat C) :
    (drawFunctor C k).map (GraphRibbon.ribbonStructure.twist.hom.app X) =
      (Canon.RibbonCategory.twist ((drawFunctor C k).obj X)).hom :=
  rfl

variable {C} in
/-- The row with one upward end. -/
abbrev upRow (V : C) : GraphCat C := FreeMonoidalCategory.of (V, true)

/-- The duals agree: the unit of the duality of a row with one upward end is drawn by the unit of
the duality of its point. -/
theorem drawFunctor_map_coevaluation (V : C) :
    (drawFunctor C k).map (η_ (upRow V) (upRow V)ᘁ) =
      η_ (upPoint k V) (upPoint k V)ᘁ ≫
        (𝟙 (upPoint k V) ⊗ₘ eqToHom (endObject_eq_pointObject k (V, false))) :=
  (coevaluation_eq_cup k V).symm

/-- The duals agree: the counit of the duality of a row with one upward end is drawn by the counit
of the duality of its point. -/
theorem drawFunctor_map_evaluation (V : C) :
    (eqToHom (endObject_eq_pointObject k (V, false)) ⊗ₘ 𝟙 (upPoint k V)) ≫
        (drawFunctor C k).map (ε_ (upRow V) (upRow V)ᘁ) =
      ε_ (upPoint k V) (upPoint k V)ᘁ :=
  (evaluation_eq_cap k V).symm

/-- **Expressions with one drawing are related by the moves.** -/
instance faithful_drawFunctor [Nontrivial k] : (drawFunctor C k).Faithful where
  map_injective {X Y} f g h := by
    obtain ⟨T, rfl⟩ := GraphCat.Hom.mk_surjective f
    obtain ⟨T', rfl⟩ := GraphCat.Hom.mk_surjective g
    obtain ⟨D, hD⟩ := isDrawn (standard T)
    obtain ⟨D', hD'⟩ := isDrawn (standard T')
    have e := (value_comp_rowEq k (standard T) hD).symm.trans
      ((congrArg (· ≫ _) h).trans (value_comp_rowEq k (standard T') hD'))
    have e' : D.toHom k = D'.toHom k := (cancel_epi (rowEq k X).hom).1 e
    have hi : D.Isomorphic D' :=
      (Equivalence.eqvGen_iff (Relation.EqvGen.is_equivalence Diagram.IsotopicB)).1
        (Quot.eqvGen_exact (Finsupp.single_left_injective (one_ne_zero (α := k)) e'))
    refine GraphCat.Hom.sound ((isotopicB_standard T).symm.trans
      (.trans ?_ (isotopicB_standard T')))
    exact FurtherNotions.RibbonPresentation.isotopicB_of_isDeformableTo hD hD'
      (hi.isDeformableTo (isCentred_boundary X) (isCentred_boundary Y))

end Published2.Links.RibbonGraph
