import Canon.Lemmas.InfinityCat.PathFibreProductComparison
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.HomotopyFiber

/-!
# Homotopy fibre products and fibre products by paths

Over a point the fibre product by paths of two maps to a Kan complex is their homotopy fibre
product, and the maps of a commutative square into the two, by constant paths, correspond.

## Main results

* `Published3.Links.HomotopyFibreProduct.comparison`: the isomorphism of the two.
* `Published3.Links.HomotopyFibreProduct.lift_comparison`: the maps of a commutative square.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet Canon
open InfinityCat

noncomputable section

namespace Published3.Links.HomotopyFibreProduct

/-- A simplicial set over the point. -/
abbrev overPoint (X : SSet.{u}) : Over (Δ[0] : SSet.{u}) :=
  Over.mk (stdSimplex.isTerminalObj₀.from X)

variable {W X Y Z : SSet.{u}}

/-- A map over the point. -/
abbrev mapOverPoint (f : X ⟶ Y) : overPoint X ⟶ overPoint Y :=
  Over.homMk f (stdSimplex.isTerminalObj₀.hom_ext _ _)

variable [SSet.KanComplex Z] (f : X ⟶ Z) (g : Y ⟶ Z)

/-- The fibre product by paths over the point, as a simplicial set. -/
abbrev pointPaths : SSet.{u} :=
  (pathFibreProduct (mapOverPoint f) (mapOverPoint g)).left

/-- The family of paths of the homotopy fibre product, over the point. -/
abbrev evalPath : homotopyFiberProduct f g ⟶ VerticalPath (overPoint Z).hom :=
  VerticalPath.curry _ (h := stdSimplex.isTerminalObj₀.from _) (hofibEval f g)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The homotopy fibre product maps to the fibre product by paths. -/
def toPaths : homotopyFiberProduct f g ⟶ pointPaths f g :=
  pullback.lift
    (pullback.lift (hofibSource f g) (hofibTarget f g) (stdSimplex.isTerminalObj₀.hom_ext _ _))
    (evalPath f g) (by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, imagesOfPair, pullback.lift_fst,
          pullback.lift_fst_assoc, VerticalPath.ends_fst, VerticalPath.comp_source,
          VerticalPath.whiskerRight_curry_ev]
        exact (ι₀_hofibEval f g).symm
      · rw [Category.assoc, Category.assoc, imagesOfPair, pullback.lift_snd,
          pullback.lift_snd_assoc, VerticalPath.ends_snd, VerticalPath.comp_target,
          VerticalPath.whiskerRight_curry_ev]
        exact (ι₁_hofibEval f g).symm)

theorem toPaths_fst : toPaths f g ≫ (pathFibreProduct.fst _ _).left = hofibSource f g :=
  (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)

theorem toPaths_snd : toPaths f g ≫ (pathFibreProduct.snd _ _).left = hofibTarget f g :=
  (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)

theorem toPaths_homotopy :
    toPaths f g ▷ Δ[1] ≫ pathFibreProduct.homotopy _ _ = hofibEval f g := by
  change pullback.lift _ _ _ ▷ Δ[1] ≫ pullback.snd _ _ ▷ Δ[1] ≫ _ = _
  rw [← comp_whiskerRight_assoc, pullback.lift_snd, VerticalPath.whiskerRight_curry_ev]

/-- The fibre product by paths over the point maps to the homotopy fibre product. -/
def ofPaths : pointPaths f g ⟶ homotopyFiberProduct f g :=
  toFiberProduct (pathFibreProduct.fst _ _).left (pathFibreProduct.snd _ _).left
    (pathFibreProduct.homotopy _ _) (pathFibreProduct.ι₀_homotopy _ _)
    (pathFibreProduct.ι₁_homotopy _ _)

theorem ofPaths_eval :
    ofPaths f g ▷ Δ[1] ≫ hofibEval f g = pathFibreProduct.homotopy _ _ :=
  toFiberProduct_whiskerRight_hofibEval (f := f) (g := g) _ _ _ _ _

/-- The fibre product by paths over the point is the homotopy fibre product. -/
def comparison : pointPaths f g ≅ homotopyFiberProduct f g where
  hom := ofPaths f g
  inv := toPaths f g
  hom_inv_id := by
    refine pathFibreProduct.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, toPaths_fst]
      rfl
    · rw [Category.assoc, toPaths_snd]
      rfl
    · rw [comp_whiskerRight_assoc, toPaths_homotopy, ofPaths_eval f g, id_whiskerRight,
        Category.id_comp]
  inv_hom_id := by
    refine hofib_hom_ext (toPaths_fst f g) (toPaths_snd f g) ?_
    rw [comp_whiskerRight_assoc, ofPaths_eval, toPaths_homotopy, id_whiskerRight,
      Category.id_comp]

variable {f g}

/-- The maps of a commutative square into the two fibre products correspond. -/
theorem lift_comparison (p : W ⟶ X) (q : W ⟶ Y) (w : p ≫ f = q ≫ g) :
    (pathFibreProduct.lift (f := mapOverPoint f) (g := mapOverPoint g) (mapOverPoint p)
      (mapOverPoint q) (Over.OverMorphism.ext w)).left ≫ (comparison f g).hom =
        homotopyFiberProduct.lift p q w := by
  rw [← Iso.eq_comp_inv]
  obtain ⟨h₁, h₂, h₃⟩ := pathFibreProduct.lift_projections (f := mapOverPoint f)
    (g := mapOverPoint g) (mapOverPoint p) (mapOverPoint q) (Over.OverMorphism.ext w)
  refine pathFibreProduct.hom_ext (h₁.trans ?_) (h₂.trans ?_) (h₃.trans ?_)
  · exact (congrArg (homotopyFiberProduct.lift p q w ≫ ·) (toPaths_fst f g)).symm
  · exact (congrArg (homotopyFiberProduct.lift p q w ≫ ·) (toPaths_snd f g)).symm
  · have e : homotopyFiberProduct.lift p q w = toFiberProduct p q (fst W Δ[1] ≫ p ≫ f)
        (by rw [ι₀_fst_assoc]) (by rw [ι₁_fst_assoc, w]) := by
      refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun b => ?_
      refine HomotopyFiberProductSimplex.ext rfl rfl ?_
      change fst _ _ ≫ yonedaEquiv.symm ((p ≫ f).app l b) =
        yonedaEquiv.symm b ▷ Δ[1] ≫ fst W Δ[1] ≫ p ≫ f
      rw [whiskerRight_fst_assoc, yonedaEquiv_symm_comp]
    rw [comp_whiskerRight_assoc]
    refine Eq.trans ?_ (congrArg (homotopyFiberProduct.lift p q w ▷ Δ[1] ≫ ·)
      (toPaths_homotopy f g)).symm
    rw [e]
    exact (toFiberProduct_whiskerRight_hofibEval (f := f) (g := g) _ _ _ _ _).symm

end Published3.Links.HomotopyFibreProduct

end
