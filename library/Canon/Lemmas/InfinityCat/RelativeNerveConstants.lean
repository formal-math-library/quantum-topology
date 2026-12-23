import Canon.InfinityCat.Cofinal
import Canon.Lemmas.InfinityCat.RelativeNerveSections

/-!
# Constant sections of relative nerves

A map from a constant diagram at a simplicial set `B` to a diagram gives a map from `B` to the
sections over the nerve of the relative nerve of the diagram.

## Main definitions

* `InfinityCat.RelativeNerve.constantsOver`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat.Monadicity

noncomputable section

namespace InfinityCat.RelativeNerve

open Export (relativeNerve)

variable {I : Type u} [SmallCategory I] {P : I ⥤ SSet.{u}} {B : SSet.{u}}
  (c : (Functor.const I).obj B ⟶ P)

/-- The family of a map out of a constant diagram on the product with the parameters. -/
def constantFamily : Family (fst (nerve I) B) P where
  val k a := (c.app (lastObj (fst (nerve I) B) a)).app (op k) a.2
  compat {k l} ψ a := by
    refine Eq.trans ?_ (NatTrans.naturality_apply (c.app (lastObj (fst (nerve I) B) a)) ψ.op a.2)
    exact (congr($(congr($(c.naturality (lastTransition (fst (nerve I) B) ψ a)).app (op l)))
      (B.map ψ.op a.2))).symm

/-- The map to the sections over the nerve: a simplex `b` goes to `(a, s) ↦ c(s^* b)`. -/
def constantsOver : B ⟶ InfinityCat.mapOver (𝟙 (nerve I)) (Export.relativeNerve.proj P) where
  app n := ↾fun b => ⟨(nerve I ◁ SSet.yonedaEquiv.symm b) ≫ (constantFamily c).toHom, by
    rw [Category.assoc, Family.toHom_proj, whiskerLeft_fst]
    exact (Category.comp_id _).symm⟩
  naturality n m f := by
    refine ConcreteCategory.hom_ext _ _ fun b => Subtype.ext ?_
    change (nerve I ◁ SSet.yonedaEquiv.symm (B.map f b)) ≫ (constantFamily c).toHom =
      (nerve I ◁ stdSimplex.map f.unop) ≫
        (nerve I ◁ SSet.yonedaEquiv.symm b) ≫ (constantFamily c).toHom
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    refine congrArg (fun g => nerve I ◁ g ≫ (constantFamily c).toHom) ?_
    ext d x
    exact (B.map_comp_apply f (stdSimplex.objEquiv x).op b).symm

/-- The section of a simplex. -/
theorem constantsOver_app_val {n : SimplexCategoryᵒᵖ} (b : B.obj n) :
    ((constantsOver c).app n b).1 =
      (nerve I ◁ SSet.yonedaEquiv.symm b) ≫ (constantFamily c).toHom :=
  rfl

end InfinityCat.RelativeNerve
