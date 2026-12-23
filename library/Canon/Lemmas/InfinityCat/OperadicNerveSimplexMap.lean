/-
The continuous families of morphisms of families that the simplices of the mapping objects of
the operadic nerve are.
-/
import Canon.FactorizationHomology.SurfaceOperad
import Canon.Lemmas.InfinityCat.CoherentChains

/-!
# Simplices of the mapping objects of the category of families

The mapping objects of the simplicial category of finite families of objects of a topological
category are the singular simplicial sets of the spaces of morphisms of families, so that a
simplex of a mapping object is a continuous family of morphisms of families parametrised by a
topological simplex.

* `OperadicNerve.Fam.simplexMap x`: the continuous family of morphisms of the simplex `x`.
* `OperadicNerve.Fam.simplexMap_sComp`, `OperadicNerve.Fam.simplexMap_constSimplex`: the
  families of a composite and of a constant simplex.
* `OperadicNerve.Fam.over_indexFunctor_iff`: a simplex lies over a map of pointed sets exactly
  when all the morphisms of its family have this index map.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace InfinityCat

namespace OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

namespace Fam

/-- The continuous family of morphisms of families, parametrised by the topological simplex,
that a simplex of a mapping object of the simplicial category of families is. -/
noncomputable def simplexMap {X Y : Fam U hC} {d : SimplexCategoryᵒᵖ}
    (x : (sHom X Y).obj d) : C(stdSimplex ℝ (Fin (d.unop.len + 1)), X ⟶ Y) :=
  TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d x

/-- A simplex of a mapping object is determined by its continuous family of morphisms. -/
theorem simplexMap_injective {X Y : Fam U hC} {d : SimplexCategoryᵒᵖ} :
    Function.Injective (simplexMap : (sHom X Y).obj d → _) :=
  (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d).injective

/-- The family of the composite of two simplices of mapping objects is the pointwise composite
of their families. -/
theorem simplexMap_sComp {X Y Z : Fam U hC} {d : SimplexCategoryᵒᵖ}
    (x : (sHom X Y).obj d) (y : (sHom Y Z).obj d) (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    simplexMap (CoherentNerve.sComp x y) t = simplexMap x t ≫ simplexMap y t := by
  have hc : sHomComp X Y Z = Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of (X ⟶ Y))
      (TopCat.of (Y ⟶ Z)) ≫ TopCat.toSSet.map (eComp TopCat X Y Z) := rfl
  set w := (Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z))).app d
    (x, y) with hw
  have h1 : (TopCat.toSSet.map (CartesianMonoidalCategory.fst (TopCat.of (X ⟶ Y))
      (TopCat.of (Y ⟶ Z)))).app d w = x :=
    congrArg (fun φ => φ.app d (x, y))
      (Functor.Monoidal.μ_fst TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z)))
  have h2 : (TopCat.toSSet.map (CartesianMonoidalCategory.snd (TopCat.of (X ⟶ Y))
      (TopCat.of (Y ⟶ Z)))).app d w = y :=
    congrArg (fun φ => φ.app d (x, y))
      (Functor.Monoidal.μ_snd TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z)))
  change simplexMap ((sHomComp X Y Z).app d (x, y)) t = _
  rw [hc]
  change (eComp TopCat X Y Z) (TopCat.toSSetObjEquiv _ d w t) = _
  rw [← h1, ← h2]
  rfl

/-- The family of the constant simplex at a morphism is constant. -/
theorem simplexMap_constSimplex {X Y : Fam U hC} (f : X ⟶ Y) (d : SimplexCategoryᵒᵖ)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    simplexMap (CoherentNerve.constSimplex f d) t = f := by
  unfold CoherentNerve.constSimplex
  rw [homEquiv'_eq]
  rfl

/-- The continuous family of morphisms of the simplex that a continuous family of morphisms
gives is this family. -/
theorem simplexMap_toSSetObjEquiv_symm {X Y : Fam U hC} {d : SimplexCategoryᵒᵖ}
    (F : C(stdSimplex ℝ (Fin (d.unop.len + 1)), X ⟶ Y)) :
    simplexMap ((TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d).symm F) = F :=
  (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d).apply_symm_apply F

/-- A simplex of a mapping object lies over a map `γ` of pointed sets, for the functor to
pointed finite sets, exactly when every morphism of its family has the index map `γ`: the
index map is locally constant and the simplex is connected. -/
theorem over_indexFunctor_iff {X Y : Fam U hC}
    (γ : (indexFunctor U hC).obj X ⟶ (indexFunctor U hC).obj Y) {d : SimplexCategoryᵒᵖ}
    (x : (sHom X Y).obj d) :
    CoherentNerve.Over (indexFunctor U hC) γ x ↔ ∀ t, Hom.index (simplexMap x t) = γ := by
  have hv : ∀ i : Fin (d.unop.len + 1),
      (indexFunctor U hC).map ((homEquiv' X Y).symm
        ((sHom X Y).map (SimplexCategory.const ⦋0⦌ d.unop i).op x)) =
      Hom.index (simplexMap x (stdSimplex.map (SimplexCategory.const ⦋0⦌ d.unop i) default)) :=
    fun i => by
      rw [homEquiv'_symm_eq]
      rfl
  constructor
  · intro h t
    have : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
      isPreconnected_iff_preconnectedSpace.1
        (convex_stdSimplex ℝ (Fin (d.unop.len + 1))).isPreconnected
    have hloc : IsLocallyConstant fun t => Hom.index (simplexMap x t) :=
      (isLocallyConstant_hom_index X Y).comp_continuous (simplexMap x).continuous
    rw [hloc.apply_eq_of_preconnectedSpace t
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ d.unop 0) default), ← hv 0]
    exact h 0
  · intro h i
    rw [hv i]
    exact h _

end Fam

end OperadicNerve

end InfinityCat
