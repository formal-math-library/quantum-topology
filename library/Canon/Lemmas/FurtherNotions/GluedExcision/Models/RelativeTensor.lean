import Canon.Lemmas.FurtherNotions.GluedExcision.Models.BarConstruction
import Canon.Lemmas.FurtherNotions.GluedExcision.Ends

/-!
# Relative tensor products as colimits over the disc-like subsets

A cocone under the values of a pair of modules on the disc-like open subsets of `[-1, 1]` exhibits
its vertex as the relative tensor product of the two modules exactly when it is a colimit cocone.

## Main results

* `FurtherNotions.GluedExcision.isRelativeTensorProduct_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat Set FactorizationHomology
  IntervalOp

namespace FurtherNotions.GluedExcision

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {B : (IntervalOp.{u} univ).1 ⟶ V}
  {T : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ V}

/-- An algebra on `[-1, 1]` inverts, in the underlying ∞-category, the isotopy equivalences. -/
theorem isInvertibleEdge_of_isIsotopyEquivalence (hT : IsAlgebra (Icc (-1 : ℝ) 1) q T)
    {d : nerve (Disc.{u} (Icc (-1 : ℝ) 1)) ⟶ (underlying q : SSet.{u + 1})}
    (hd : d ≫ (underlying q).ι = nerveMap (Disc.single (Icc (-1 : ℝ) 1)) ≫ T)
    {U U' : Disc.{u} (Icc (-1 : ℝ) 1)} (a : U ⟶ U')
    (ha : IsIsotopyEquivalence (Icc (-1) 1) U.down.1 U'.down.1) :
    IsInvertibleEdge (Edge.mk' (d.app (op ⦋1⦌) (ComposableArrows.mk₁ a))) := by
  have := hT.1
  have he : (d.app (op ⦋1⦌) (ComposableArrows.mk₁ a)).1 =
      ((inclEdge.{u} ha.isDiscLike_left ha.isDiscLike_right ha.subset).map T).edge :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hd (op ⦋1⦌)) (ComposableArrows.mk₁ a)).trans
      (congrArg (T.app (op ⦋1⦌)) (nerveMap_app_mk₁ (Disc.single (Icc (-1 : ℝ) 1)) a))
  obtain ⟨e, he', hinv⟩ := exists_invertible_fibre_edge (q := q) (s := NFin.pt 1)
    (hT.2.2 _ _ ha) (by
      obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1
        (d.app (op ⦋1⦌) (ComposableArrows.mk₁ a)).2
      obtain rfl : f = SimplexCategory.σ 0 := Subsingleton.elim _ _
      rw [← he]
      exact hf.symm)
  obtain rfl : e = d.app (op ⦋1⦌) (ComposableArrows.mk₁ a) := Subtype.ext (he'.trans he.symm)
  exact hinv

/-- **Relative tensor products as colimits.**  A cocone under the values of a pair of modules on the
disc-like open subsets of `[-1, 1]` exhibits its vertex as the relative tensor product of the two
modules exactly when it is a colimit cocone in the underlying ∞-category. -/
theorem isRelativeTensorProduct_iff (hT : IsModulePair q B T)
    {c : nerve (Disc.{u} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1})}
    {x : (underlying q : SSet.{u + 1}) _⦋0⦌}
    (h₀ : ι₀ ≫ c ≫ (underlying q).ι = nerveMap (Disc.single (Icc (-1 : ℝ) 1)) ≫ T)
    (h₁ : ι₁ ≫ c = SSet.const x) :
    IsRelativeTensorProduct q B T (c ≫ (underlying q).ι) ↔ IsColimitCocone c x := by
  have := hT.2.1.1.isCoCartesianFibration.1
  have : Quasicategory (underlying q : SSet.{u + 1}) := quasicategory_fibre q _
  rw [← isColimitCocone_containsEnds_iff h₁
    (isInvertibleEdge_of_isIsotopyEquivalence hT.2.1 ((Category.assoc _ _ _).trans h₀))]
  refine ⟨fun h => ?_, fun h => ⟨hT, h₀, c, x, rfl, h₁,
    exists_bar_of_isColimitCocone hT.2.1 h₀ h⟩⟩
  obtain ⟨c', x', hc, hx, hcol⟩ := isColimitCocone_containsEnds_of_isRelativeTensorProduct h
  obtain rfl : c' = c := (cancel_mono (underlying q).ι).1 hc
  let U : Disc.{u} (Icc (-1 : ℝ) 1) := ⟨∅, isDiscLike_empty _⟩
  obtain rfl : x' = x := const_injective_of_vertex (nerveEquiv.symm U) (hx.symm.trans h₁)
  exact hcol

end FurtherNotions.GluedExcision
