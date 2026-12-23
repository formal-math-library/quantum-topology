/-
The functor of points and coupons into the skein category of a region of the plane, and its images
in disjoint planes of a surface.
-/
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.FamilyPoints
import Canon.Published2.SkeinCategory.InducedUnion
import Canon.Published2.SkeinPoint

/-!
# Points and coupons

The functor `Published2.SkeinPoint.functor` sends a colour to its point at the centre of the unit
square and a morphism to its coupon.  The functors `RibbonGraphB.SkeinCat.couponFunctorAux` and
`RibbonGraphB.SkeinCat.pointCoupon`, built from chosen drawings of the coupons, are this functor.
The functor of several variables `RibbonGraphB.SkeinCat.pointsOf`, of points and coupons at
disjoint embedded planes of a surface, is this functor in each variable, followed by the functor
`Published2.SkeinCategory.inducedUnion` that the embedding of the disjoint union of the planes
induces.

## Main results

* `Published2.Links.SkeinPoint.couponFunctorAux_eq_functor`
* `Published2.Links.SkeinPoint.pointCoupon_eq_functor`
* `Published2.Links.SkeinPoint.pointsOf_eq_pi_functor_comp`
-/

open CategoryTheory TopologicalSpace RibbonGraphB
open scoped ContDiff Manifold

universe w v u

namespace Published2.Links.SkeinPoint

open Published2.SkeinPoint

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (r : TensorCat.RibbonStructure C)

/-- The functor of points and coupons built from chosen drawings of the coupons is the functor
`Published2.SkeinPoint.functor`, over every region of the plane that contains the unit square. -/
theorem couponFunctorAux_eq_functor {U : Opens (ℝ × ℝ)} (hU : Set.Icc (0 : ℝ × ℝ) 1 ⊆ U)
    (hle : openSquareOpens ≤ U) :
    SkeinCat.couponFunctorAux k r.twist r.isRibbon hU hle = functor k r hU := by
  have hc : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ U :=
    hU ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hF : SkeinCat.IsCouponFunctor k r.twist hc
      (SkeinCat.couponFunctorAux k r.twist r.isRibbon hU hle) :=
    ⟨fun V => congrArg (SkeinCat.obj k r.twist) (SkeinCat.point_toSurface_inclusion hle _ _ V true),
      fun _ _ f _ hT => (SkeinCat.arrow_mk_homMk_single k r.twist hle
        (E := SkeinCat.couponDiagram f) (by rw [SkeinCat.couponDiagram_figure]; exact hT)).symm⟩
  have h : ∃! F : C ⥤ SkeinCat k r.twist U, SkeinCat.IsCouponFunctor k r.twist hc F :=
    ⟨_, hF, fun G hG => SkeinCat.functor_point_coupon_unique k r.twist hle hG.2 hF.2⟩
  have hE : functor k r hU = h.exists.choose := dif_pos h
  rw [hE]
  exact SkeinCat.functor_point_coupon_unique k r.twist hle hF.2 h.exists.choose_spec.2

/-- The functor of points and coupons into the skein category of the whole plane. -/
theorem pointCoupon_eq_functor :
    SkeinCat.pointCoupon k r.twist r.isRibbon = functor k r (U := ⊤) fun _ _ => trivial :=
  couponFunctorAux_eq_functor k r _ _

/-- **Points and coupons at disjoint planes of a surface.** The functor of several variables is
the functor of points and coupons in each variable, followed by the functor induced by the
embedding of the disjoint union of the planes. -/
theorem pointsOf_eq_pi_functor_comp {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (ℝ × ℝ) N] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] {U : Opens N} {n : ℕ}
    {φ : Fin n → PlaneEmbedding N} (hφ : PlaneEmbedding.PairwiseDisjoint φ)
    (hle : ∀ i, (φ i).range ≤ U) :
    SkeinCat.pointsOf k r.twist r.isRibbon hφ hle =
      Functor.pi (fun _ => functor k r (U := ⊤) fun _ _ => trivial) ⋙
        SkeinCategory.inducedUnion k r.twist (fun i => (φ i).toFun) (U := fun _ => ⊤) hle hφ
          (fun i p _ => (φ i).mem_range p) (fun i => (φ i).injective.injOn)
          fun i p _ => (φ i).det_pos p := by
  rw [← pointCoupon_eq_functor]
  rfl

end Published2.Links.SkeinPoint
