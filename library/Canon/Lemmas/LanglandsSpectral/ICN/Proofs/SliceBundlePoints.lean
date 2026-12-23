import Canon.Lemmas.HigherCat.RigidifiedHoPullback
import Canon.Lemmas.InfinityCat.PathFibreProduct.FibreHoPullback
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.BundleOfPoint
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ClassicalSquare

/-!
# The bundle of a point over the affine of a family

A point over an ordinary algebra of a fibre product by paths of the affine of a family with a map
to the bundles on two charts has as bundle a family that receives a map from the given one.

## Main results

* `LanglandsSpectral.PoleChart.exists_hom_fibreFamilyPoint_eq`
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry InfinityCat
open DerivedGeometry DerivedGeometry.Prestack
open SSet (leftFibrations overFibreMap)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

/-- At a point of a fibre product by paths the images of the two projections are connected in the
fibre. -/
theorem π₀_mk_fst_eq_snd_of_point {B : SSet.{u}} {X U V : Over B} {f : X ⟶ V} {g : U ⟶ V}
    (hV : leftFibrations V.hom) {s : B _⦋0⦌}
    (m : Δ[0] ⟶ pullback (pathFibreProduct f g).hom (SSet.const (X := Δ[0]) s)) :
    SSet.π₀.mk (SSet.yonedaEquiv
        (m ≫ overFibreMap (pathFibreProduct.fst f g) s ≫ overFibreMap f s)) =
      SSet.π₀.mk (SSet.yonedaEquiv
        (m ≫ overFibreMap (pathFibreProduct.snd f g) s ≫ overFibreMap g s)) := by
  have := InfinityCat.kanComplex_fibre_of_leftFibration hV s
  have h := HigherCat.π₀_mk_fst_eq_snd
    (SSet.pullbackFibreMap f.left (Over.w f) (SSet.const (X := Δ[0]) s))
    (SSet.pullbackFibreMap g.left (Over.w g) (SSet.const (X := Δ[0]) s))
    (SSet.yonedaEquiv (m ≫ pathFibreProduct.toFibreHoPullback f g s))
  rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp] at h
  refine Eq.trans ?_ (h.trans ?_) <;> refine congrArg (fun t => SSet.π₀.mk (SSet.yonedaEquiv t)) ?_
  · refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp [pathFibreProduct.toFibreHoPullback, SSet.pullbackFibreMap, overFibreMap]
  · refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp [pathFibreProduct.toFibreHoPullback, SSet.pullbackFibreMap, overFibreMap]

namespace PoleChart

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} (P : PoleChart X) {BG : DerivedGeometry.Prestack k}
  {fX : (chartFamilies H P.C).animatedPoints ⟶ (P.bundleStack BG).obj}

/-- **The bundle of a point over the affine of a family is a family under it.** -/
theorem exists_hom_fibreFamilyPoint_eq
    (c₀ : ChartFamily H P.C) {U : Over (animatedAlgebras k : SSet.{u + 1})}
    (g : U ⟶ (P.bundleStack BG).obj) (R₀ : CommAlgCat.{u} k)
    (m : Δ[0] ⟶ pullback (pathFibreProduct (pointSliceMap (classicalPoint fX c₀)) g).hom
      (SSet.const (X := Δ[0]) (discretePoint R₀))) :
    ∃ (b : ChartFamily H P.C) (hb : b.base = R₀) (_ : c₀ ⟶ b),
      SSet.π₀.mk (SSet.yonedaEquiv (fibreFamilyPoint (r := ChartFamily.algebra H P.C) fX hb)) =
        SSet.π₀.mk (SSet.yonedaEquiv (m ≫
          overFibreMap (pathFibreProduct.snd (pointSliceMap (classicalPoint fX c₀)) g) _ ≫
            overFibreMap g _)) := by
  have := animatedAlgebras.quasicategory k
  let σ := pointSliceMap (classicalPoint fX c₀)
  obtain ⟨θ, hθ, hθw⟩ := exists_underSliceMap fX (c₀ : (chartFamilies H P.C).obj)
  obtain ⟨t, ht⟩ := (hθw R₀).bijective_mapπ₀.2
    (SSet.π₀.mk (SSet.yonedaEquiv (m ≫ overFibreMap (pathFibreProduct.fst σ g) _)))
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective t
  rw [SSet.mapπ₀_mk] at ht
  obtain ⟨y, hy, rfl⟩ := exists_fibrePointOfObj_eq
    (r := (pointsUnder (P := chartFamilies H P.C) (c₀ : (chartFamilies H P.C).obj)).p) z
  refine ⟨y.1, hy, y.2, Eq.trans ?_ (π₀_mk_fst_eq_snd_of_point (P.bundleStack BG).property m)⟩
  refine Eq.trans ?_ ((SSet.mapπ₀_mk (overFibreMap σ _) _).symm.trans
    ((congrArg (SSet.mapπ₀ (overFibreMap σ _)) ht).trans ((SSet.mapπ₀_mk _ _).trans
      (congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans
        (congrArg SSet.yonedaEquiv (Category.assoc _ _ _)))))))
  refine Eq.trans ?_ (congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).trans
    (congrArg ((overFibreMap σ _).app _) (SSet.yonedaEquiv_comp _ _))))
  refine congrArg (fun t => SSet.π₀.mk (SSet.yonedaEquiv t))
    (pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  refine (fibreFamilyPoint_fst (r := ChartFamily.algebra H P.C) fX hy).trans ?_
  symm
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ σ.left) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _))))).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ θ.left ≫ σ.left)
    (fibrePointOfObj_fst _ hy))).trans ((congrArg (_ ≫ ·) hθ).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ fX.left)
    ((SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))))

end PoleChart

end LanglandsSpectral

end
