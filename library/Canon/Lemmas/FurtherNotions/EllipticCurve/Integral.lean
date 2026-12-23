import Canon.Lemmas.FurtherNotions.EllipticCurve.BaseChange
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-!
# The fibres of projective Weierstrass curves

Weierstrass curves are geometrically integral, and they are smooth of relative dimension one if the
discriminant is invertible.

## Main results

* `FurtherNotions.WeierstrassScheme.isIntegral_scheme`: Weierstrass curves over fields are integral.
* `FurtherNotions.WeierstrassScheme.geometricallyConnected_structureMap`: the fibres of a Weierstrass
  curve are geometrically connected.
* `FurtherNotions.WeierstrassScheme.smoothOfRelativeDimension_structureMap`: smoothness.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry
open WeierstrassCurve (Projective)
open scoped WeierstrassCurve.Projective

universe u

noncomputable section

namespace FurtherNotions.WeierstrassScheme

variable {R : Type u} [CommRing R] (W : Projective R)

/-- The charts of a Weierstrass curve over a domain meet. -/
theorem not_disjoint_opensRange_chart [IsDomain R] (i j : Fin 2) :
    ¬ Disjoint (chart W i).opensRange (chart W j).opensRange := by
  have : Nontrivial (OverlapRing W 2 1) := (IsLocalization.injective (OverlapRing W 2 1)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (chartCoord_two_one_ne_zero W))).nontrivial
  obtain ⟨z⟩ : Nonempty (Spec (.of (OverlapRing W 2 1))) := inferInstance
  have h (i : Fin 2) : chart W 1 (overlapInl W z) ∈ (chart W i).opensRange := match i with
    | 0 => ⟨overlapInr W z, congrArg (fun f => f z)
        (pushout.condition (f := overlapInl W) (g := overlapInr W)).symm⟩
    | 1 => ⟨_, rfl⟩
  exact fun hd => (disjoint_iff.1 hd).le ⟨h i, h j⟩

instance isIntegral_scheme {K : Type u} [Field K] (W : Projective K) : IsIntegral (scheme W) := by
  have hdom (i : Fin 2) : IsDomain (ChartRing W i.succ) := match i with
    | 0 => isDomain_chartRing_one W
    | 1 => isDomain_chartRing_two W
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  constructor
  · have : PreirreducibleSpace (scheme W) :=
      .of_isOpenCover (fun i j _ => not_disjoint_opensRange_chart W i j)
        (chartCover W).isOpenCover_opensRange fun i => by
          have := (IrreducibleSpace.isIrreducible_univ
            (Spec (.of (ChartRing W (Fin.succ i))))).image (chart W i)
              (chart W i).continuous.continuousOn
          rw [Set.image_univ] at this
          exact Subtype.preirreducibleSpace this.isPreirreducible
    exact ⟨⟨chart W 0 (Classical.arbitrary _)⟩⟩
  · have (i : (chartCover W).I₀) : IsReduced ((chartCover W).X i) := by
      have := hdom i
      exact inferInstanceAs (IsReduced (Spec (.of (ChartRing W (Fin.succ i)))))
    exact IsReduced.of_openCover _ (chartCover W)

instance geometricallyIntegral_structureMap : GeometricallyIntegral (structureMap W) := by
  refine ⟨geometrically_iff_of_commRing.2 fun K _ _ Y fst snd h => ?_⟩
  let e : Y ≅ scheme (W⁄K) := h.isoIsPullback _ _ (isPullback_baseChangeMap W K)
  have : Nonempty Y := ⟨e.inv (Classical.arbitrary _)⟩
  exact isIntegral_of_isOpenImmersion e.hom

instance geometricallyConnected_structureMap : GeometricallyConnected (structureMap W) := by
  refine ⟨geometrically_iff_of_commRing.2 fun K _ _ Y fst snd h => ?_⟩
  have : IsIntegral Y := GeometricallyIntegral.geometrically_isIntegral _ _ _ h
  infer_instance

instance smoothOfRelativeDimension_structureMap [W.IsElliptic] :
    SmoothOfRelativeDimension 1 (structureMap W) := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine of_chart (P := @SmoothOfRelativeDimension 1) fun i => ?_
  rw [chart_structureMap]
  exact smoothOfRelativeDimension_chart W i.succ

instance smooth_structureMap [W.IsElliptic] : Smooth (structureMap W) :=
  SmoothOfRelativeDimension.smooth 1 _

end FurtherNotions.WeierstrassScheme
