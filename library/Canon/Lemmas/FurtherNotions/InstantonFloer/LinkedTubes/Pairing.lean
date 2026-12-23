/-
The inner product of one-forms on the flat three-torus.
-/
import Canon.Lemmas.InstantonFloer.Admissible.TorusModel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.InnerProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TorusFrame

/-!
# The inner product of one-forms on the flat three-torus

The orthonormal frame of the flat three-torus consists of the coordinate fields.  So the inner
product of one-forms is a quarter of the integral over the unit box of the products of their
coordinates.

## Main results

* `FurtherNotions.InstantonFloer.LinkedTubes.integral_inner_toForm_torus`: the inner product.
-/

open scoped Manifold RealInnerProductSpace
open Set InstantonWeb InstantonWeb.FlatModel GaugeAnalysis
open FurtherProofs.InstantonKnot Manifold.FlatTorus
open InstantonFloer.Admissible.TorusModel hiding bundle
open GaugeAnalysis.TwistedTorus

noncomputable section

namespace FurtherNotions.InstantonFloer.LinkedTubes

/-- The inner product of skew maps in coordinates. -/
theorem innerEnd_eq_sum {a b : End3} (ha : star a = -a) (hb : star b = -b) :
    innerEnd a b = ∑ c, coordinate c a * coordinate c b := by
  rw [Fin.sum_univ_three]
  conv_lhs => rw [eq_so3_of_star ha, eq_so3_of_star hb, innerEnd_so3]
  rfl

/-- **The inner product of one-forms** on the flat three-torus. -/
theorem integral_inner_toForm_torus (hA : ∀ i, Convex ℝ (atlas.domain i)) {a b : FrameOneForm atlas}
    (ha : bundle.IsOneForm a) (hb : bundle.IsOneForm b) :
    ∫ p, ⟪Official.toForm (I := 𝓡 3) metric isOriented_atlas hA a p,
        Official.toForm (I := 𝓡 3) metric isOriented_atlas hA b p⟫
      ∂(Official.frameCover (I := 𝓡 3) metric isOriented_atlas hA).toMetricFrame.volume =
    (∫ x in {z : Coord 3 | ∀ i, z i ∈ Ico (0 : ℝ) 1},
      ∑ μ, ∑ c, coordinate c (a x x μ) * coordinate c (b x x μ)) / 4 := by
  have hv : (Official.frameCover (I := 𝓡 3) metric isOriented_atlas hA).toMetricFrame.volume =
      haar 3 := by
    rw [← frameVolume_torusFrame_eq_haar]
    exact congrArg Manifold.frameVolume
      (funext fun j => funext fun p => TorusClasses.frame_frameCover hA j p)
  have h (x : Coord 3) : ⟪Official.toForm (I := 𝓡 3) metric isOriented_atlas hA a (proj x),
      Official.toForm (I := 𝓡 3) metric isOriented_atlas hA b (proj x)⟫ =
        (∑ μ, ∑ c, coordinate c (a x x μ) * coordinate c (b x x μ)) / 4 := by
    refine (Official.inner_toForm (I := 𝓡 3) (i := x) metric isOriented_atlas hA isConnection_zero
      ha hb (self_mem_domain x)).trans ?_
    congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← innerEnd_eq_sum (ha.2.2.1 x x μ) (hb.2.2.1 x x μ), show metric.gram x x = 1 from rfl,
      inv_one]
    simp [Matrix.one_apply]
  have hc : Continuous fun p => ⟪Official.toForm (I := 𝓡 3) metric isOriented_atlas hA a p,
      Official.toForm (I := 𝓡 3) metric isOriented_atlas hA b p⟫ := by
    refine isOpenQuotientMap_proj.isQuotientMap.continuous_iff.2 ?_
    refine (continuous_congr h).2 ((continuous_finsetSum _ fun μ _ => continuous_finsetSum _
      fun c _ => ?_).div_const 4)
    exact ((coordinate c).continuous.comp (isUnfolded_oneForm ha μ).contDiff.continuous).mul
      ((coordinate c).continuous.comp (isUnfolded_oneForm hb μ).contDiff.continuous)
  rw [hv, integral_haar_eq_integral_unitBox hc.aestronglyMeasurable]
  simp only [h, MeasureTheory.integral_div]
  rfl

end FurtherNotions.InstantonFloer.LinkedTubes
