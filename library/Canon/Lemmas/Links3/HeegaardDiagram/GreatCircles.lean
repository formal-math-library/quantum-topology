/-
The regions and the positive crossing charts of two great circles on the Riemann sphere.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.GreatCircleCrossings
import Canon.Lemmas.Links3.HeegaardDiagram.PositiveChart

/-!
# Two great circles on the Riemann sphere

The real circle and the unit circle cross at `1` and at `-1` and cut the sphere into four regions:
the upper and the lower half of the unit disc, and the upper and the lower half of its complement.
The Möbius charts at the two crossings are holomorphic, so they are positive for the complex
orientation of the sphere.  This is the standard example for the notions about the regions of a
Heegaard diagram.

## Main definitions and results

* `Published3.HeegaardDiagram.greatCircleRegion`, `Published3.HeegaardDiagram.greatCircleChain`: the
  four regions, and the combination of regions with given coefficients.
* `Published3.HeegaardDiagram.isPositiveChart_crossingChartAt`: the charts are positive.
* `Published3.HeegaardDiagram.alternatingSum_greatCircles`: the alternating sum of a function at the
  two crossings.
-/

open Set FloerAnalysis FloerAnalysis.GreatCircles HeegaardFloer HeegaardFloer.SphereMaslov OnePoint
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

noncomputable section

namespace Published3.HeegaardDiagram

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The union of a family of one curve. -/
theorem curveUnion_fin_one {T : Type*} (γ : Fin 1 → Set T) : curveUnion γ = γ 0 := by
  ext x
  simp [curveUnion, Fin.exists_fin_one]

/-- The points off the two circles. -/
theorem offCurves_greatCircles : offCurves realCircle unitCircle = offCircles := by
  rw [offCurves, curveUnion_fin_one, curveUnion_fin_one, offCircles, compl_eq_univ_sdiff]

/-- The reference point of every region lies in it. -/
theorem regionPoint_mem (i : Fin 4) : ((regionPoint i : ℂ) : OnePoint ℂ) ∈ sphereRegion i :=
  ⟨_, ⟨im_regionPoint_ne_zero i, norm_regionPoint_ne_one i, Iff.rfl, Iff.rfl⟩, rfl⟩

/-- The component of a point of a region off the curves. -/
theorem connectedComponentIn_greatCircles {i : Fin 4} {x : OnePoint ℂ} (hx : x ∈ sphereRegion i) :
    connectedComponentIn (offCurves realCircle unitCircle) x = sphereRegion i := by
  rw [offCurves_greatCircles, connectedComponentIn_offCircles hx]

/-- The points of a region lie off the curves. -/
theorem mem_offCurves_of_mem_sphereRegion {i : Fin 4} {x : OnePoint ℂ} (hx : x ∈ sphereRegion i) :
    x ∈ offCurves realCircle unitCircle :=
  offCurves_greatCircles ▸ iUnion_sphereRegion ▸ mem_iUnion.2 ⟨i, hx⟩

/-- The four regions of the two circles: the upper and the lower half of the unit disc, and the
upper and the lower half of its complement. -/
def greatCircleRegion (i : Fin 4) : ↥(regions realCircle unitCircle) :=
  ⟨sphereRegion i, _, mem_offCurves_of_mem_sphereRegion (regionPoint_mem i),
    connectedComponentIn_greatCircles (regionPoint_mem i)⟩

/-- They are all regions. -/
theorem bijective_greatCircleRegion : Function.Bijective greatCircleRegion := by
  refine ⟨fun i j h => ?_, fun R => ?_⟩
  · by_contra hne
    have h' : sphereRegion i = sphereRegion j := Subtype.ext_iff.1 h
    exact disjoint_left.1 (disjoint_sphereRegion hne) (regionPoint_mem i) (h' ▸ regionPoint_mem i)
  · obtain ⟨_, x, hx, rfl⟩ := R
    rw [offCurves_greatCircles] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (iUnion_sphereRegion ▸ hx)
    exact ⟨i, Subtype.ext (connectedComponentIn_greatCircles hi).symm⟩

/-- The formal combination of the four regions with the given coefficients. -/
def greatCircleChain (n : Fin 4 → ℤ) : ↥(regions realCircle unitCircle) →₀ ℤ :=
  ∑ i, Finsupp.single (greatCircleRegion i) (n i)

/-- Its coefficients. -/
theorem greatCircleChain_apply (n : Fin 4 → ℤ) (i : Fin 4) :
    greatCircleChain n (greatCircleRegion i) = n i := by
  rw [greatCircleChain, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp
  · exact fun j _ hj => Finsupp.single_eq_of_ne fun h => hj (bijective_greatCircleRegion.1 h).symm
  · simp

/-- Its coefficient at the region of a point. -/
theorem greatCircleChain_component (n : Fin 4 → ℤ) {i : Fin 4} {x : OnePoint ℂ}
    (hx : x ∈ sphereRegion i) :
    greatCircleChain n ⟨connectedComponentIn (offCurves realCircle unitCircle) x,
      mem_image_of_mem _ (mem_offCurves_of_mem_sphereRegion hx)⟩ = n i := by
  rw [← greatCircleChain_apply n i]
  exact congrArg _ (Subtype.ext (connectedComponentIn_greatCircles hx))

/-- The Möbius charts at `1` and at `-1` are crossing charts. -/
theorem isCrossingChart_greatCircles {s : ℂ} (hs : s = 1 ∨ s = -1) :
    Manifold3.IsCrossingChart univ (curveUnion realCircle) (curveUnion unitCircle)
      (s : OnePoint ℂ) (crossingChartAt s (by rcases hs with rfl | rfl <;> simp)) := by
  rw [curveUnion_fin_one, curveUnion_fin_one]
  exact isCrossingChart_crossingMap hs

/-- The crossings of the two circles are `1` and `-1`. -/
theorem eq_one_or_neg_one_of_isCrossing {x : OnePoint ℂ} (h : IsCrossing realCircle unitCircle x) :
    x = ((1 : ℂ) : OnePoint ℂ) ∨ x = ((-1 : ℂ) : OnePoint ℂ) := by
  obtain ⟨c, hc⟩ := h
  have h0 := hc.2.2 0 (by simp)
  rw [hc.2.1, curveUnion_fin_one, curveUnion_fin_one] at h0
  exact mem_both_iff.1 ⟨h0.1.2 rfl, h0.2.2 rfl⟩

open Classical in
/-- The difference of the generators `1` and `-1`, as sums of points. -/
theorem count_one_sub_count_neg_one (p : OnePoint ℂ) :
    ((SymmetricProductSpace.points (SymmetricProductSpace.mk (pt 1))).count p : ℤ) -
        (SymmetricProductSpace.points (SymmetricProductSpace.mk (pt (-1)))).count p =
      if p = ((1 : ℂ) : OnePoint ℂ) then 1 else if p = ((-1 : ℂ) : OnePoint ℂ) then -1 else 0 := by
  have h : ∀ v : ℂ, SymmetricProductSpace.points (SymmetricProductSpace.mk (pt v)) =
      {(v : OnePoint ℂ)} := fun v => by
    rw [SymmetricProductSpace.points_mk]
    rfl
  have hne : ((1 : ℂ) : OnePoint ℂ) ≠ ((-1 : ℂ) : OnePoint ℂ) := fun h => by
    have := OnePoint.coe_injective h
    norm_num at this
  rw [h, h, Multiset.count_singleton, Multiset.count_singleton]
  by_cases h1 : p = ((1 : ℂ) : OnePoint ℂ)
  · simp [h1, hne]
  · rw [if_neg h1, if_neg h1]
    split_ifs <;> rfl

/-- Multiplication by a non-zero complex number has positive determinant. -/
theorem det_smulRight_pos {m : ℂ} (hm : m ≠ 0) :
    0 < ((ContinuousLinearMap.toSpanSingleton ℂ m).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det := by
  have h : ((ContinuousLinearMap.toSpanSingleton ℂ m).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det =
      Complex.normSq m := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
      Complex.normSq_apply]
  rw [h]
  exact Complex.normSq_pos.2 hm

variable {o : Manifold.Orientation 𝓘(ℝ, ℂ) (OnePoint ℂ)}
  (ho : ∀ x, o.toFun x =
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)

include ho

/-- The Möbius charts of the sphere at non-zero points are positive for the complex orientation. -/
theorem isPositiveChart_crossingChartAt {s : ℂ} (hs : s ≠ 0) :
    IsPositiveChart o (crossingChartAt s hs) := by
  have h0 : ((crossingChartAt s hs).symm 0 : OnePoint ℂ) = (s : OnePoint ℂ) := by
    rw [crossingChartAt_symm]
    simp
  have h : HasDerivAt (fun z : ℂ => s * (1 + z) / (1 - z))
      ((s * 1 * (1 - 0) - s * (1 + 0) * (-1)) / (1 - 0) ^ 2) 0 :=
    (((hasDerivAt_id (0 : ℂ)).const_add 1).const_mul s).div ((hasDerivAt_id (0 : ℂ)).const_sub 1)
      (by simp)
  refine isPositiveChart_of_hasFDerivAt ho (by rw [crossingChartAt_target]; simp)
    (D := (ContinuousLinearMap.toSpanSingleton ℂ (2 * s)).restrictScalars ℝ) ?_
    (det_smulRight_pos (by simp [hs]))
  rw [h0]
  refine (h.congr_deriv (g' := 2 * s) (by ring)).hasFDerivAt.restrictScalars ℝ
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
  show chartZero _ = _
  rw [crossingChartAt_symm, chartZero_coe]

/-- The alternating sums at the two crossings of a function with the values `n` on the four regions,
in any positive crossing chart. -/
theorem alternatingSum_greatCircles {f : OnePoint ℂ → ℤ} {n : Fin 4 → ℤ}
    (hf : ∀ i, ∀ x ∈ sphereRegion i, f x = n i) {c : OpenPartialHomeomorph (univ : Set _) ℂ}
    (hc : IsPositiveChart o c) :
    (Manifold3.IsCrossingChart univ (curveUnion realCircle) (curveUnion unitCircle)
        ((1 : ℂ) : OnePoint ℂ) c →
      CornerChart.alternatingSum f c = -(n 0 - n 1 - n 2 + n 3)) ∧
    (Manifold3.IsCrossingChart univ (curveUnion realCircle) (curveUnion unitCircle)
        ((-1 : ℂ) : OnePoint ℂ) c →
      CornerChart.alternatingSum f c = n 0 - n 1 - n 2 + n 3) := by
  have hconst : ∀ x ∉ curveUnion realCircle ∪ curveUnion unitCircle,
      ∀ y ∈ connectedComponentIn (curveUnion realCircle ∪ curveUnion unitCircle)ᶜ x,
        f y = f x := fun x hx y hy => by
    obtain ⟨i, hi⟩ := mem_iUnion.1
      (iUnion_sphereRegion ▸ offCurves_greatCircles ▸ (show x ∈ offCurves _ _ from hx))
    have hy' : y ∈ sphereRegion i := connectedComponentIn_greatCircles hi ▸ hy
    rw [hf i x hi, hf i y hy']
  constructor <;> intro h
  · have hq : ∀ j, f (quadrantPoint (crossingChartAt 1 one_ne_zero) j) = n (quarterRegionOne j) :=
      fun j => hf _ _ (crossingMap_quarter_mem j).1
    rw [hc.alternatingSum_eq hconst h (isCrossingChart_greatCircles (Or.inl rfl))
      (isPositiveChart_crossingChartAt ho one_ne_zero), CornerChart.alternatingSum, hq, hq, hq, hq]
    show n 2 - n 0 + n 1 - n 3 = _
    ring
  · have hq : ∀ j, f (quadrantPoint (crossingChartAt (-1) (by simp)) j) =
        n (quarterRegionNegOne j) := fun j => hf _ _ (crossingMap_quarter_mem j).2
    rw [hc.alternatingSum_eq hconst h (isCrossingChart_greatCircles (Or.inr rfl))
      (isPositiveChart_crossingChartAt ho (by simp)), CornerChart.alternatingSum, hq, hq, hq, hq]
    show n 3 - n 1 + n 0 - n 2 = _
    ring

end Published3.HeegaardDiagram
