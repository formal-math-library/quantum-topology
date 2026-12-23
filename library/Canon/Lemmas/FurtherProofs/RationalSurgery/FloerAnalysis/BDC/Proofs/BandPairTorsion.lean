/-
One grading carries the hat homology of a manifold with a band pair as diagram.
-/
import Canon.Lemmas.FloerAnalysis.Grid.MinusEntries
import Canon.Lemmas.FloerAnalysis.ISO.BandPairDifferential
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.IndexShift

/-!
# The carrier of a manifold with a band pair

Between any two generators of a band pair with one basepoint there is exactly one degree, the
difference of the numbers of bands with the first crossing, so the generators of one degree are
counted by a binomial coefficient.  At generic paths its differential vanishes, and the invariance
under moves keeps relative degrees.  Hence in every admissible diagram of the manifold the hat
complex is equivalent to a carrier without differential with binomial numbers of generators by
degree, the homology of a connected sum of copies of `S² × S¹`.
-/

open Set Function HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

namespace BDC

open Isotopy

variable {D : PointedDiagram} (R : PairRealisation D)

/-- The degree between two generators of a band pair. -/
theorem eq_sum_choiceDiff_of_hasDegreeDifference (hk : D.k = 1) {x y : Fin D.d → Bool} {m : ℤ}
    (h : D.HasDegreeDifference (R.generator x) (R.generator y) m) :
    m = ∑ i, choiceDiff x y i := by
  obtain ⟨φ, μ, nw, hμ, hn, rfl⟩ := h
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  let i₀ : Fin D.k := ⟨0, by omega⟩
  set n := nw i₀
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hfw : ∀ i, f (D.w i) = n := fun i => by
    rw [Subsingleton.elim i i₀]
    exact ((hf _ (D.w_notMem i₀) _).1 (hn i₀)).symm
  have hconst : ∀ z ∉ curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper),
      ∀ q ∈ connectedComponentIn
        (curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper))ᶜ z,
      f q - n = f z - n := fun z hz q hq => by
    rw [hf.eq_of_mem_connectedComponentIn (fun k => (D.isClosed_circles k).1)
      (fun k => (D.isClosed_circles k).2) hz hq]
  have heq := R.table.eqOn_spread (f := fun q => f q - n) hconst
    (forall_mem_range.2 fun i => by rw [hfw, sub_self])
  set v := fun j => regionValue (fun q => f q - n) (R.table.region j)
  have hoff : EqOn f (fun q => R.table.spread v q + n)
      (offCurves (range ∘ D.lower) (range ∘ D.upper)) := fun q hq => by
    show f q = R.table.spread v q + n
    rw [← heq hq]
    ring
  -- the corners of the values on the lenses
  have hcor : DomainBoundary.HasCorners (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k))
      (R.table.spread v) (R.generator x).1 (R.generator y).1 := fun p hp => by
    obtain ⟨Ψ, hΨ, hax, hsum⟩ :=
      hf.hasCorners D.isCurveFamily_lower D.isCurveFamily_upper D.crosses p hp
    refine ⟨Ψ, hΨ, hax, ?_⟩
    have hc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
    rw [← hsum, CornerChart.alternatingSum, CornerChart.alternatingSum]
    simp only [hoff (quadrantPoint_mem_offCurves hc _)]
    ring
  have hpair := (R.hasCorners_spread_iff v x y).1 hcor
  -- its measures
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have hreg : ∀ S ∈ regions (range ∘ D.lower) (range ∘ D.upper), ∀ s ∈ S,
      R.table.spread v s = regionValue (R.table.spread v) S := fun S hS s hs =>
    RegionTable.apply_eq_regionValue (R.table.spread_constant v) hS hs
  have hμ' := D.maslovIndex_eq_measures _ _ hμ hf
  rw [eulerMeasure_congr hoff, pointMeasure_congr hoff, pointMeasure_congr hoff,
    FloerAnalysis.eulerMeasure_add_const D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      D.contMDiff_lower D.contMDiff_upper hreg,
    pointMeasure_add_const _ n fun p => D.isCrossing_of_mem_points (R.generator x),
    pointMeasure_add_const _ n fun p => D.isCrossing_of_mem_points (R.generator y),
    D.isOfType.eulerCharacteristic_eq_of_punctured, R.table.eulerMeasure_eq,
    R.pointMeasure_generator, R.pointMeasure_generator] at hμ'
  have hd : (D.d : ℚ) + 1 = D.genus + D.k := by exact_mod_cast D.d_add_one
  rw [hk, Nat.cast_one] at hd
  have key : (μ : ℚ) = ((∑ i, choiceDiff x y i + 2 * n : ℤ) : ℚ) := by
    have hsum : ∑ j : Fin D.d × Bool, (v j : ℚ) * (1 - (R.table.corners j : ℚ) / 4) +
        ∑ i, (pairValue v i : ℚ) / 4 + ∑ i, (pairValue v i : ℚ) / 4 =
          ((∑ i, choiceDiff x y i : ℤ) : ℚ) := by
      rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hpair i, Fintype.sum_bool, R.corners_eq, R.corners_eq, pairValue]
      push_cast
      ring
    push_cast at hμ' hsum ⊢
    linear_combination hμ' + hsum + 2 * (n : ℚ) * hd
  have hμn : μ = ∑ i, choiceDiff x y i + 2 * n := by exact_mod_cast key
  rw [maslovDifference, hμn, Fintype.sum_subsingleton _ i₀]
  ring

end BDC

end FurtherProofs.RationalSurgery.FloerAnalysis

end
