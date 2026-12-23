/-
Lemmas of `BandPairTorsion`, with lighter imports.
-/
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.HAT.RelativeGrading
import Canon.Lemmas.FloerAnalysis.ISO.BandPairDiscs

/-!
# The carrier of a manifold with a band pair

The lemmas of `FloerAnalysis.BDC.Proofs.BandPairTorsion` that the proofs of the Floer groups use.

## Main results

* `FloerAnalysis.card_filter_sum_ite_eq'`
* `FloerAnalysis.BDC.eq_sum_choiceDiff_of_hasDegreeDifference'`
* `FloerAnalysis.BDC.hasDegreeDifference_iff_of_isBandPair'`
-/

open Set Function HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

/-- Among the choices of one of two in each of `d` places those with `j` first choices are
counted by a binomial number. -/
theorem card_filter_sum_ite_eq' (d : ℕ) (j : ℤ) :
    (Finset.univ.filter fun f : Fin d → Bool => (∑ i, if f i then (1 : ℤ) else 0) = j).card =
      if 0 ≤ j then d.choose j.toNat else 0 := by
  have hsum : ∀ f : Fin d → Bool, (∑ i, if f i then (1 : ℤ) else 0) =
      ((Finset.univ.filter fun i => f i = true).card : ℤ) := fun f => by
    rw [Finset.sum_boole]
  simp only [hsum]
  split_ifs with hj
  · rw [show d.choose j.toNat = (Finset.powersetCard j.toNat (Finset.univ : Finset (Fin d))).card by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]]
    refine Finset.card_nbij' (fun f => Finset.univ.filter fun i => f i = true)
      (fun s i => decide (i ∈ s)) (fun f hf => ?_) (fun s hs => ?_) (fun f _ => ?_) fun s _ => ?_
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf
      simp [Finset.mem_powersetCard]
      omega
    · simp only [Finset.mem_coe, Finset.mem_powersetCard] at hs
      simp [hs.2]
      omega
    · funext i
      simp
    · ext i
      simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f _ h
    omega

namespace BDC

open Isotopy

variable {D : PointedDiagram} (R : PairRealisation D)

/-- The degree between two generators of a band pair. -/
theorem eq_sum_choiceDiff_of_hasDegreeDifference' (hk : D.k = 1) {x y : Fin D.d → Bool} {m : ℤ}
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

/-- **The grading of a band pair with one basepoint**: one integer function gives all relative
degrees, and it takes the value `j` as often as `j` of `d` bands can be chosen. -/
theorem hasDegreeDifference_iff_of_isBandPair' {G : Fin D.d → ℝ × ℝ → D.Surface}
    (hG : IsBandPair D G) (hk : D.k = 1) [Fintype D.Generator] :
    ∃ gr : D.Generator → ℤ, (∀ x y m, D.HasDegreeDifference x y m ↔ m = gr x - gr y) ∧
      ∀ j, (Finset.univ.filter fun x => gr x = j).card =
        if 0 ≤ j then D.d.choose j.toNat else 0 := by
  obtain ⟨R, hR⟩ := hG.exists_pairRealisation
  let σ := (Equiv.ofBijective _ R.bijective_generator).symm
  refine ⟨fun x => ∑ i, if σ x i then 1 else 0, fun x y m => ?_, fun j => ?_⟩
  swap
  · rw [← card_filter_sum_ite_eq']
    exact Finset.card_equiv σ fun x => by simp
  obtain ⟨x, rfl⟩ := R.bijective_generator.surjective x
  obtain ⟨y, rfl⟩ := R.bijective_generator.surjective y
  have hσ : ∀ z, σ (R.generator z) = z := fun z =>
    (Equiv.ofBijective _ R.bijective_generator).symm_apply_apply z
  have hdiff : ∑ i, choiceDiff x y i =
      (∑ i, if σ (R.generator x) i then (1 : ℤ) else 0) -
        ∑ i, if σ (R.generator y) i then (1 : ℤ) else 0 := by
    rw [hσ, hσ, ← Finset.sum_sub_distrib]
    rfl
  refine ⟨fun h => (eq_sum_choiceDiff_of_hasDegreeDifference' R hk h).trans hdiff, ?_⟩
  rintro rfl
  rw [← hdiff]
  let v : Fin D.d × Bool → ℤ := fun j => if j.2 then choiceDiff x y j.1 else 0
  have hv : ∀ i, pairValue v i = choiceDiff x y i := fun i => by simp [pairValue, v]
  obtain ⟨φ, hφ⟩ := hG.exists_isDomain_spread hR x y hv fun i => Or.inr (by simp [v])
  obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex φ
  have hw : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ :=
    (hφ.isWFree_iff D.w_notMem).2 fun i =>
      R.table.spread_eq_zero v (mem_range_self i) (mem_connectedComponentIn (D.w_notMem i))
  have := R.index_eq hφ hμ
  rw [Finset.sum_congr rfl fun i _ => hv i] at this
  exact this ▸ PointedDiagram.hasDegreeDifference_of_isWFree hμ hw

end BDC

end FloerAnalysis

end
