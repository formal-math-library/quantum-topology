/-
A region of infinite volume along a geodesic, in every dimension.
-/
import Canon.Lemmas.Agreement.Mostow.CuspVolume

/-!
# The volume near the lower end of a vertical geodesic

The points of the upper half-space of dimension `n + 1` with height `xₙ < 1` and `1 < xᵢ < 1 + xₙ`
for the other coordinates form an open set, which lies along a vertical geodesic. The homotheties
with centre at the lower end of the geodesic are isometries, so the set has infinite volume, while
it is bounded in `ℝⁿ⁺¹` and its other coordinates are at least `1`.

## Main results

* `Hyperbolic.Space.exists_isOpen_rayRegion_not_hasFiniteVolume`: the set is open, and as a
  manifold it is not of finite volume.
-/

open Set Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Hyperbolic.Space

variable (n : ℕ)

/-- The region is open, and as a manifold it is not of finite volume: each of the boxes with sides
`2⁻ᵏ⁻¹` that lie in it has at least the volume `2⁻ⁿ⁻¹`. -/
theorem exists_isOpen_rayRegion_not_hasFiniteVolume :
    ∃ hU : IsOpen {p : HalfSpaceModel n | p.height < 1 ∧
        ∀ i : Fin n, 1 < p.1 i.castSucc ∧ p.1 i.castSucc < 1 + p.height},
      ¬ (Space.openStructure (d := n + 1) hU).HasFiniteVolume := by
  have hc : ∀ j : Fin (n + 1), Continuous fun p : HalfSpaceModel n => p.1 j := fun j =>
    (EuclideanSpace.proj j).continuous.comp HalfSpaceModel.isOpenEmbedding_val.continuous
  have hU : IsOpen {p : HalfSpaceModel n | ∀ i : Fin n,
      1 < p.1 i.castSucc ∧ p.1 i.castSucc < 1 + p.height} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => (isOpen_lt continuous_const (hc _)).inter
      (isOpen_lt (hc _) (continuous_const.add (hc _)))
  refine ⟨(isOpen_lt (hc _) continuous_const).inter hU, fun h =>
    ((RefAgreement.Mostow.hasFiniteTotalVolume_openStructure_iff _).1 h).ne (top_le_iff.1 ?_)⟩
  set μ := volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
    ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹
  let a : ℕ → Fin (n + 1) → ℝ := fun k => Fin.snoc (fun _ => 1) ((1 / 2) ^ (k + 1))
  let B : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun k =>
    WithLp.ofLp ⁻¹' univ.pi fun i => Ioo (a k i) (a k i + (1 / 2) ^ (k + 1))
  have hpos : ∀ k : ℕ, (0 : ℝ) < (1 / 2) ^ (k + 1) := fun k => by positivity
  have hlast : ∀ k, ∀ z ∈ B k, (1 / 2 : ℝ) ^ (k + 1) < z (Fin.last n) ∧
      z (Fin.last n) < (1 / 2) ^ k := fun k z hz => by
    have h := hz (Fin.last n) (mem_univ _)
    simp only [a, Fin.snoc_last, mem_Ioo] at h
    refine ⟨h.1, h.2.trans_eq ?_⟩
    rw [pow_succ]
    ring
  have hsub : ∀ k, B k ⊆ coord '' {p : HalfSpaceModel n | p.height < 1 ∧
      ∀ i : Fin n, 1 < p.1 i.castSucc ∧ p.1 i.castSucc < 1 + p.height} := fun k z hz => by
    obtain ⟨h1, h2⟩ := hlast k z hz
    refine ⟨(⟨z, (hpos k).trans h1⟩ : HalfSpaceModel n), ⟨?_, fun i => ?_⟩, rfl⟩
    · exact h2.trans_le (pow_le_one₀ (by norm_num) (by norm_num))
    · have h := hz i.castSucc (mem_univ _)
      simp only [a, Fin.snoc_castSucc, mem_Ioo] at h
      exact ⟨h.1, h.2.trans (add_lt_add_right h1 1)⟩
  have hm : ∀ k, MeasurableSet (B k) := fun k =>
    (PiLp.volume_preserving_ofLp (Fin (n + 1))).measurable
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    refine (pairwise_disjoint_on B).2 fun i j hij => disjoint_left.2 fun z hi hj => ?_
    have h1 := (hlast i z hi).1
    have h2 := (hlast j z hj).2
    exact absurd (h1.trans h2) (not_lt.2 (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij))
  have hvol : ∀ k, ENNReal.ofReal ((1 / 2) ^ (n + 1)) ≤ μ (B k) := fun k => by
    rw [withDensity_apply _ (hm k)]
    calc ENNReal.ofReal ((1 / 2) ^ (n + 1))
        = ENNReal.ofReal (((1 / 2) ^ k) ^ (n + 1))⁻¹ * volume (B k) := by
          rw [(PiLp.volume_preserving_ofLp (Fin (n + 1))).measure_preimage
            (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet,
            Real.volume_pi_Ioo]
          simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [← ENNReal.ofReal_pow (hpos k).le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [pow_succ (1 / 2 : ℝ) k, mul_pow, inv_mul_cancel_left₀ (by positivity)]
      _ = ∫⁻ _ in B k, ENNReal.ofReal (((1 / 2) ^ k) ^ (n + 1))⁻¹ := (setLIntegral_const _ _).symm
      _ ≤ _ := by
          refine setLIntegral_mono (by fun_prop) fun z hz => ENNReal.ofReal_le_ofReal ?_
          obtain ⟨h1, h2⟩ := hlast k z hz
          exact inv_anti₀ (pow_pos ((hpos k).trans h1) _)
            (pow_le_pow_left₀ ((hpos k).trans h1).le h2.le _)
  refine le_trans ?_ (measure_mono (iUnion_subset hsub))
  rw [measure_iUnion hdisj hm]
  refine le_trans ?_ (ENNReal.tsum_le_tsum hvol)
  rw [ENNReal.tsum_const_eq_top_of_ne_zero (by simp)]

end Hyperbolic.Space

end
