/-
Counting orbits inside a set of finite area which meets all orbits.
-/
import Canon.Lemmas.Kleinian.Gluing.ThickPart

/-!
# Counting in a set that meets all orbits

Let `D` meet all orbits of a group acting by measure-preserving maps.  A set which meets each
orbit in at most `k` group elements has measure at most `k` times the part of `D` under its
translates, so sets with disjoint orbits have together at most `k` times the measure of `D`.  No
fundamental domain is needed and the action may have kernel and torsion.

## Main results

* `Kleinian.FiniteArea.measure_le_card_mul`: the bound for one set.
* `Kleinian.FiniteArea.sum_measure_le_mul`: the bound for sets with disjoint orbits.
-/

open MeasureTheory Set
open scoped Pointwise ENNReal

noncomputable section

namespace Kleinian.FiniteArea

variable {G α : Type*} [Group G] [Countable G] [MulAction G α] [MeasurableSpace α]
  {μ : Measure α} [MeasurableConstSMul G α] [SMulInvariantMeasure G α μ] {D : Set α}

/-- A set that returns to itself only by the elements of `M` has measure at most `M.card` times
that of the part of `D` that its translates cover. -/
theorem measure_le_card_mul (hD : MeasurableSet D) (hmeet : ∀ x, ∃ g : G, g • x ∈ D) {S : Set α}
    (hS : MeasurableSet S) {M : Finset G} (hM : ∀ g : G, ∀ x ∈ S, g • x ∈ S → g ∈ M) :
    μ S ≤ M.card * μ (D ∩ ⋃ g : G, g • S) := by
  classical
  set U := D ∩ ⋃ g : G, g • S with hU
  have hmeas : ∀ g : G, MeasurableSet ((g • ·) ⁻¹' S ∩ D) := fun g =>
    ((measurable_const_smul g) hS).inter hD
  have hcov : S ⊆ ⋃ g : G, g • ((g • ·) ⁻¹' S ∩ D) := fun x hx => by
    obtain ⟨g, hg⟩ := hmeet x
    exact mem_iUnion.2 ⟨g⁻¹, ⟨g • x, ⟨by simpa using hx, hg⟩, by simp⟩⟩
  calc μ S ≤ ∑' g : G, μ (g • ((g • ·) ⁻¹' S ∩ D)) := (measure_mono hcov).trans (measure_iUnion_le _)
    _ = ∑' g : G, ∫⁻ x, ((g • ·) ⁻¹' S ∩ D).indicator 1 x ∂μ := by
      congr 1; funext g; rw [measure_smul, lintegral_indicator_one (hmeas g)]
    _ = ∫⁻ x, ∑' g : G, ((g • ·) ⁻¹' S ∩ D).indicator 1 x ∂μ :=
      (lintegral_tsum fun g => (measurable_one.indicator (hmeas g)).aemeasurable).symm
    _ ≤ ∫⁻ x, U.indicator (fun _ => (M.card : ℝ≥0∞)) x ∂μ := by
      refine lintegral_mono fun x => ?_
      by_cases hx : ∃ g₀ : G, g₀ • x ∈ S ∧ x ∈ D
      · obtain ⟨g₀, hg₀, hxD⟩ := hx
        have hxU : x ∈ U := ⟨hxD, mem_iUnion.2 ⟨g₀⁻¹, ⟨g₀ • x, hg₀, by simp⟩⟩⟩
        rw [indicator_of_mem hxU]
        rw [tsum_eq_sum (s := M.image (· * g₀))]
        · refine (Finset.sum_le_card_nsmul _ _ 1 fun g _ => indicator_le_self' (fun _ _ => ?_) x).trans ?_
          · exact zero_le
          rw [nsmul_one]
          exact_mod_cast Finset.card_image_le
        · intro g hg
          refine indicator_of_notMem (fun h => hg (Finset.mem_image.2
            ⟨g * g₀⁻¹, hM _ _ hg₀ ?_, inv_mul_cancel_right g g₀⟩)) _
          rw [mul_smul, inv_smul_smul]
          exact h.1
      · refine le_trans (le_of_eq ?_) (zero_le)
        refine ENNReal.tsum_eq_zero.2 fun g => indicator_of_notMem (fun h => hx ⟨g, h.1, h.2⟩) _
    _ = M.card * μ U := lintegral_indicator_const (hD.inter (MeasurableSet.iUnion fun g =>
      hS.const_smul g)) _

/-- Sets with disjoint orbits, each returning to itself by at most `k` elements, have together at
most `k` times the measure of `D`. -/
theorem sum_measure_le_mul (hD : MeasurableSet D) (hmeet : ∀ x, ∃ g : G, g • x ∈ D) {ι : Type*}
    {T : Finset ι} {S : ι → Set α} (hS : ∀ i ∈ T, MeasurableSet (S i)) {k : ℕ}
    (hk : ∀ i ∈ T, ∃ M : Finset G, M.card ≤ k ∧ ∀ g : G, ∀ x ∈ S i, g • x ∈ S i → g ∈ M)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, ∀ g : G, ∀ x ∈ S i, g • x ∈ S j → i = j) :
    ∑ i ∈ T, μ (S i) ≤ k * μ D := by
  have hdisj : (T : Set ι).PairwiseDisjoint fun i => D ∩ ⋃ g : G, g • S i := by
    intro i hi j hj hij
    refine Set.disjoint_left.2 fun x ⟨_, hxi⟩ ⟨_, hxj⟩ => hij ?_
    obtain ⟨a, u, hu, rfl⟩ := mem_iUnion.1 hxi
    obtain ⟨b, v, hv, he⟩ := mem_iUnion.1 hxj
    simp only at he
    refine hsep i hi j hj (b⁻¹ * a) u hu ?_
    rw [mul_smul, ← he, inv_smul_smul]
    exact hv
  calc ∑ i ∈ T, μ (S i) ≤ ∑ i ∈ T, k * μ (D ∩ ⋃ g : G, g • S i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨M, hMk, hM⟩ := hk i hi
        exact (measure_le_card_mul hD hmeet (hS i hi) hM).trans
          (mul_le_mul_left (by exact_mod_cast hMk) _)
    _ = k * μ (⋃ i ∈ T, D ∩ ⋃ g : G, g • S i) := by
      rw [← Finset.mul_sum, measure_biUnion_finset hdisj fun i hi =>
        hD.inter (MeasurableSet.iUnion fun g => (hS i hi).const_smul g)]
    _ ≤ k * μ D := mul_le_mul_right (measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)) _

end Kleinian.FiniteArea
