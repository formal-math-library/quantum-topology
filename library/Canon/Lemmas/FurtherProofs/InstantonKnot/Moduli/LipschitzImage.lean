/-
The measure of sets with Lipschitz parametrisations.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-!
# The measure of Lipschitz images

Let small balls of a space with a measure be at most as large as in dimension `k`.  The bound has
one constant, but how small the balls have to be may depend on their centres.  Then a set is small,
too, if the distances of its points are at most a multiple of those of parameters in a bounded set
of the Euclidean space of dimension `k`.

## Main result

* `FurtherProofs.InstantonKnot.measure_image_le_of_edist_le`
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace FurtherProofs.InstantonKnot

variable {k : ℕ}

/-- Points in one cell of a grid are near each other. -/
private theorem dist_lt_of_floor_eq {m : ℕ} (hm : 0 < m) {s t : EuclideanSpace ℝ (Fin k)}
    (h : ∀ i, ⌊m * s i⌋ = ⌊m * t i⌋) : dist s t < (k + 1) / m := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1 (i : Fin k) : ‖(s - t) i‖ ≤ 1 / m := by
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor (h i)
    rw [← mul_sub, abs_mul, Nat.abs_cast] at h2
    rw [le_div_iff₀ hm', mul_comm]
    exact h2.le
  have h2 (x : EuclideanSpace ℝ (Fin k)) : ‖x‖ ≤ ∑ i, ‖x i‖ := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr x]
    exact norm_sum_le_of_le _ fun i _ => by simp [norm_smul]
  rw [dist_eq_norm]
  refine ((h2 _).trans (Finset.sum_le_sum fun i _ => h1 i)).trans_lt ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  exact div_lt_div_of_pos_right (lt_add_one _) hm'

/-- **The measure of a set with parameters** in a bounded set, if small balls are at most as large
as in dimension `k`. -/
theorem measure_image_le_of_edist_le {Q : Type*} [PseudoEMetricSpace Q] [MeasurableSpace Q]
    {μ : Measure Q} {C : ℝ≥0∞}
    (hμ : ∀ q : Q, ∃ δ : ℝ≥0, 0 < δ ∧ ∀ d ≤ δ, μ {p | edist p q < d} ≤ C * d ^ k)
    {Y : Type*} {S : Set Y} {ψ : Y → Q} {φ : Y → EuclideanSpace ℝ (Fin k)} {r : ℕ}
    (hφ : ∀ y ∈ S, ‖φ y‖ ≤ r) {c : ℝ≥0}
    (hψ : ∀ y ∈ S, ∀ y' ∈ S, edist (ψ y) (ψ y') ≤ c * edist (φ y) (φ y')) :
    μ (ψ '' S) ≤ C * ((2 * r + 1) * ((c + 1) * (k + 1))) ^ k := by
  classical
  -- the points at which balls up to a given radius are small
  let A (n : ℕ) : Set Q := {q | ∀ d : ℝ≥0, d ≤ (n + 1 : ℝ≥0)⁻¹ → μ {p | edist p q < d} ≤ C * d ^ k}
  have hA : Monotone A := fun n n' h q hq d hd => hq d (hd.trans (by gcongr))
  have hAu (q : Q) : ∃ n, q ∈ A n := by
    obtain ⟨δ, hδ, h⟩ := hμ q
    obtain ⟨n, hn⟩ := exists_nat_gt δ⁻¹
    refine ⟨n, fun d hd => h d (hd.trans ?_)⟩
    rw [inv_le_comm₀ (by positivity) hδ]
    exact hn.le.trans (le_add_of_nonneg_right zero_le_one)
  have h1 : ψ '' S = ⋃ n, ψ '' (S ∩ ψ ⁻¹' A n) := by
    rw [← image_iUnion, ← inter_iUnion, ← preimage_iUnion, eq_univ_of_forall fun q =>
      mem_iUnion.2 (hAu q), preimage_univ, inter_univ]
  rw [h1, Monotone.measure_iUnion fun n n' h => image_mono (inter_subset_inter_right _
    (preimage_mono (hA h)))]
  refine iSup_le fun n => ?_
  -- a fine grid
  obtain ⟨m, hm⟩ := exists_nat_gt ((c + 1) * (k + 1) * (n + 1))
  have hm0 : 0 < m := by
    have h : (0 : ℝ≥0) < m := zero_le.trans_lt hm
    exact_mod_cast h
  have hm' : (0 : ℝ≥0) < m := by exact_mod_cast hm0
  set d : ℝ≥0 := (c + 1) * (k + 1) / m
  have hd : d ≤ (n + 1 : ℝ≥0)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity), div_mul_eq_mul_div, div_le_one hm']
    exact hm.le
  let Z : Finset (Fin k → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(m * r : ℤ)) (m * r)
  have hcov : ψ '' (S ∩ ψ ⁻¹' A n) ⊆
      ⋃ a ∈ Z, ψ '' {y ∈ S ∩ ψ ⁻¹' A n | ∀ i, ⌊m * φ y i⌋ = a i} := by
    rintro _ ⟨y, hy, rfl⟩
    refine mem_iUnion₂.2 ⟨fun i => ⌊m * φ y i⌋, Fintype.mem_piFinset.2 fun i => ?_,
      y, ⟨hy, fun i => rfl⟩, rfl⟩
    have h2 : |φ y i| ≤ r := (PiLp.norm_apply_le (φ y) i).trans (hφ y hy.1)
    have h3 := abs_le.1 h2
    refine Finset.mem_Icc.2 ⟨Int.le_floor.2 ?_, Int.floor_le_iff.2 ?_⟩
    · push_cast
      nlinarith [h3.1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    · push_cast
      nlinarith [h3.2, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hcell (a : Fin k → ℤ) :
      μ (ψ '' {y ∈ S ∩ ψ ⁻¹' A n | ∀ i, ⌊m * φ y i⌋ = a i}) ≤ C * d ^ k := by
    obtain h | ⟨y, hy⟩ := {y ∈ S ∩ ψ ⁻¹' A n | ∀ i, ⌊m * φ y i⌋ = a i}.eq_empty_or_nonempty
    · rw [h, image_empty, measure_empty]
      exact zero_le
    · refine (measure_mono ?_).trans (hy.1.2 d hd)
      rintro _ ⟨t, ht, rfl⟩
      have h2 := dist_lt_of_floor_eq hm0 fun i => (ht.2 i).trans (hy.2 i).symm
      refine (hψ t ht.1.1 y hy.1.1).trans_lt ?_
      rw [edist_nndist, ← ENNReal.coe_mul, ENNReal.coe_lt_coe]
      have h3 : nndist (φ t) (φ y) < (k + 1) / m := by exact_mod_cast h2
      refine (mul_le_mul_of_nonneg_left h3.le zero_le).trans_lt ?_
      rw [← mul_div_assoc]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (lt_add_one c) (by positivity)) hm'
  refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun a _ => hcell a).trans ?_))
  have hcard : (Finset.Icc (-(m * r : ℤ)) (m * r)).card = 2 * (m * r) + 1 := by
    rw [Int.card_Icc]
    omega
  have hle : (2 * (m * r) + 1) * d ≤ (2 * r + 1) * ((c + 1) * (k + 1)) := by
    rw [← mul_div_assoc, div_le_iff₀ hm', mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    rw [add_mul, one_mul, mul_assoc, mul_comm (m : ℝ≥0)]
    gcongr
    exact_mod_cast hm0
  rw [Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, hcard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_left_comm]
  refine mul_le_mul_right ?_ C
  rw [Nat.cast_pow, ← mul_pow]
  refine pow_le_pow_left' ?_ k
  exact_mod_cast hle

end FurtherProofs.InstantonKnot
