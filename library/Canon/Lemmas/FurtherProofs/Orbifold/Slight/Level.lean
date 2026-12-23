/-
The dimension of the level sets of a differentiable map.
-/
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Level sets

Almost all level sets of a continuously differentiable map between vector spaces of finite dimension
have the dimension one expects.  If the dimension of the source is `n` and that of the target `m`,
then a cube falls into `2 ^ (k * n)` small ones, and the measure of the set of values that the map
takes on a small cube is at most a multiple of `2 ^ (-k * m)`.  So in the mean a value is taken on
at most a multiple of `2 ^ (k * (n - m))` small cubes.

## Main result

* `FurtherProofs.Orbifold.ae_dimH_inter_preimage_le`: the Hausdorff dimension of level sets.
-/

open Set Module MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology

namespace FurtherProofs.Orbifold

section Net

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Let a map be Lipschitz on a set that for each `k` is covered by `2 ^ (k * n)` balls of a radius
proportional to `2 ^ (-k)` with centres in the set.  Then for each positive `d` greater than the
difference of `n` and the dimension of the target, almost all level sets have the Hausdorff measure
zero in the dimension `d`. -/
private theorem ae_hausdorffMeasure_eq_zero (μ : Measure F) [μ.IsAddHaarMeasure] {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {K : Set X} {φ : X → F} {L : ℝ≥0}
    (hφ : LipschitzOnWith L φ K) {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {x : ∀ k : ℕ, (Fin n → Fin (2 ^ k)) → X} (hx : ∀ k f, x k f ∈ K)
    (hK : ∀ k, ∀ y ∈ K, ∃ f, dist y (x k f) ≤ s / 2 ^ k) {d : ℝ} (hd : 0 < d)
    (hn : n < d + finrank ℝ F) : ∀ᵐ v ∂μ, μH[d] (K ∩ φ ⁻¹' {v}) = 0 := by
  set r : ℕ → ℝ := fun k => s / 2 ^ k with hr
  have hr0 (k : ℕ) : 0 ≤ r k := by positivity
  let u (k : ℕ) (v : F) : ℝ≥0∞ :=
    ∑ f, (closedBall (φ (x k f)) (L * r k)).indicator (fun _ => ENNReal.ofReal (2 * r k) ^ d) v
  have hu' (k : ℕ) (f : Fin n → Fin (2 ^ k)) : Measurable
      ((closedBall (φ (x k f)) (L * r k)).indicator fun _ => ENNReal.ofReal (2 * r k) ^ d) :=
    measurable_const.indicator isClosed_closedBall.measurableSet
  have hu (k : ℕ) : Measurable (u k) := Finset.measurable_fun_sum _ fun f _ => hu' k f
  have hint (k : ℕ) : ∫⁻ v, u k v ∂μ =
      ENNReal.ofReal ((2 ^ k) ^ n * ((2 * r k) ^ d * (L * r k) ^ finrank ℝ F)) *
        μ (ball 0 1) := by
    rw [lintegral_finsetSum _ fun f _ => hu' k f]
    simp only [lintegral_indicator isClosed_closedBall.measurableSet, setLIntegral_const,
      Measure.addHaar_closedBall μ _ (mul_nonneg L.coe_nonneg (hr0 k)), Finset.sum_const,
      Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg zero_le_two (hr0 k)) hd.le,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity) n, ENNReal.ofReal_pow (by positivity) k,
      ENNReal.ofReal_ofNat, mul_assoc, mul_assoc]
  have hsum : ∑' k, ∫⁻ v, u k v ∂μ ≠ ⊤ := by
    simp only [hint, ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top (Summable.tsum_ofReal_ne_top ?_) measure_ball_lt_top.ne
    have e (k : ℕ) : ((2 : ℝ) ^ k) ^ n * ((2 * r k) ^ d * (L * r k) ^ finrank ℝ F) =
        ((2 * s) ^ d * (L * s) ^ finrank ℝ F) * ((2 : ℝ) ^ (n - d - finrank ℝ F)) ^ k := by
      have h2 : (0 : ℝ) < 2 ^ k := by positivity
      rw [hr, ← mul_div_assoc, ← mul_div_assoc, Real.div_rpow (by positivity) h2.le, div_pow,
        Real.rpow_pow_comm zero_le_two, Real.rpow_sub h2, Real.rpow_sub h2, Real.rpow_natCast,
        Real.rpow_natCast]
      ring
    simp only [e]
    exact (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))).mul_left _
  rw [← lintegral_tsum fun k => (hu k).aemeasurable] at hsum
  have hlim : Tendsto (fun k => ENNReal.ofReal (2 * r k)) atTop (𝓝 0) := by
    have h : Tendsto (fun k => 2 * r k) atTop (𝓝 0) := by
      simpa [hr, div_eq_mul_inv] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ))
        (by norm_num) (by norm_num)).const_mul s).const_mul 2
    simpa using ENNReal.tendsto_ofReal h
  filter_upwards [ae_lt_top (Measurable.tsum hu) hsum] with v hv
  let t (k : ℕ) (f : Fin n → Fin (2 ^ k)) : Set X := {y ∈ K | dist y (x k f) ≤ r k ∧ φ y = v}
  have ht (k : ℕ) (f : Fin n → Fin (2 ^ k)) : ediam (t k f) ≤ ENNReal.ofReal (2 * r k) :=
    ediam_le fun y hy z hz => by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (((dist_triangle_right y z (x k f)).trans
        (add_le_add hy.2.1 hz.2.1)).trans_eq (two_mul _).symm)
  refine le_antisymm ((Measure.hausdorffMeasure_le_liminf_sum d _ _ hlim t
    (Eventually.of_forall ht) (Eventually.of_forall fun k y hy =>
      mem_iUnion.2 ((hK k y hy.1).imp fun f hf => ⟨hy.1, hf, hy.2⟩))).trans ?_) bot_le
  rw [← (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hv.ne).liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun k => Finset.sum_le_sum fun f _ => ?_)
  rcases eq_empty_or_nonempty (t k f) with h | ⟨y, hy⟩
  · rw [h, ediam_empty, ENNReal.zero_rpow_of_pos hd]
    exact bot_le
  · rw [indicator_of_mem]
    · exact ENNReal.rpow_le_rpow (ht k f) hd.le
    · rw [← hy.2.2]
      exact (hφ.dist_le_mul y hy.1 _ (hx k f)).trans
        (mul_le_mul_of_nonneg_left hy.2.1 L.coe_nonneg)

end Net

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F]

/-- Let a map be continuously differentiable at a point.  Near the point, for each positive `d`
greater than the difference of the dimensions, almost all level sets have the Hausdorff measure zero
in the dimension `d`. -/
private theorem exists_mem_nhds_ae_eq_zero (μ : Measure F) [μ.IsAddHaarMeasure] [MeasurableSpace E]
    [BorelSpace E] {φ : E → F} {x : E} (hφ : ContDiffAt ℝ 1 φ x) :
    ∃ K ∈ 𝓝 x, ∀ d : ℝ, 0 < d → finrank ℝ E < d + finrank ℝ F →
      ∀ᵐ v ∂μ, μH[d] (K ∩ φ ⁻¹' {v}) = 0 := by
  obtain ⟨L, t, ht, hL⟩ := hφ.exists_lipschitzOnWith
  let e := (finBasis ℝ E).equivFunL
  obtain ⟨ε, hε, hεt⟩ := nhds_basis_closedBall.mem_iff.1
    (e.symm.continuous.continuousAt.preimage_mem_nhds
      (by rwa [e.symm_apply_apply] : t ∈ 𝓝 (e.symm (e x))))
  let Q : Set (Fin (finrank ℝ E) → ℝ) := pi univ fun i => Ico (e x i - ε) (e x i + ε)
  have hQ : Q ⊆ e.symm ⁻¹' t := fun y hy => hεt (by
    rw [mem_closedBall, dist_pi_le_iff hε.le]
    intro i
    have := hy i (mem_univ i)
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [this.1], by linarith [this.2]⟩)
  obtain ⟨C, hC⟩ : ∃ C, LipschitzWith C e.symm := ⟨_, e.symm.lipschitz⟩
  refine ⟨e ⁻¹' Q, e.continuous.continuousAt.preimage_mem_nhds
    (set_pi_mem_nhds finite_univ fun i _ => Ico_mem_nhds (by linarith) (by linarith)),
    fun d hd hn => ae_hausdorffMeasure_eq_zero μ (hL.mono fun y hy => ?_) (s := C * (2 * ε))
      (by positivity) (x := fun k f => e.symm fun i => e x i - ε + 2 * ε * ((f i : ℕ) / 2 ^ k))
      (fun k f => ?_) (fun k y hy => ?_) hd hn⟩
  · simpa using hQ hy
  · intro i _
    have h₀ : (0 : ℝ) ≤ (f i : ℕ) / 2 ^ k := by positivity
    have h₁ : ((f i : ℕ) : ℝ) / 2 ^ k < 1 := by
      rw [div_lt_one (by positivity)]
      exact_mod_cast (f i).2
    rw [e.apply_symm_apply]
    constructor <;> nlinarith
  · have h (i : Fin (finrank ℝ E)) : ∃ j : Fin (2 ^ k),
        |e y i - (e x i - ε + 2 * ε * ((j : ℕ) / 2 ^ k))| ≤ 2 * ε / 2 ^ k := by
      have hi := hy i (mem_univ i)
      set z := (e y i - (e x i - ε)) / (2 * ε) * 2 ^ k with hz
      have h₀ : 0 ≤ z := by
        have := sub_nonneg.2 hi.1
        positivity
      have h₁ : z < 2 ^ k := mul_lt_of_lt_one_left (by positivity)
        ((div_lt_one (by positivity)).2 (by linarith [hi.2]))
      refine ⟨⟨⌊z⌋₊, (Nat.floor_lt h₀).2 (by exact_mod_cast h₁)⟩, ?_⟩
      have e₁ (m : ℝ) : e y i - (e x i - ε + 2 * ε * (m / 2 ^ k)) = (z - m) * (2 * ε / 2 ^ k) := by
        rw [hz]
        field_simp
        ring
      rw [e₁, abs_of_nonneg (mul_nonneg (sub_nonneg.2 (Nat.floor_le h₀)) (by positivity))]
      exact mul_le_of_le_one_left (by positivity) (by linarith [Nat.lt_floor_add_one z])
    choose f hf using h
    refine ⟨f, ?_⟩
    rw [← e.symm_apply_apply y]
    refine (hC.dist_le_mul _ _).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((dist_pi_le_iff (by positivity)).2 fun i => hf i)
      C.coe_nonneg

/-- **The dimension of almost all level sets** is at most the difference of the dimensions. -/
theorem ae_dimH_inter_preimage_le (μ : Measure F) [μ.IsAddHaarMeasure] {O : Set E} (hO : IsOpen O)
    {φ : E → F} (hφ : ContDiffOn ℝ 1 φ O) :
    ∀ᵐ v ∂μ, dimH (O ∩ φ ⁻¹' {v}) ≤ ((finrank ℝ E - finrank ℝ F : ℕ) : ENNReal) := by
  borelize E
  choose! K hK hd using fun x (hx : x ∈ O) =>
    exists_mem_nhds_ae_eq_zero μ (hφ.contDiffAt (hO.mem_nhds hx))
  obtain ⟨t, htO, ht, hOt⟩ := TopologicalSpace.countable_cover_nhdsWithin fun x hx =>
    mem_nhdsWithin_of_mem_nhds (hK x hx)
  have h : ∀ᵐ v ∂μ, ∀ x ∈ t, ∀ j : ℕ,
      μH[(finrank ℝ E - finrank ℝ F : ℕ) + (j + 1 : ℝ)⁻¹] (K x ∩ φ ⁻¹' {v}) = 0 := by
    rw [ae_ball_iff ht]
    intro x hx
    rw [ae_all_iff]
    intro j
    refine hd x (htO hx) _ (by positivity) ?_
    have h₁ : (finrank ℝ E : ℝ) ≤ (finrank ℝ E - finrank ℝ F : ℕ) + finrank ℝ F := by
      exact_mod_cast le_tsub_add
    have h₂ : (0 : ℝ) < (j + 1 : ℝ)⁻¹ := by positivity
    linarith
  filter_upwards [h] with v hv
  have hO' : O ∩ φ ⁻¹' {v} ⊆ ⋃ x ∈ t, K x ∩ φ ⁻¹' {v} := fun y hy => by
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hOt hy.1)
    exact mem_iUnion₂.2 ⟨x, hx, hyx, hy.2⟩
  refine (dimH_mono hO').trans ?_
  rw [dimH_bUnion ht]
  refine iSup₂_le fun x hx => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (NNReal.coe_pos.2 hδ)
  generalize finrank ℝ E - finrank ℝ F = m at hv ⊢
  have hle := dimH_le_of_hausdorffMeasure_ne_top (s := K x ∩ φ ⁻¹' {v})
    (d := m + (j + 1 : ℝ≥0)⁻¹) (by
      push_cast
      rw [hv x hx j]
      exact ENNReal.zero_ne_top)
  refine hle.trans ?_
  rw [ENNReal.coe_add, ENNReal.coe_natCast]
  refine add_le_add le_rfl (ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 ?_))
  rw [← one_div]
  push_cast
  exact hj.le

end FurtherProofs.Orbifold
