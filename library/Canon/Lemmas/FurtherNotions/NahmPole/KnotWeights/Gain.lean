/-
The gain of one power of the normal coordinate on the half space.
-/
import Canon.Lemmas.FurtherNotions.NahmPole.KnotWeights.LocalGain

/-!
# The gain on the half space

The local gain, moved by the dilations and the translations along the knot and added up, bounds a
field in `R ^ μ s ^ ν L²` by its image and by itself in `R ^ μ s ^ (ν - 1) L²`.  So the bound at
one weight in the normal coordinate gives the bounds at the higher ones.

## Main results

* `KapustinWitten.KnotEstimate.System.exists_gain`: the gain.
* `KapustinWitten.KnotEstimate.System.HasBound.mono`: the bounds at higher weights.
-/

open Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate

section Mass

variable {F : Type*} [NormedAddCommGroup F] {T O : Set Coord} {μ ν : ℝ} {u : Coord → F}

/-- The part of `weightMass` over a set. -/
def weightMassOn (T : Set Coord) (μ ν : ℝ) (u : Coord → F) : ℝ≥0∞ :=
  ∫⁻ z in T ∩ {z | 0 < z 3}, ENNReal.ofReal ((axisWeight (ν - μ) (-ν) z * ‖u z‖) ^ 2)

/-- The powers of a number between `1 / 4` and `4`. -/
theorem rpow_le_four_rpow {r : ℝ} (h : 1 / 4 ≤ r) (h' : r ≤ 4) (a : ℝ) : r ^ a ≤ 4 ^ |a| := by
  have hr : 0 < r := by linarith
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    exact Real.rpow_le_rpow hr.le h' ha
  · rw [abs_of_nonpos ha, ← inv_inv r, Real.inv_rpow (inv_nonneg.2 hr.le), ← Real.rpow_neg
      (inv_nonneg.2 hr.le)]
    refine Real.rpow_le_rpow (inv_nonneg.2 hr.le) ?_ (neg_nonneg.2 ha)
    rw [inv_le_comm₀ hr (by norm_num)]
    linarith

/-- At a bounded distance from the knot the two weights are comparable. -/
theorem weightMassOn_le (hT : MeasurableSet T) (h : ∀ z ∈ T, axisDist z ∈ Icc (1 / 4 : ℝ) 4) :
    weightMassOn T μ ν u ≤ ENNReal.ofReal ((4 ^ |ν - μ|) ^ 2) * heightMass T ν u := by
  rw [weightMassOn, heightMass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (hT.inter isOpen_upperFour.measurableSet) fun z hz => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, axisWeight, mul_assoc]
  have h3 : 0 ≤ z 3 ^ (-ν) * ‖u z‖ :=
    mul_nonneg (Real.rpow_nonneg (le_of_lt hz.2) _) (norm_nonneg _)
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg
    (Real.sqrt_nonneg _) _) h3) (mul_le_mul_of_nonneg_right ?_ h3) 2)
  exact rpow_le_four_rpow (h z hz.1).1 (h z hz.1).2 _

/-- At a bounded distance from the knot the two weights are comparable. -/
theorem heightMass_le (hT : MeasurableSet T) (h : ∀ z ∈ T, axisDist z ∈ Icc (1 / 4 : ℝ) 4) :
    heightMass T ν u ≤ ENNReal.ofReal ((4 ^ |ν - μ|) ^ 2) * weightMassOn T μ ν u := by
  rw [weightMassOn, heightMass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (hT.inter isOpen_upperFour.measurableSet) fun z hz => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, axisWeight, mul_assoc, ← mul_assoc]
  have h3 : 0 ≤ z 3 ^ (-ν) * ‖u z‖ :=
    mul_nonneg (Real.rpow_nonneg (le_of_lt hz.2) _) (norm_nonneg _)
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h3 (le_mul_of_one_le_left h3 ?_) 2)
  have hR : 0 < axisDist z := (axisDist_pos hz.2).1
  have h4 := rpow_le_four_rpow (h z hz.1).1 (h z hz.1).2 (-(ν - μ))
  rw [abs_neg, Real.rpow_neg hR.le] at h4
  rwa [← div_le_iff₀ (Real.rpow_pos_of_pos hR _), one_div]

/-- A lower weight in the normal coordinate gives a smaller mass. -/
theorem weightMass_mono (μ : ℝ) {ν' : ℝ} (h : ν' ≤ ν) (u : Coord → F) :
    weightMass μ ν' u ≤ weightMass μ ν u := by
  refine setLIntegral_mono' isOpen_upperFour.measurableSet fun z (hz : 0 < z 3) => ?_
  obtain ⟨hR, hy⟩ := axisDist_pos hz
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg (axisWeight_pos _ _ hz).le
    (norm_nonneg _)) (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) 2)
  have h1 : 1 ≤ (axisDist z / z 3) ^ (ν - ν') :=
    Real.one_le_rpow ((one_le_div hz).2 hy) (sub_nonneg.2 h)
  refine (le_mul_of_one_le_right (axisWeight_pos _ _ hz).le h1).trans_eq ?_
  rw [axisWeight, axisWeight, Real.div_rpow hR.le hz.le, div_eq_mul_inv, ← Real.rpow_neg hz.le,
    mul_mul_mul_comm, ← Real.rpow_add hR, ← Real.rpow_add hz]
  ring_nf

/-- The mass of a test field is finite. -/
theorem IsTestFour.weightMass_ne_top {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u : Coord → F} (hu : IsTestFour u) (μ ν : ℝ) : weightMass μ ν u ≠ ⊤ := by
  obtain ⟨h1, h2⟩ := continuous_of_zero_off hu.2.1 hu.2.2
    (f := fun z => (axisWeight (ν - μ) (-ν) z * ‖u z‖) ^ 2)
    (((contDiffOn_axisWeight _ _).continuousOn.mul hu.1.continuous.norm.continuousOn).pow 2)
    fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]
  exact (h1.integrable_of_hasCompactSupport h2).integrableOn.lintegral_lt_top.ne

end Mass

/-! ### Dilations and translations along the knot -/

/-- The dilation by `c` followed by the translation by `τ` along the knot. -/
def place (c τ : ℝ) (z : Coord) : Coord := c • z + Pi.single 0 τ

section Place

variable {F : Type*} [NormedAddCommGroup F] {c : ℝ} (hc : 0 < c) (τ : ℝ)
include hc

/-- The distance to the knot after a dilation. -/
theorem axisDist_place (z : Coord) : axisDist (place c τ z) = c * axisDist z := by
  have h : ∀ i : Fin 4, i ≠ 0 → place c τ z i = c * z i := fun i hi => by simp [place, hi]
  rw [axisDist, h 1 (by decide), h 2 (by decide), h 3 (by decide), axisDist,
    ← Real.sqrt_sq hc.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le]
  ring_nf

/-- The volume after a dilation. -/
theorem map_place : Measure.map (place c τ) volume = ENNReal.ofReal (c ^ 4)⁻¹ • volume := by
  have h := Measure.map_addHaar_smul (volume : Measure Coord) hc.ne'
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, abs_of_pos (by positivity)] at h
  have h' : place c τ = (· + Pi.single 0 τ) ∘ (c • · : Coord → Coord) := rfl
  rw [h', ← Measure.map_map (measurable_add_const _) (measurable_const_smul c), h,
    Measure.map_smul, map_add_right_eq_self]

/-- A dilation is a measurable embedding. -/
theorem measurableEmbedding_place : MeasurableEmbedding (place c τ) :=
  ((Homeomorph.smulOfNeZero c hc.ne').trans
    (Homeomorph.addRight (Pi.single 0 τ : Coord))).measurableEmbedding

/-- The mass after a dilation. -/
theorem weightMassOn_comp_place {T : Set Coord} (hT : MeasurableSet T) (μ ν : ℝ) (u : Coord → F) :
    weightMassOn (place c τ ⁻¹' T) μ ν (fun z => u (place c τ z)) =
      ENNReal.ofReal (c ^ (2 * μ - 4)) * weightMassOn T μ ν u := by
  set f : Coord → ℝ≥0∞ := fun w => ENNReal.ofReal ((axisWeight (ν - μ) (-ν) w * ‖u w‖) ^ 2)
    with hf
  have h3 : ∀ z : Coord, place c τ z 3 = c * z 3 := fun z => by simp [place]
  have e1 : place c τ ⁻¹' T ∩ {z | 0 < z 3} = place c τ ⁻¹' (T ∩ {z | 0 < z 3}) := by
    ext z
    simp [h3, hc]
  have e2 : ∀ z : Coord, 0 < z 3 → ENNReal.ofReal ((axisWeight (ν - μ) (-ν) z *
      ‖u (place c τ z)‖) ^ 2) = ENNReal.ofReal (c ^ (2 * μ)) * f (place c τ z) := fun z hz => by
    have hR := (axisDist_pos hz).1
    rw [hf, ← ENNReal.ofReal_mul (by positivity), axisWeight, axisWeight, axisDist_place hc, h3,
      Real.mul_rpow hc.le hR.le, Real.mul_rpow hc.le hz.le, mul_comm 2 μ, Real.rpow_mul hc.le]
    have e3 : c ^ μ * (c ^ (ν - μ) * c ^ (-ν)) = 1 := by
      rw [← Real.rpow_add hc, ← Real.rpow_add hc]
      ring_nf
      exact Real.rpow_zero c
    rw [Real.rpow_two, ← mul_pow]
    congr 2
    linear_combination (-(axisDist z ^ (ν - μ) * z 3 ^ (-ν) * ‖u (place c τ z)‖)) * e3
  have e3 : c ^ (2 * μ - 4) = c ^ (2 * μ) * (c ^ 4)⁻¹ := by
    rw [Real.rpow_sub hc, div_eq_mul_inv]
    norm_cast
  have hm : MeasurableSet (place c τ ⁻¹' T ∩ {z | 0 < z 3}) := by
    rw [e1]
    exact (measurableEmbedding_place hc τ).measurable (hT.inter isOpen_upperFour.measurableSet)
  rw [weightMassOn, setLIntegral_congr_fun hm fun z hz => e2 z hz.2,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, e1,
    ← (measurableEmbedding_place hc τ).lintegral_map,
    ← (measurableEmbedding_place hc τ).restrict_map, map_place hc, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← e3,
    weightMassOn]

end Place

/-! ### The covering -/

/-- A compact set at a distance from the knot. -/
def core : Set Coord := {z | axisDist z ∈ Icc (1 : ℝ) 2 ∧ z 0 ∈ Icc (-1 : ℝ) 1 ∧ 0 ≤ z 3}

/-- A neighbourhood of it. -/
def collar : Set Coord := {z | axisDist z ∈ Ioo (1 / 2 : ℝ) 4 ∧ z 0 ∈ Ioo (-2 : ℝ) 2}

/-- The core is compact. -/
theorem isCompact_core : IsCompact core := by
  refine (isCompact_Icc (a := fun _ : Fin 4 => (-2 : ℝ)) (b := fun _ => 2)).of_isClosed_subset ?_
    fun z hz => ?_
  · exact (isClosed_Icc.preimage continuous_axisDist).inter
      ((isClosed_Icc.preimage (continuous_apply 0)).inter
        (isClosed_le continuous_const (continuous_apply 3)))
  · obtain ⟨h1, h2, h3⟩ := abs_le_axisDist z
    have hi : ∀ i, |z i| ≤ 2 := by
      intro i
      fin_cases i
      · exact (abs_le.2 hz.2.1).trans one_le_two
      · exact h1.trans hz.1.2
      · exact h2.trans hz.1.2
      · exact h3.trans hz.1.2
    exact ⟨fun i => (abs_le.1 (hi i)).1, fun i => (abs_le.1 (hi i)).2⟩

/-- The neighbourhood is open. -/
theorem isOpen_collar : IsOpen collar :=
  (isOpen_Ioo.preimage continuous_axisDist).inter (isOpen_Ioo.preimage (continuous_apply 0))

/-- The core lies in its neighbourhood. -/
theorem core_subset_collar : core ⊆ collar := fun z hz =>
  ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1.1], by linarith [hz.2.1.2]⟩

/-- The dyadic dilations and the translations between them. -/
def dyadicPlace (i : ℤ × ℤ) : Coord → Coord := place (2 ^ i.1) (i.2 * 2 ^ i.1)

/-- The moved cores cover the half space. -/
theorem exists_mem_dyadicPlace_core {z : Coord} (hz : 0 < z 3) :
    ∃ i, z ∈ dyadicPlace i '' core := by
  have hR := (axisDist_pos hz).1
  set k := Int.log 2 (axisDist z)
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have h1 : (2 : ℝ) ^ k ≤ axisDist z := by simpa using Int.zpow_log_le_self (b := 2) one_lt_two hR
  have h2 : axisDist z < (2 : ℝ) ^ (k + 1) := by
    simpa using Int.lt_zpow_succ_log_self (b := 2) one_lt_two (axisDist z)
  set m := ⌊z 0 / 2 ^ k⌋
  set w : Coord := ((2 : ℝ) ^ k)⁻¹ • (z - (Pi.single 0 (m * 2 ^ k) : Coord))
  have hw : dyadicPlace (k, m) w = z := by
    simp [dyadicPlace, place, w, hk.ne']
  have hd : axisDist z = 2 ^ k * axisDist w := by
    rw [← axisDist_place hk (m * 2 ^ k), ← hw]
    rfl
  have h0 : w 0 = z 0 / 2 ^ k - m := by
    simp only [w, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, smul_eq_mul]
    field_simp
  have h3 : w 3 = z 3 / 2 ^ k := by
    simp [w, div_eq_inv_mul]
  refine ⟨(k, m), w, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, hw⟩
  · exact le_of_mul_le_mul_left ((mul_one _).trans_le (h1.trans_eq hd)) hk
  · rw [zpow_add_one₀ two_ne_zero, hd] at h2
    exact (lt_of_mul_lt_mul_left h2 hk.le).le
  · rw [h0]
    linarith [Int.floor_le (z 0 / 2 ^ k)]
  · rw [h0]
    linarith [Int.lt_floor_add_one (z 0 / 2 ^ k)]
  · rw [h3]
    positivity

/-- At most twelve moved neighbourhoods meet a point. -/
theorem encard_dyadicPlace_collar_le (z : Coord) :
    {i | z ∈ dyadicPlace i '' collar}.encard ≤ (12 : ℕ) := by
  set n := Int.log 2 (axisDist z)
  set f : ℤ × ℤ → ℤ × ℤ := fun i => (i.1, ⌊z 0 / 2 ^ i.1⌋ + i.2)
  set I : Finset (ℤ × ℤ) := (Finset.Icc (n - 1) (n + 1) ×ˢ Finset.Icc (-1) 2).image f
  have hI : I.card ≤ 12 := Finset.card_image_le.trans (by
    rw [Finset.card_product, Int.card_Icc, Int.card_Icc,
      show (n + 1 + 1 - (n - 1)).toNat = 3 by omega]
    rfl)
  have hsub : {i | z ∈ dyadicPlace i '' collar} ⊆ I := by
    rintro ⟨k, m⟩ ⟨w, hw, rfl⟩
    have hk : (0 : ℝ) < 2 ^ k := by positivity
    have hd : axisDist (dyadicPlace (k, m) w) = 2 ^ k * axisDist w := axisDist_place hk _ w
    have h0 : dyadicPlace (k, m) w 0 / 2 ^ k = w 0 + m := by
      simp only [dyadicPlace, place, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
      field_simp
    have hR : 0 < axisDist (dyadicPlace (k, m) w) := by
      rw [hd]
      exact mul_pos hk (by linarith [hw.1.1])
    have h1 : (2 : ℝ) ^ n ≤ axisDist (dyadicPlace (k, m) w) := by
      simpa using Int.zpow_log_le_self (b := 2) one_lt_two hR
    have h2 : axisDist (dyadicPlace (k, m) w) < (2 : ℝ) ^ (n + 1) := by
      simpa using Int.lt_zpow_succ_log_self (b := 2) one_lt_two (axisDist (dyadicPlace (k, m) w))
    have h3 : (2 : ℝ) ^ (k - 1) < 2 ^ (n + 1) := by
      refine lt_trans ?_ h2
      rw [hd, zpow_sub_one₀ two_ne_zero]
      exact mul_lt_mul_of_pos_left (by linarith [hw.1.1]) hk
    have h4 : (2 : ℝ) ^ n < 2 ^ (k + 2) := by
      refine h1.trans_lt ?_
      rw [hd, zpow_add₀ two_ne_zero]
      exact mul_lt_mul_of_pos_left (by norm_num; linarith [hw.1.2]) hk
    have h5 := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 h3
    have h6 := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 h4
    set q := ⌊dyadicPlace (k, m) w 0 / 2 ^ k⌋ with hq
    have h7 := Int.floor_le (dyadicPlace (k, m) w 0 / 2 ^ k)
    have h8 := Int.lt_floor_add_one (dyadicPlace (k, m) w 0 / 2 ^ k)
    rw [← hq, h0] at h7 h8
    have h9 : (q : ℝ) < m + 2 := by linarith [hw.2.2]
    have h10 : (m : ℝ) < q + 3 := by linarith [hw.2.1]
    have h11 : q < m + 2 := by exact_mod_cast h9
    have h12 : m < q + 3 := by exact_mod_cast h10
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(k, m - q), Finset.mem_product.2
      ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, Finset.mem_Icc.2 ⟨by dsimp only; omega, by
        dsimp only; omega⟩⟩, ?_⟩)
    simp only [f, ← hq, add_sub_cancel]
  calc _ ≤ (I : Set (ℤ × ℤ)).encard := encard_le_encard hsub
    _ ≤ _ := by
      rw [encard_coe_eq_coe_finsetCard]
      exact_mod_cast hI

/-- The masses over the moved neighbourhoods add up to at most twelve times the mass. -/
theorem tsum_weightMassOn_le {F : Type*} [NormedAddCommGroup F] (μ ν : ℝ) (u : Coord → F) :
    ∑' i, weightMassOn (dyadicPlace i '' collar) μ ν u ≤ 12 * weightMass μ ν u := by
  have hm : ∀ i : ℤ × ℤ, MeasurableSet (dyadicPlace i '' collar ∩ {z | 0 < z 3}) := fun i =>
    ((measurableEmbedding_place (zpow_pos two_pos _) _).measurableSet_image.2
      isOpen_collar.measurableSet).inter isOpen_upperFour.measurableSet
  simp only [weightMassOn, weightMass]
  rw [← lintegral_sum_measure]
  refine (lintegral_mono' (Measure.sum_restrict_le (M := 12) hm fun z =>
    (encard_le_encard fun i hi => hi.1).trans (encard_dyadicPlace_collar_le z)) le_rfl).trans ?_
  rw [lintegral_smul_measure, nsmul_eq_mul]
  exact mul_le_mul_right (lintegral_mono_set (iUnion_subset fun i => inter_subset_right)) _

/-- The mass is at most the sum of those over the moved cores. -/
theorem weightMass_le_tsum {F : Type*} [NormedAddCommGroup F] (μ ν : ℝ) (u : Coord → F) :
    weightMass μ ν u ≤ ∑' i, weightMassOn (dyadicPlace i '' core) μ ν u := by
  refine (lintegral_mono_set fun z hz => ?_).trans (lintegral_iUnion_le _ _)
  obtain ⟨i, hi⟩ := exists_mem_dyadicPlace_core hz
  exact mem_iUnion.2 ⟨i, hi, hz⟩

end KapustinWitten.KnotEstimate

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : System F)

/-- The system has degree `-1` and does not depend on the coordinate along the knot. -/
theorem op_comp_place {c : ℝ} (hc : 0 < c) (τ : ℝ) (u : Coord → F) {z : Coord} (hz : 0 < z 3) :
    S.op (fun z => u (place c τ z)) z = c • S.op u (place c τ z) := by
  have hd : fderiv ℝ (fun z => u (place c τ z)) z = c • fderiv ℝ u (place c τ z) := by
    simp only [place]
    rw [fderiv_comp_smul (f := fun z : Coord => u (z + (Pi.single 0 τ : Coord))),
      fderiv_comp_add_right]
  have ht : Fin.tail (place c τ z) = c • (Fin.tail z : Fin 3 → ℝ) := by
    funext i
    simp [Fin.tail, place]
  rw [op_eq_sum, op_eq_sum, hd, ht, S.zero_smul c hc _ (tail_mem_upperThree hz), smul_add,
    Finset.smul_sum, smul_apply, smul_inv_smul₀ hc.ne']
  simp only [smul_apply, map_smul]

/-- The mass of the image after a dilation. -/
theorem weightMassOn_op_place {c : ℝ} (hc : 0 < c) (τ : ℝ) {T : Set Coord} (hT : MeasurableSet T)
    (μ ν : ℝ) (u : Coord → F) :
    weightMassOn (place c τ ⁻¹' T) (μ - 1) (ν - 1) (S.op fun z => u (place c τ z)) =
      ENNReal.ofReal (c ^ (2 * μ - 4)) * weightMassOn T (μ - 1) (ν - 1) (S.op u) := by
  have e : c ^ (2 * μ - 4) = c ^ 2 * c ^ (2 * (μ - 1) - 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hc]
    push_cast
    ring_nf
  rw [e, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc, ← weightMassOn_comp_place hc τ hT,
    weightMassOn, weightMassOn, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun (((measurableEmbedding_place hc τ).measurable hT).inter
    isOpen_upperFour.measurableSet) fun z hz => ?_
  rw [S.op_comp_place hc τ u hz.2, norm_smul, Real.norm_of_nonneg hc.le,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  ring_nf

/-- The local gain on the core in terms of the weights. -/
theorem exists_core_gain (μ : ℝ) {ν₀ ν : ℝ}
    (h₀ : -(1 / 2) < ν₀) (h : ν₀ ≤ ν) (h₁ : ν < 3 / 2) :
    ∃ C : ℝ≥0, ∀ u : Coord → F, ContDiffOn ℝ 2 u {z | 0 < z 3} → weightMassOn collar μ ν₀ u ≠ ⊤ →
      weightMassOn core μ ν u ≤ C * (weightMassOn collar (μ - 1) (ν - 1) (S.op u) +
        weightMassOn collar μ (ν - 1) u) := by
  obtain ⟨C, hC⟩ := S.exists_local_gain h₀ h h₁ isCompact_core isOpen_collar core_subset_collar
    fun z hz h3 => by
      have h := hz.1.1
      rw [axisDist, h3, Real.one_le_sqrt] at h
      linarith
  have hm := isOpen_collar.measurableSet
  have hc : ∀ z ∈ collar, axisDist z ∈ Icc (1 / 4 : ℝ) 4 := fun z hz =>
    ⟨by linarith [hz.1.1], hz.1.2.le⟩
  set p := ((4 : ℝ) ^ |ν - μ|) ^ 2
  set q := ((4 : ℝ) ^ |ν - 1 - (μ - 1)|) ^ 2
  set r := ((4 : ℝ) ^ |ν - 1 - μ|) ^ 2
  refine ⟨p.toNNReal * C * (q.toNNReal + r.toNNReal), fun u hu hfin => ?_⟩
  have h2 : heightMass collar ν₀ u ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (heightMass_le hm hc)
  refine (weightMassOn_le isCompact_core.measurableSet fun z hz => hc z
    (core_subset_collar hz)).trans ?_
  have h3 : heightMass collar (ν - 1) (S.op u) + heightMass collar (ν - 1) u ≤
      (ENNReal.ofReal q + ENNReal.ofReal r) *
        (weightMassOn collar (μ - 1) (ν - 1) (S.op u) + weightMassOn collar μ (ν - 1) u) := by
    rw [mul_add]
    exact add_le_add ((heightMass_le hm hc).trans (mul_le_mul_left le_self_add _))
      ((heightMass_le hm hc).trans (mul_le_mul_left le_add_self _))
  refine (mul_le_mul_right ((hC u hu h2).trans (mul_le_mul_right h3 _)) _).trans_eq ?_
  push_cast
  simp only [ENNReal.ofReal, mul_assoc]
  rfl

/-- The local gain on a moved core. -/
theorem exists_place_gain (μ : ℝ) {ν₀ ν : ℝ}
    (h₀ : -(1 / 2) < ν₀) (h : ν₀ ≤ ν) (h₁ : ν < 3 / 2) :
    ∃ C : ℝ≥0, ∀ u : Coord → F, ContDiffOn ℝ 2 u {z | 0 < z 3} → weightMass μ ν₀ u ≠ ⊤ →
      ∀ c > 0, ∀ τ, weightMassOn (place c τ '' core) μ ν u ≤
        C * (weightMassOn (place c τ '' collar) (μ - 1) (ν - 1) (S.op u) +
          weightMassOn (place c τ '' collar) μ (ν - 1) u) := by
  obtain ⟨C, hC⟩ := S.exists_core_gain μ h₀ h h₁
  refine ⟨C, fun u hu hfin c hc τ => ?_⟩
  have hp := measurableEmbedding_place hc τ
  have hpre : ∀ T, place c τ ⁻¹' (place c τ '' T) = T := fun T => preimage_image_eq T hp.injective
  have e : ∀ {T}, MeasurableSet T → ∀ ν, weightMassOn T μ ν (fun z => u (place c τ z)) =
      ENNReal.ofReal (c ^ (2 * μ - 4)) * weightMassOn (place c τ '' T) μ ν u := fun {T} hT ν => by
    rw [← weightMassOn_comp_place hc τ (hp.measurableSet_image.2 hT), hpre]
  have hm := isOpen_collar.measurableSet
  have key := hC (fun z => u (place c τ z)) (hu.comp (by
      unfold place
      fun_prop) fun z (hz : 0 < z 3) => by simp [place, hz, hc]) (by
    rw [e hm]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top hfin (lintegral_mono_set inter_subset_right)))
  have e' := S.weightMassOn_op_place hc τ (hp.measurableSet_image.2 hm) μ ν u
  rw [hpre] at e'
  rw [e isCompact_core.measurableSet, e hm, e', ← mul_add, mul_left_comm] at key
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hc _)).ne'
    ENNReal.ofReal_ne_top).1 key

/-- **The gain.** -/
theorem exists_gain (μ : ℝ) {ν₀ ν : ℝ}
    (h₀ : -(1 / 2) < ν₀) (h : ν₀ ≤ ν) (h₁ : ν < 3 / 2) :
    ∃ C : ℝ≥0, ∀ u : Coord → F, ContDiffOn ℝ 2 u {z | 0 < z 3} → weightMass μ ν₀ u ≠ ⊤ →
      weightMass μ ν u ≤
        C * (weightMass (μ - 1) (ν - 1) (S.op u) + weightMass μ (ν - 1) u) := by
  obtain ⟨C, hC⟩ := S.exists_place_gain μ h₀ h h₁
  refine ⟨C * 12, fun u hu hfin => (weightMass_le_tsum μ ν u).trans ?_⟩
  calc _ ≤ ∑' i : ℤ × ℤ, C * (weightMassOn (dyadicPlace i '' collar) (μ - 1) (ν - 1) (S.op u) +
        weightMassOn (dyadicPlace i '' collar) μ (ν - 1) u) :=
        ENNReal.tsum_le_tsum fun i => hC u hu hfin _ (zpow_pos two_pos _) _
    _ ≤ C * (12 * weightMass (μ - 1) (ν - 1) (S.op u) + 12 * weightMass μ (ν - 1) u) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
        exact mul_le_mul_right (add_le_add (tsum_weightMassOn_le _ _ _)
          (tsum_weightMassOn_le _ _ _)) _
    _ = _ := by
        rw [← mul_add, ← mul_assoc]
        norm_cast

variable {S} in
/-- **The bounds at higher weights in the normal coordinate.** -/
theorem HasBound.mono {μ ν₀ ν : ℝ} (h₀ : -(1 / 2) < ν₀) (h : ν₀ ≤ ν)
    (h₁ : ν < 3 / 2) (hS : S.HasBound μ ν₀) : S.HasBound μ ν := by
  have step : ∀ {ν₀ ν : ℝ}, -(1 / 2) < ν₀ → ν₀ ≤ ν → ν - 1 ≤ ν₀ → ν < 3 / 2 →
      S.HasBound μ ν₀ → S.HasBound μ ν := by
    rintro ν₀ ν h₀ h h' h₁ ⟨C, hC⟩
    obtain ⟨C', hC'⟩ := S.exists_gain μ h₀ h h₁
    refine ⟨C' * (1 + C), fun u hu => ?_⟩
    have h1 : ContDiff ℝ 2 u := hu.1.of_le (by exact WithTop.coe_le_coe.2 le_top)
    refine (hC' u h1.contDiffOn (IsTestFour.weightMass_ne_top hu _ _)).trans ?_
    have h2 : weightMass μ (ν - 1) u ≤ C * weightMass (μ - 1) (ν - 1) (S.op u) :=
      (weightMass_mono μ h' u).trans ((hC u hu).trans
        (mul_le_mul_right (weightMass_mono _ (by linarith) _) _))
    refine (mul_le_mul_right (add_le_add le_rfl h2) _).trans_eq ?_
    push_cast
    ring
  exact step (by linarith) (by linarith) (by linarith) h₁
    (step (ν := (ν₀ + ν) / 2) h₀ (by linarith) (by linarith) (by linarith) hS)

end KapustinWitten.KnotEstimate.System

end
