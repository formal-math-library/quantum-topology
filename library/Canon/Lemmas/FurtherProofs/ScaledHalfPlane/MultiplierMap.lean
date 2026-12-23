/-
Multiplication of sections of half planes with marked points as maps of their spaces.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Multiplier
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.SmoothSections

/-!
# The maps of multipliers

## Main results

* `ScaledHalfPlane.eLpNorm_area_le`: the norms for two sets of marked points and weights.
* `ScaledHalfPlane.IsMultiplier.exists_map`, `ScaledHalfPlane.exists_targetMap`: a multiplier acts
  on sections and on right-hand sides.
* `ScaledHalfPlane.symbol_productRule`: the product rule for the operators.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
open KnotContact (upperHalf)

noncomputable section

namespace ScaledHalfPlane

variable {d e : ℕ} {X X' : Finset ℂ} {C C' c : ℝ} {w w' : ℂ → ℝ}
  {F : ℝ → Submodule ℝ (Fin d → ℂ)} {F' : ℝ → Submodule ℝ (Fin e → ℂ)}

theorem restrict_absolutelyContinuous_area (hX : IsMarking X) (hw : IsWeight X C w) :
    volume.restrict upperHalf ≪ area X w :=
  Measure.ae_le_iff_absolutelyContinuous.1 fun _ h => (ae_area_iff hX hw).1 h

section Norm

variable {E E' : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E'] {f : ℂ → E} {g : ℂ → E'}

/-- The norm for the area as an integral over the half plane. -/
private theorem eLpNorm_area (hw : IsWeight X C w)
    (hf : AEStronglyMeasurable f (volume.restrict upperHalf)) :
    eLpNorm f 4 (area X w) =
      (∫⁻ z in upperHalf, ENNReal.ofReal ((w z * ‖f z‖) ^ 4 * density X z)) ^ (1 / 4 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), area,
    lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable (by fun_prop)]
  norm_num
  congr 1
  refine lintegral_congr fun z => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul' (by positivity)]
  ring_nf

/-- **Two norms.**  A map bounded by another one at the quotient of the weights is so in `L⁴`, if
the scales are comparable where it is not zero. -/
theorem eLpNorm_area_le (hX : IsMarking X) (hX' : IsMarking X') (hw : IsWeight X C w)
    (hw' : IsWeight X' C' w') (hf : AEStronglyMeasurable f (volume.restrict upperHalf))
    (hg : AEStronglyMeasurable g (volume.restrict upperHalf)) {a : ℝ} (ha : 0 ≤ a) (hc : 1 ≤ c)
    (h : ∀ᵐ z ∂volume.restrict upperHalf, g z = 0 ∨
      (w' z * ‖g z‖ ≤ a * (w z * ‖f z‖) ∧ scale X z ≤ c * scale X' z)) :
    eLpNorm g 4 (area X' w') ≤ ENNReal.ofReal (a * c) * eLpNorm f 4 (area X w) := by
  have hac : 0 ≤ a * c := by positivity
  have hle : ∫⁻ z in upperHalf, ENNReal.ofReal ((w' z * ‖g z‖) ^ 4 * density X' z) ≤
      ENNReal.ofReal (a * c) ^ 4 *
        ∫⁻ z in upperHalf, ENNReal.ofReal ((w z * ‖f z‖) ^ 4 * density X z) := by
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono_ae ?_
    filter_upwards [h, ae_restrict_mem_diff X, ae_restrict_mem_diff X'] with z h hz hz'
    rcases h with h | ⟨h, h'⟩
    · simp [h]
    rw [← ENNReal.ofReal_pow hac, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hs := scale_pos hX.1 hz.2
    have hs' := scale_pos hX'.1 hz'.2
    have hd : density X' z ≤ c ^ 4 * density X z := by
      rw [density_eq hX.1 hz.2, density_eq hX'.1 hz'.2]
      have h₁ : scale X z ^ 2 ≤ c ^ 4 * scale X' z ^ 2 := by
        calc scale X z ^ 2 ≤ (c * scale X' z) ^ 2 := by gcongr
          _ = c ^ 2 * scale X' z ^ 2 := by ring
          _ ≤ c ^ 4 * scale X' z ^ 2 := by gcongr; norm_num
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hg0 : 0 ≤ w' z * ‖g z‖ := mul_nonneg (hw'.pos z hz').le (norm_nonneg _)
    calc (w' z * ‖g z‖) ^ 4 * density X' z
        ≤ (a * (w z * ‖f z‖)) ^ 4 * (c ^ 4 * density X z) := by
          gcongr
          exact (density_pos hX'.1 hz'.2).le
      _ = (a * c) ^ 4 * ((w z * ‖f z‖) ^ 4 * density X z) := by ring
  rw [eLpNorm_area hw' hg, eLpNorm_area hw hf]
  refine (ENNReal.rpow_le_rpow hle (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The same for elements of `L⁴`. -/
theorem norm_le_of_ae (hX : IsMarking X) (hX' : IsMarking X') (hw : IsWeight X C w)
    (hw' : IsWeight X' C' w') (f : Lp E 4 (area X w)) (g : Lp E' 4 (area X' w')) {a : ℝ}
    (ha : 0 ≤ a) (hc : 1 ≤ c) (h : ∀ᵐ z ∂volume.restrict upperHalf, g z = 0 ∨
      (w' z * ‖g z‖ ≤ a * (w z * ‖f z‖) ∧ scale X z ≤ c * scale X' z)) :
    ‖g‖ ≤ a * c * ‖f‖ := by
  have h1 := eLpNorm_area_le hX hX' hw hw'
    ((Lp.aestronglyMeasurable f).mono_ac (restrict_absolutelyContinuous_area hX hw))
    ((Lp.aestronglyMeasurable g).mono_ac (restrict_absolutelyContinuous_area hX' hw')) ha hc h
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← Lp.norm_def,
    ← Lp.norm_def] at h2

end Norm

section Field

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- A field of linear maps that is bounded by the quotient of the weights acts on `L⁴`, if the
scales are comparable where it is not zero. -/
theorem exists_fieldMap (hX : IsMarking X) (hX' : IsMarking X') (hw : IsWeight X C w)
    (hw' : IsWeight X' C' w') {P : ℂ → E →L[ℝ] E'}
    (hP : AEStronglyMeasurable P (volume.restrict upperHalf)) {a : ℝ} (ha : 0 ≤ a) (hc : 1 ≤ c)
    (h : ∀ᵐ z ∂volume.restrict upperHalf, P z = 0 ∨
      (w' z * ‖P z‖ ≤ a * w z ∧ scale X z ≤ c * scale X' z)) :
    ∃ T : Lp E 4 (area X w) →L[ℝ] Lp E' 4 (area X' w'), ‖T‖ ≤ a * c ∧
      ∀ f, (T f : ℂ → E') =ᵐ[volume.restrict upperHalf] fun z => P z (f z) := by
  have hfm (f : Lp E 4 (area X w)) : AEStronglyMeasurable f (volume.restrict upperHalf) :=
    (Lp.aestronglyMeasurable f).mono_ac (restrict_absolutelyContinuous_area hX hw)
  have hPm (f : Lp E 4 (area X w)) :
      AEStronglyMeasurable (fun z => P z (f z)) (volume.restrict upperHalf) :=
    (ContinuousLinearMap.id ℝ (E →L[ℝ] E')).aestronglyMeasurable_comp₂ hP (hfm f)
  have hle (f : Lp E 4 (area X w)) : eLpNorm (fun z => P z (f z)) 4 (area X' w') ≤
      ENNReal.ofReal (a * c) * eLpNorm f 4 (area X w) := by
    refine eLpNorm_area_le hX hX' hw hw' (hfm f) (hPm f) ha hc ?_
    filter_upwards [h, ae_restrict_mem_diff X'] with z h hz
    refine h.imp (fun h => by rw [h, zero_apply]) fun h => ⟨?_, h.2⟩
    calc w' z * ‖P z (f z)‖ ≤ w' z * (‖P z‖ * ‖f z‖) :=
          mul_le_mul_of_nonneg_left ((P z).le_opNorm _) (hw'.pos z hz).le
      _ = w' z * ‖P z‖ * ‖f z‖ := by ring
      _ ≤ a * w z * ‖f z‖ := mul_le_mul_of_nonneg_right h.1 (norm_nonneg _)
      _ = a * (w z * ‖f z‖) := by ring
  have hmem (f : Lp E 4 (area X w)) : MemLp (fun z => P z (f z)) 4 (area X' w') :=
    ⟨(hPm f).mono_ac (area_absolutelyContinuous X' w'),
      (hle f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f))⟩
  have hcoe (f : Lp E 4 (area X w)) :
      ((hmem f).toLp : ℂ → E') =ᵐ[volume.restrict upperHalf] fun z => P z (f z) :=
    (ae_area_iff hX' hw').1 (hmem f).coeFn_toLp
  let L : Lp E 4 (area X w) →ₗ[ℝ] Lp E' 4 (area X' w') :=
    { toFun := fun f => (hmem f).toLp
      map_add' := fun f g => by
        refine Lp.ext ((ae_area_iff hX' hw').2 ?_)
        filter_upwards [hcoe (f + g), hcoe f, hcoe g, (ae_area_iff hX hw).1 (Lp.coeFn_add f g),
          (ae_area_iff hX' hw').1 (Lp.coeFn_add (hmem f).toLp (hmem g).toLp)] with z h h₁ h₂ h₃ h₄
        rw [h, h₄, Pi.add_apply, h₁, h₂, h₃, Pi.add_apply, map_add]
      map_smul' := fun t f => by
        refine Lp.ext ((ae_area_iff hX' hw').2 ?_)
        filter_upwards [hcoe (t • f), hcoe f, (ae_area_iff hX hw).1 (Lp.coeFn_smul t f),
          (ae_area_iff hX' hw').1 (Lp.coeFn_smul t (hmem f).toLp)] with z h h₁ h₂ h₃
        rw [RingHom.id_apply, h, h₃, Pi.smul_apply, h₁, h₂, Pi.smul_apply, map_smul] }
  refine ⟨L.mkContinuous (a * c) fun f => ?_, L.mkContinuous_norm_le (by positivity) _, hcoe⟩
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f))
    (hle f)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← Lp.norm_def,
    ← Lp.norm_toLp _ (hmem f)] at h1

end Field

/-- Multiplication of right-hand sides. -/
theorem exists_targetMap (hX : IsMarking X) (hX' : IsMarking X') (hw : IsWeight X C w)
    (hw' : IsWeight X' C' w') (hc : 1 ≤ c) {m : ℂ → (Fin d → ℂ) →L[ℝ] Fin e → ℂ}
    (hm : AEStronglyMeasurable m (volume.restrict upperHalf))
    (hb : ∀ᵐ z ∂volume.restrict upperHalf, m z = 0 ∨
      (w' z * ‖m z‖ ≤ c * w z ∧ scale X z ≤ c * scale X' z)) :
    ∃ N : Lp (Fin d → ℂ) 4 (area X w) →L[ℝ] Lp (Fin e → ℂ) 4 (area X' w'), ‖N‖ ≤ c ^ 3 ∧
      ∀ f, (N f : ℂ → _) =ᵐ[volume.restrict upperHalf] fun z => m z (f z) := by
  obtain ⟨N, hN, h⟩ := exists_fieldMap hX hX' hw hw' hm (zero_le_one.trans hc) hc hb
  exact ⟨N, hN.trans (by nlinarith [mul_nonneg (zero_le_one.trans hc) (zero_le_one.trans hc)]), h⟩

/-- The scaled jet of a product. -/
theorem jet_clm_apply {m : ℂ → (Fin d → ℂ) →L[ℝ] Fin e → ℂ} {v : ℂ → Fin d → ℂ} {z : ℂ}
    (hX : X.Nonempty) (hz : z ∈ upperHalf \ X) (hm : DifferentiableWithinAt ℝ m upperHalf z)
    (hv : DifferentiableWithinAt ℝ v upperHalf z) :
    jet X' (fun z => m z (v z)) z = productRule X X' m z (jet X v z) := by
  have hs := (scale_pos hX hz.2).ne'
  have h := fderivWithin_clm_apply (uniqueDiffOn_upperHalf z hz.1) hm hv
  simp only [jet, productRule, h, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.flip_apply, map_smul, inv_smul_smul₀ hs, add_comm]

theorem productRule_productRule {f : ℕ} {X'' : Finset ℂ} {m : ℂ → (Fin d → ℂ) →L[ℝ] Fin e → ℂ}
    {m' : ℂ → (Fin e → ℂ) →L[ℝ] Fin f → ℂ} {z : ℂ} (hX' : X'.Nonempty) (hz : z ∈ upperHalf \ X')
    (hm : DifferentiableWithinAt ℝ m upperHalf z) (hm' : DifferentiableWithinAt ℝ m' upperHalf z)
    (j : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) :
    productRule X' X'' m' z (productRule X X' m z j) =
      productRule X X'' (fun z => (m' z).comp (m z)) z j := by
  have hs := (scale_pos hX' hz.2).ne'
  have h := fderivWithin_clm_comp (uniqueDiffOn_upperHalf z hz.1) hm' hm
  simp only [productRule, h, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, map_smul, map_add,
    inv_smul_smul₀ hs, add_assoc, add_left_comm]

theorem productRule_sum {ι : Type*} (t : Finset ι) {m : ι → ℂ → (Fin d → ℂ) →L[ℝ] Fin e → ℂ}
    {z : ℂ} (hz : z ∈ upperHalf) (hm : ∀ i ∈ t, DifferentiableWithinAt ℝ (m i) upperHalf z)
    (j : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) :
    productRule X X' (fun z => ∑ i ∈ t, m i z) z j = ∑ i ∈ t, productRule X X' (m i) z j := by
  have h := fderivWithin_fun_sum (uniqueDiffOn_upperHalf z hz) hm
  simp only [productRule, h, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    sum_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [Prod.fst_sum, Prod.snd_sum, Finset.smul_sum, Finset.sum_add_distrib]

/-- **The product rule** for a field `m` of real linear maps. -/
theorem symbol_productRule_real {m : ℂ → (Fin d → ℂ) →L[ℝ] Fin e → ℂ} {z : ℂ} (hz : z ∉ X)
    (hX : X.Nonempty) (B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (B' : ℂ → (Fin e → ℂ) →L[ℝ] Fin e → ℂ)
    (j : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) :
    symbol X' B' z (productRule X X' m z j) =
      (scale X' z / scale X z) • m z (symbol X B z j) +
        scale X' z • (fderivWithin ℝ m upperHalf z 1 j.1 +
          Complex.I • fderivWithin ℝ m upperHalf z Complex.I j.1 +
          B' z (m z j.1) - m z (B z j.1)) +
        (scale X' z / scale X z) • (Complex.I • m z j.2.2 - m z (Complex.I • j.2.2)) := by
  have hs : (scale X z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (scale_pos hX hz).ne'
  simp only [symbol, productRule, ContinuousLinearMap.coprod_apply, ContinuousLinearMap.prod_apply,
    smul_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.id_apply, map_add, map_smul]
  match_scalars <;> field_simp [hs] <;> simp

/-- **The product rule** for a complex linear field `m`: the operator of `B'` on `m v` is `m` times
the operator of `B` on `v`, up to the term of order zero `∂m + B' m - m B`. -/
theorem symbol_productRule {m : ℂ → (Fin d → ℂ) →L[ℝ] Fin e → ℂ} {z : ℂ}
    (hm : ∀ v, m z (Complex.I • v) = Complex.I • m z v) (hz : z ∉ X) (hX : X.Nonempty)
    (B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (B' : ℂ → (Fin e → ℂ) →L[ℝ] Fin e → ℂ)
    (j : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) :
    symbol X' B' z (productRule X X' m z j) =
      (scale X' z / scale X z) • m z (symbol X B z j) +
        scale X' z • (fderivWithin ℝ m upperHalf z 1 j.1 +
          Complex.I • fderivWithin ℝ m upperHalf z Complex.I j.1 +
          B' z (m z j.1) - m z (B z j.1)) := by
  rw [symbol_productRule_real hz hX B B' j, hm, sub_self, smul_zero, add_zero]

section Multiplier

variable {m : ℂ → (Fin d → ℂ) →L[ℝ] Fin e → ℂ} {z : ℂ}

/-- A multiplier vanishes near the new marked points. -/
theorem IsMultiplier.eventually_eq_zero (hX : IsMarking X) (hm : IsMultiplier X w F X' w' F' c m)
    {a : ℂ} (ha : a ∈ upperHalf \ X) (ha' : a ∈ X') : ∀ᶠ z in 𝓝[upperHalf] a, m z = 0 := by
  have hp := scale_pos hX.1 (z := a) ha.2
  have hc := zero_lt_one.trans_le hm.one_le
  have h : ∀ᶠ z in 𝓝[upperHalf \ {a}] a, m z = 0 := by
    filter_upwards [nhdsWithin_le_nhds ((contDiffAt_scale hX.1 ha.2).continuousAt.eventually
        (lt_mem_nhds (half_lt_self hp))),
      nhdsWithin_le_nhds (Metric.ball_mem_nhds a (div_pos (half_pos hp) hc)),
      nhdsWithin_le_nhds (((X ∪ X').erase a).finite_toSet.isClosed.isOpen_compl.mem_nhds
        (by simp)), self_mem_nhdsWithin] with z h₁ h₂ h₃ hz
    have hz' : z ∉ X ∪ X' := fun h => h₃ (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hz.2, h⟩))
    refine (hm.comparable z ⟨hz.1, hz'⟩).elim (fun h => h.self_of_nhdsWithin hz.1) fun h => ?_
    have h₄ := scale_le ha' (z := z) hz.2
    rw [mem_ball_iff_norm, lt_div_iff₀ hc] at h₂
    nlinarith [h.1]
  have hne : (𝓝[upperHalf \ {a}] a).NeBot :=
    accPt_principal_iff_nhdsWithin.1 (uniqueDiffOn_upperHalf a ha.1).accPt
  have h0 : m a = 0 := tendsto_nhds_unique
    ((contDiffWithinAt_of_sdiff hm.contDiffOn ha).continuousWithinAt.mono sdiff_subset)
    (tendsto_const_nhds.congr' (h.mono fun _ h => h.symm))
  rw [← insert_sdiff_self_of_mem ha.1, nhdsWithin_insert]
  exact eventually_sup.2 ⟨h0, h⟩

/-- Multipliers carry test maps to test maps. -/
theorem IsMultiplier.isTest (hX : IsMarking X) (hm : IsMultiplier X w F X' w' F' c m)
    {v : ℂ → Fin d → ℂ} (hv : IsTest X F v) : IsTest X' F' fun z => m z (v z) := by
  obtain ⟨K, hK, hKX, h0⟩ := hv.support
  have hnear {a : ℂ} (ha : a ∉ K) : ∀ᶠ z in 𝓝[upperHalf] a, v z = 0 := by
    filter_upwards [nhdsWithin_le_nhds (hK.isClosed.isOpen_compl.mem_nhds ha),
      self_mem_nhdsWithin] with z h hz using h0 z hz h
  have hzero (a : ℂ) (ha : a ∈ X') : ∀ᶠ z in 𝓝[upperHalf] a, m z (v z) = 0 := by
    by_cases haK : a ∈ K
    · exact (hm.eventually_eq_zero hX (hKX haK) ha).mono fun z h => by rw [h, zero_apply]
    · exact (hnear haK).mono fun z h => by rw [h, map_zero]
  obtain ⟨U, hU, hXU, hUm⟩ := mem_nhdsSet_iff_exists.1 (mem_nhdsSet_iff_forall.2 fun a ha =>
    eventually_nhdsWithin_iff.1 (hzero a (Finset.mem_coe.1 ha)))
  refine ⟨fun z hz => ?_, fun s => ?_, K \ U, hK.diff hU,
    fun z hz => ⟨(hKX hz.1).1, fun h => hz.2 (hXU h)⟩, fun z hz h => ?_⟩
  · by_cases hzX : z ∈ X
    · have h := hnear fun h => (hKX h).2 hzX
      exact (contDiffWithinAt_const (c := (0 : Fin e → ℂ))).congr_of_eventuallyEq
        (h.mono fun z h => by simp only [h, map_zero]) (by rw [h.self_of_nhdsWithin hz, map_zero])
    · exact (contDiffWithinAt_of_sdiff hm.contDiffOn ⟨hz, hzX⟩).clm_apply (hv.contDiffOn z hz)
  · by_cases hs : (s : ℂ) ∈ X
    · rw [h0 s (by simp [upperHalf]) fun h => (hKX h).2 hs, map_zero]
      exact zero_mem _
    · exact hm.boundary s hs _ (hv.boundary s)
  · by_cases hzK : z ∈ K
    · exact hUm (of_not_not fun hzU => h ⟨hzK, hzU⟩) hz
    · rw [h0 z hz hzK, map_zero]

/-- The field of the product rule is measurable. -/
private theorem IsMultiplier.aestronglyMeasurable (hX : IsMarking X) (hX' : IsMarking X')
    (hm : IsMultiplier X w F X' w' F' c m) :
    AEStronglyMeasurable (productRule X X' m) (volume.restrict upperHalf) := by
  refine aestronglyMeasurable_of_continuousOn (X := X ∪ X') ?_
  have hs : (upperHalf \ (X ∪ X' : Finset ℂ) : Set ℂ) ⊆ upperHalf \ X :=
    sdiff_subset_sdiff_right (by simp)
  have h₁ := hm.contDiffOn.continuousOn.mono hs
  have h₂ := (continuousOn_fderivWithin hm.contDiffOn).mono hs
  have h₃ : ContinuousOn (fun z => (scale X z)⁻¹) (upperHalf \ (X ∪ X' : Finset ℂ)) :=
    ((continuousOn_scale hX).mono hs).inv₀ fun z hz => (scale_pos hX.1 (hs hz).2).ne'
  have h₄ : ContinuousOn (scale X') (upperHalf \ (X ∪ X' : Finset ℂ)) :=
    (continuousOn_scale hX').mono (sdiff_subset_sdiff_right (by simp))
  have h₅ (u : ℂ) (p : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] Fin d → ℂ) :
      ContinuousOn (fun z => scale X' z • ((fderivWithin ℝ m upperHalf z u).comp
        (ContinuousLinearMap.fst ℝ _ _) + (scale X z)⁻¹ • (m z).comp p))
        (upperHalf \ (X ∪ X' : Finset ℂ)) :=
    h₄.smul (((h₂.clm_apply continuousOn_const).clm_comp continuousOn_const).add
      (h₃.smul (h₁.clm_comp continuousOn_const)))
  exact (ContinuousLinearMap.prodL ℝ).continuous.comp_continuousOn
    ((h₁.clm_comp continuousOn_const).prodMk
      ((ContinuousLinearMap.prodL ℝ).continuous.comp_continuousOn ((h₅ _ _).prodMk (h₅ _ _))))

theorem productRule_eq_zero (hz : z ∈ upperHalf) (h : m =ᶠ[𝓝[upperHalf] z] 0) :
    productRule X X' m z = 0 := by
  have h' : fderivWithin ℝ m upperHalf z = 0 := by
    rw [h.fderivWithin_eq (h.self_of_nhdsWithin hz)]
    exact fderivWithin_const_apply _
  ext j <;> simp [productRule, h', h.self_of_nhdsWithin hz]

/-- The field of the product rule is bounded by the multiplier and its scaled derivative. -/
theorem norm_productRule_le (hc : 1 ≤ c) (hz : 0 < scale X z) (hz' : 0 ≤ scale X' z)
    (h : scale X' z ≤ c * scale X z) :
    ‖productRule X X' m z‖ ≤ c * (scale X z * ‖fderivWithin ℝ m upperHalf z‖ + ‖m z‖) := by
  have hc0 := zero_le_one.trans hc
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun j => ?_
  have h₁ (u : ℂ) (hu : ‖u‖ = 1) (x : Fin d → ℂ) (hx : ‖x‖ ≤ ‖j‖) :
      ‖scale X' z • (fderivWithin ℝ m upperHalf z u j.1 + (scale X z)⁻¹ • m z x)‖ ≤
        c * (scale X z * ‖fderivWithin ℝ m upperHalf z‖ + ‖m z‖) * ‖j‖ := by
    have h₂ : ‖fderivWithin ℝ m upperHalf z u j.1‖ ≤ ‖fderivWithin ℝ m upperHalf z‖ * ‖j‖ := by
      have h := (fderivWithin ℝ m upperHalf z).le_opNorm u
      rw [hu, mul_one] at h
      exact ((fderivWithin ℝ m upperHalf z u).le_of_opNorm_le h _).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le j) (norm_nonneg _))
    have h₃ : ‖m z x‖ ≤ ‖m z‖ * ‖j‖ :=
      ((m z).le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    rw [norm_smul, Real.norm_of_nonneg hz']
    calc scale X' z * ‖fderivWithin ℝ m upperHalf z u j.1 + (scale X z)⁻¹ • m z x‖
        ≤ c * scale X z * (‖fderivWithin ℝ m upperHalf z‖ * ‖j‖ +
          (scale X z)⁻¹ * (‖m z‖ * ‖j‖)) := by
          refine mul_le_mul h ((norm_add_le _ _).trans (add_le_add h₂ ?_)) (norm_nonneg _)
            (by positivity)
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hz.le]
          gcongr
      _ = c * (scale X z * ‖fderivWithin ℝ m upperHalf z‖ + ‖m z‖) * ‖j‖ := by field_simp
  refine max_le ?_ (max_le (h₁ 1 (by simp) _ ((norm_fst_le _).trans (norm_snd_le j)))
    (h₁ Complex.I (by simp) _ ((norm_snd_le _).trans (norm_snd_le j))))
  calc ‖m z j.1‖ ≤ ‖m z‖ * ‖j‖ :=
        ((m z).le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le j) (norm_nonneg _))
    _ ≤ c * (scale X z * ‖fderivWithin ℝ m upperHalf z‖ + ‖m z‖) * ‖j‖ := by
      gcongr
      nlinarith [mul_nonneg hz.le (norm_nonneg (fderivWithin ℝ m upperHalf z)), norm_nonneg (m z)]

/-- The multiplication of sections by a multiplier. -/
theorem IsMultiplier.exists_map (hX : IsMarking X) (hX' : IsMarking X') (hw : IsWeight X C w)
    (hw' : IsWeight X' C' w') (hm : IsMultiplier X w F X' w' F' c m) :
    ∃ M : sections X w F →L[ℝ] sections X' w' F', ‖M‖ ≤ 2 * c ^ 4 ∧
      ∀ ξ, ((M ξ).1 : ℂ → _) =ᵐ[volume.restrict upperHalf] fun z =>
        productRule X X' m z (ξ.1 z) := by
  have hc := zero_le_one.trans hm.one_le
  obtain ⟨T, hT, hTf⟩ := exists_fieldMap hX hX' hw hw' (hm.aestronglyMeasurable hX hX')
    (a := 2 * c ^ 2) (by positivity) hm.one_le (by
      filter_upwards [ae_restrict_mem_diff (X ∪ X'), ae_restrict_mem_diff X,
        ae_restrict_mem_diff X'] with z hz hzX hzX'
      refine (hm.comparable z hz).imp (productRule_eq_zero hz.1) fun h => ⟨?_, h.1⟩
      have h₁ := norm_productRule_le (m := m) hm.one_le (scale_pos hX.1 hzX.2)
        (scale_pos hX'.1 hzX'.2).le h.2
      have h₂ := hm.norm_le z hz
      have h₃ := hm.norm_fderiv_le z hz
      calc w' z * ‖productRule X X' m z‖
          ≤ w' z * (c * (scale X z * ‖fderivWithin ℝ m upperHalf z‖ + ‖m z‖)) :=
            mul_le_mul_of_nonneg_left h₁ (hw'.pos z hzX').le
        _ = c * (w' z * (scale X z * ‖fderivWithin ℝ m upperHalf z‖) + w' z * ‖m z‖) := by ring
        _ ≤ c * (c * w z + c * w z) := by gcongr
        _ = 2 * c ^ 2 * w z := by ring)
  have hmem : ∀ ξ ∈ sections X w F, T ξ ∈ sections X' w' F' :=
    forall_mem_sections ((Submodule.isClosed_topologicalClosure _).preimage T.continuous)
      fun ξ v hv hξ => Submodule.le_topologicalClosure _ (Submodule.subset_span
        ⟨_, hm.isTest hX hv, (ae_area_iff hX' hw').2 (by
          filter_upwards [hTf ξ, (ae_area_iff hX hw).1 hξ, ae_restrict_mem_diff X] with z h h' hz
          rw [h, h', jet_clm_apply hX.1 hz ((contDiffWithinAt_of_sdiff hm.contDiffOn
            hz).differentiableWithinAt (by simp))
            (hv.contDiffOn.differentiableOn (by simp) z hz.1)])⟩)
  refine ⟨(T.comp (sections X w F).subtypeL).codRestrict _ fun ξ => hmem ξ ξ.2, ?_, fun ξ => hTf ξ⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
  refine (T.le_of_opNorm_le hT ξ).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  nlinarith [mul_nonneg (pow_nonneg hc 3) (sub_nonneg.2 hm.one_le)]

end Multiplier

end ScaledHalfPlane

end
