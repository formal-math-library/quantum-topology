/-
Operators in the weighted spaces of a disc with slow ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.EndWeight
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Gauged
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Fredholm

/-!
# Small weights and slow ends

The weight of a disc falls off, or grows, with small exponents at the punctures and at infinity.
Taking it off shifts the terms of the ends by these exponents, so slow ends become invertible, and
the index is the sum of theirs.

## Main results

* `KnotContact.isFredholm_index_endWeight`: the index for shifted ends that are invertible.
* `KnotContact.exists_index_endWeight`: the index for slow ends and small exponents.
-/

open Set Filter Topology Bornology

noncomputable section

namespace KnotContact

open ScaledHalfPlane
open Gluing (endWeight isWeight_endWeight)

variable {X : Finset ℂ}

/-- The function `1 + |z|²` is a weight. -/
private theorem exists_isWeight_one_add_sq (hX : IsMarking X) :
    ∃ C, IsWeight X C fun z => 1 + ‖z‖ ^ 2 := by
  obtain ⟨a, ha⟩ := hX.1
  have hd (z : ℂ) : HasFDerivAt (fun z : ℂ => 1 + ‖z‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1
  refine ⟨2 * (1 + ‖a‖), (contDiff_const.add (contDiff_norm_sq ℝ)).contDiffOn,
    fun z _ => by positivity, fun z hz => ?_⟩
  rw [(hd z).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_upperHalf z hz.1), two_smul]
  have h₁ := (scale_le ha (by rintro rfl; exact hz.2 ha)).trans (norm_sub_le z a)
  have h₂ : ‖innerSL ℝ z + innerSL ℝ z‖ ≤ 2 * ‖z‖ :=
    (norm_add_le _ _).trans_eq (by rw [innerSL_apply_norm, two_mul])
  calc _ ≤ (‖z‖ + ‖a‖) * (2 * ‖z‖) := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg a, norm_nonneg z]

variable {C C' : ℝ} {v w : ℂ → ℝ} {z : ℂ}

/-- The slope of the logarithm of a weight: the term that it takes off. -/
private def logSlope (w : ℂ → ℝ) (z : ℂ) : ℂ :=
  (w z : ℂ)⁻¹ * (fderivWithin ℝ w upperHalf z 1 +
    Complex.I * fderivWithin ℝ w upperHalf z Complex.I)

private theorem logSlope_mul (hv : IsWeight X C v) (hw : IsWeight X C' w) (hz : z ∈ upperHalf \ X) :
    logSlope (fun z => v z * w z) z = logSlope v z + logSlope w z := by
  have h₁ := Complex.ofReal_ne_zero.2 (hv.pos z hz).ne'
  have h₂ := Complex.ofReal_ne_zero.2 (hw.pos z hz).ne'
  rw [logSlope, logSlope, logSlope, fderivWithin_fun_mul (uniqueDiffOn_upperHalf z hz.1)
      (hv.hasFDerivWithinAt hz).differentiableWithinAt
      (hw.hasFDerivWithinAt hz).differentiableWithinAt]
  simp only [add_apply, smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

private theorem logSlope_rpow (hw : IsWeight X C w) (hz : z ∈ upperHalf \ X) (s : ℝ) :
    logSlope (fun z => w z ^ s) z = s * logSlope w z := by
  have h₁ := hw.pos z hz
  have h₂ := Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos h₁ s).ne'
  have h₃ := Complex.ofReal_ne_zero.2 h₁.ne'
  rw [logSlope, logSlope, ((hw.hasFDerivWithinAt hz).rpow_const (.inl h₁.ne')).fderivWithin
    (uniqueDiffOn_upperHalf z hz.1), Real.rpow_sub_one h₁.ne']
  simp only [smul_apply, smul_eq_mul]
  push_cast at *
  field_simp

/-- The two partial derivatives of the square of the norm. -/
private theorem innerSL_one_add_I (z : ℂ) :
    ((innerSL ℝ z 1 : ℝ) : ℂ) + Complex.I * (innerSL ℝ z Complex.I : ℝ) = z := by
  simpa [Complex.inner, mul_comm] using Complex.re_add_im z

private theorem logSlope_one_add_sq (hz : z ∈ upperHalf) :
    logSlope (fun z => 1 + ‖z‖ ^ 2) z = 2 * z / (1 + ‖z‖ ^ 2 : ℝ) := by
  rw [logSlope, ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add
    1).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_upperHalf z hz), inv_mul_eq_div]
  congr 1
  simp only [smul_apply, nsmul_eq_mul]
  push_cast
  linear_combination 2 * innerSL_one_add_I z

private theorem logSlope_scale (hX : X.Nonempty) (hz : z ∈ upperHalf \ X) :
    logSlope (scale X) z = (∑ b ∈ X, (z - b) * ((‖z - b‖ ^ 2) ^ 2 : ℝ)⁻¹) / density X z := by
  have h₁ (b : ℂ) (hb : b ∈ X) : HasFDerivAt (fun z => (‖z - b‖ ^ 2)⁻¹)
      ((-((‖z - b‖ ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ (z - b))) z := by
    have h := (hasStrictFDerivAt_norm_sq (z - b)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const b)
    exact (hasDerivAt_inv (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (by
      rintro rfl; exact hz.2 hb))))).comp_hasFDerivAt z h
  have hd := density_pos hX hz.2
  obtain ⟨L, hL, h₂⟩ : ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt (density X) L z ∧
      (L 1 + Complex.I * L Complex.I : ℂ) =
        -2 * ∑ b ∈ X, (z - b) * ((‖z - b‖ ^ 2) ^ 2 : ℝ)⁻¹ := by
    refine ⟨_, HasFDerivAt.fun_sum h₁, ?_⟩
    simp only [sum_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Finset.mul_sum]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    linear_combination (-((‖z - b‖ ^ 2) ^ 2 : ℂ)⁻¹ * 2) * innerSL_one_add_I (z - b)
  have h₃ : HasFDerivAt (scale X) _ z :=
    (hasDerivAt_inv (Real.sqrt_pos.2 hd).ne').comp_hasFDerivAt z (hL.sqrt hd.ne')
  rw [logSlope, h₃.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_upperHalf z hz.1), scale,
    Real.sq_sqrt hd.le]
  have h₄ := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hd).ne'
  have h₅ := Complex.ofReal_ne_zero.2 hd.ne'
  generalize (∑ b ∈ X, (z - b) * ((‖z - b‖ ^ 2) ^ 2 : ℝ)⁻¹ : ℂ) = T at h₂ ⊢
  simp only [smul_apply, smul_eq_mul]
  push_cast
  field_simp
  linear_combination (-1) * h₂

/-- The slope of the scale in terms of quotients. -/
private theorem conj_mul_logSlope_scale (hX : X.Nonempty) (hz : z ∈ upperHalf \ X) {a : ℂ}
    (ha : z ≠ a) :
    (starRingEnd ℂ) (z - a) * logSlope (scale X) z =
      (∑ b ∈ X, (‖(z - a) / (z - b)‖ ^ 2 : ℝ) * (starRingEnd ℂ) ((z - a) / (z - b))) /
        (∑ b ∈ X, ‖(z - a) / (z - b)‖ ^ 2 : ℝ) := by
  have h₁ := sub_ne_zero.2 ha
  have h₂ : (‖z - a‖ ^ 2 : ℂ) ≠ 0 := by simpa using h₁
  rw [logSlope_scale hX hz, density, mul_div_assoc', ← mul_div_mul_left _ _ h₂]
  congr 1
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have h₃ : z - b ≠ 0 := sub_ne_zero.2 (by rintro rfl; exact hz.2 hb)
    have h₄ : (starRingEnd ℂ) (z - b) ≠ 0 := (map_ne_zero _).2 h₃
    have h₅ : (‖z - b‖ ^ 2 : ℂ) = (z - b) * (starRingEnd ℂ) (z - b) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    rw [norm_div, map_div₀]
    push_cast
    rw [div_pow, h₅]
    field_simp
  · push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [norm_div]
    push_cast
    rw [div_pow, div_eq_mul_inv]

/-- The slope of the scale at an end. -/
private theorem tendsto_logSlope_scale (hX : X.Nonempty) {l : Filter ℂ} {a : ℂ} {q : ℂ → ℂ}
    (hl : ∀ᶠ z in l, z ∈ upperHalf \ X ∧ z ≠ a)
    (h : ∀ b ∈ X, Tendsto (fun z => (z - a) / (z - b)) l (𝓝 (q b)))
    (hq : ∀ b ∈ X, q b = 0 ∨ q b = 1) (hq' : ∃ b ∈ X, q b = 1) :
    Tendsto (fun z => (starRingEnd ℂ) (z - a) * logSlope (scale X) z) l (𝓝 1) := by
  have h₁ : Tendsto (fun z => ∑ b ∈ X, (‖(z - a) / (z - b)‖ ^ 2 : ℝ) *
      (starRingEnd ℂ) ((z - a) / (z - b))) l (𝓝 ((∑ b ∈ X, ‖q b‖ ^ 2 : ℝ) : ℂ)) := by
    push_cast
    refine tendsto_finsetSum _ fun b hb => ?_
    have h₂ := ((h b hb).norm.pow 2).ofReal.mul ((Complex.continuous_conj.tendsto _).comp (h b hb))
    obtain h₃ | h₃ := hq b hb <;> simpa [h₃] using h₂
  have h₂ : Tendsto (fun z => ((∑ b ∈ X, ‖(z - a) / (z - b)‖ ^ 2 : ℝ) : ℂ)) l
      (𝓝 ((∑ b ∈ X, ‖q b‖ ^ 2 : ℝ) : ℂ)) :=
    (tendsto_finsetSum _ fun b hb => (h b hb).norm.pow 2).ofReal
  obtain ⟨b, hb, hb'⟩ := hq'
  have h₃ : ((∑ b ∈ X, ‖q b‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (Finset.sum_pos' (fun _ _ => by positivity) ⟨b, hb, by simp [hb']⟩).ne'
  have h₄ := h₁.div h₂ h₃
  rw [div_self h₃] at h₄
  exact h₄.congr' (hl.mono fun z hz => (conj_mul_logSlope_scale hX hz.1 hz.2).symm)

/-- Near a marked point there are no others. -/
private theorem eventually_notMem (X : Finset ℂ) (a : ℂ) :
    ∀ᶠ z in 𝓝[upperHalf \ {a}] a, z ∈ upperHalf \ X ∧ z ≠ a := by
  have h : ∀ᶠ z in 𝓝 a, z ∉ (X.erase a : Set ℂ) :=
    (X.erase a).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h] with z hz hz'
  exact ⟨⟨hz.1, fun h => hz' (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hz.2, h⟩))⟩, hz.2⟩

private theorem eventually_notMem_top (X : Finset ℂ) :
    ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf, z ∈ upperHalf \ X ∧ z ≠ 0 := by
  have h : ∀ᶠ z in cobounded ℂ, z ∉ ((insert 0 X : Finset ℂ) : Set ℂ) :=
    isBounded_def.1 (Finset.finite_toSet _).isBounded
  filter_upwards [h.filter_mono inf_le_left, mem_inf_of_right (mem_principal_self _)] with z hz hz'
  simp only [Finset.coe_insert, mem_insert_iff, not_or] at hz
  exact ⟨⟨hz', hz.2⟩, hz.1⟩

private theorem logSlope_endWeight (hX : IsMarking X) (hz : z ∈ upperHalf \ X) (δ δ' : ℝ) :
    logSlope (endWeight X δ δ') z =
      -δ * logSlope (scale X) z + 2 * δ' * (z / (1 + ‖z‖ ^ 2 : ℝ)) := by
  obtain ⟨C, hC⟩ := exists_isWeight_one_add_sq hX
  refine (logSlope_mul ((isWeight_scale hX).rpow (-δ)) (hC.rpow δ') hz).trans ?_
  rw [logSlope_rpow (isWeight_scale hX) hz, logSlope_rpow hC hz, logSlope_one_add_sq hz.1]
  push_cast
  ring

/-- The slope of the weight at a finite puncture. -/
private theorem tendsto_logSlope_endWeight (hX : IsMarking X) {a : ℂ} (ha : a ∈ X) (δ δ' : ℝ) :
    Tendsto (fun z => (starRingEnd ℂ) (z - a) * logSlope (endWeight X δ δ') z)
      (𝓝[upperHalf \ {a}] a) (𝓝 (-δ)) := by
  have h₀ : Tendsto (fun z => z - a) (𝓝[upperHalf \ {a}] a) (𝓝 0) :=
    (Continuous.tendsto' (f := fun z => z - a) (by fun_prop) a 0 (sub_self a)).mono_left
      nhdsWithin_le_nhds
  have h₁ := tendsto_logSlope_scale hX.1 (q := fun b => if b = a then 1 else 0)
    (eventually_notMem X a) (fun b hb => ?_) (fun b _ => by by_cases h : b = a <;> simp [h])
    ⟨a, ha, by simp⟩
  · have h₂ : Tendsto (fun z : ℂ => (starRingEnd ℂ) (z - a) * (2 * δ' * (z / (1 + ‖z‖ ^ 2 : ℝ))))
        (𝓝[upperHalf \ {a}] a) (𝓝 (0 * (2 * δ' * (a / (1 + ‖a‖ ^ 2 : ℝ))))) := by
      have h₃ : ContinuousAt (fun z : ℂ => (2 * δ' * (z / (1 + ‖z‖ ^ 2 : ℝ)) : ℂ)) a :=
        continuousAt_const.mul (continuousAt_id.div (by fun_prop)
          (Complex.ofReal_ne_zero.2 (by positivity)))
      refine Tendsto.mul ?_ (h₃.tendsto.mono_left nhdsWithin_le_nhds)
      have h₄ := (Complex.continuous_conj.tendsto 0).comp h₀
      rwa [map_zero] at h₄
    have h₃ := (h₁.const_mul (-δ : ℂ)).add h₂
    rw [mul_one, zero_mul, add_zero] at h₃
    refine h₃.congr' ((eventually_notMem X a).mono fun z hz => ?_)
    simp only [logSlope_endWeight hX hz.1]
    ring
  · obtain rfl | h := eq_or_ne b a
    · rw [if_pos rfl]
      exact tendsto_const_nhds.congr' ((eventually_notMem X b).mono fun z hz =>
        (div_self (sub_ne_zero.2 hz.2)).symm)
    · rw [if_neg h, ← zero_div (a - b)]
      exact h₀.div ((Continuous.tendsto (by fun_prop) a).mono_left nhdsWithin_le_nhds)
        (sub_ne_zero.2 h.symm)

/-- The slope of the weight at infinity. -/
private theorem tendsto_logSlope_endWeight_top (hX : IsMarking X) (δ δ' : ℝ) :
    Tendsto (fun z => (starRingEnd ℂ) z * logSlope (endWeight X δ δ') z)
      (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 (2 * δ' - δ : ℝ)) := by
  have h₀ : Tendsto (fun z : ℂ => z) (cobounded ℂ ⊓ 𝓟 upperHalf) (cobounded ℂ) :=
    tendsto_id.mono_left inf_le_left
  have h₁ := tendsto_logSlope_scale hX.1 (q := fun _ => 1) (eventually_notMem_top X)
    (fun b hb => ?_) (fun b _ => .inr rfl) (hX.1.imp fun a ha => ⟨ha, rfl⟩)
  · have h₂ : Tendsto (fun z : ℂ => (1 - ((1 + ‖z‖ ^ 2)⁻¹ : ℝ) : ℂ))
        (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 (1 - (0 : ℝ))) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1
        ((tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cobounded_atTop.comp h₀)))).ofReal
    have h₃ := (h₁.const_mul (-δ : ℂ)).add (h₂.const_mul (2 * δ' : ℂ))
    rw [mul_one, Complex.ofReal_zero, sub_zero, mul_one] at h₃
    rw [show ((2 * δ' - δ : ℝ) : ℂ) = -δ + 2 * δ' by push_cast; ring]
    refine h₃.congr' ((eventually_notMem_top X).mono fun z hz => ?_)
    have h₄ : (1 + ‖z‖ ^ 2 : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (1 + ‖z‖ ^ 2 : ℝ) ≠ 0)
    have h₅ : (‖z‖ ^ 2 : ℂ) = z * (starRingEnd ℂ) z := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    simp only [logSlope_endWeight hX hz.1, sub_zero]
    push_cast
    field_simp
    rw [h₅]
    ring
  · have h₂ := (tendsto_inv₀_cobounded.comp ((tendsto_sub_const_cobounded b).comp h₀)).const_mul b
    have h₃ := h₂.const_add 1
    rw [mul_zero, add_zero] at h₃
    refine h₃.congr' ((eventually_notMem_top X).mono fun z hz => ?_)
    have h₄ : z - b ≠ 0 := sub_ne_zero.2 (by rintro rfl; exact hz.1.2 hb)
    simp only [Function.comp_apply]
    field_simp
    ring

variable {d : ℕ} {B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} {T : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}

/-- The difference of a term and that of a weight. -/
private theorem smul_sub_smul_id (c e : ℂ) (t : ℝ) (B T : (Fin d → ℂ) →L[ℝ] Fin d → ℂ) :
    c • B - T - (c * e + t) • ContinuousLinearMap.id ℝ (Fin d → ℂ) =
      c • (B - e • ContinuousLinearMap.id ℝ (Fin d → ℂ)) - (T + t • .id ℝ (Fin d → ℂ)) := by
  ext v i
  simp
  ring

/-- An end without its weight. -/
theorem _root_.ScaledHalfPlane.HasEnd.sub_weightTerm {a : ℂ} (h : HasEnd B a T) (hX : IsMarking X)
    (ha : a ∈ X) (δ δ' : ℝ) :
    HasEnd (fun z => B z - weightTerm (endWeight X δ δ') z) a
      fun θ => T θ + δ • .id ℝ (Fin d → ℂ) := by
  rw [hasEnd_iff] at h ⊢
  have h₁ := h.sub (((tendsto_logSlope_endWeight hX ha δ δ').add_const (δ : ℂ)).smul_const
    (ContinuousLinearMap.id ℝ (Fin d → ℂ)))
  rw [neg_add_cancel, zero_smul ℂ (ContinuousLinearMap.id ℝ (Fin d → ℂ)), sub_zero] at h₁
  exact h₁.congr fun z => smul_sub_smul_id _ _ _ _ _

/-- Infinity without its weight. -/
theorem _root_.ScaledHalfPlane.HasTop.sub_weightTerm (h : HasTop B T) (hX : IsMarking X)
    (δ δ' : ℝ) : HasTop (fun z => B z - weightTerm (endWeight X δ δ') z)
      fun θ => T θ + (δ - 2 * δ') • .id ℝ (Fin d → ℂ) := by
  rw [hasTop_iff] at h ⊢
  have h₁ := h.sub (((tendsto_logSlope_endWeight_top hX δ δ').add_const
    ((δ - 2 * δ' : ℝ) : ℂ)).smul_const (ContinuousLinearMap.id ℝ (Fin d → ℂ)))
  rw [← Complex.ofReal_add, sub_add_sub_cancel, sub_self, Complex.ofReal_zero,
    zero_smul ℂ (ContinuousLinearMap.id ℝ (Fin d → ℂ)), sub_zero] at h₁
  exact h₁.congr fun z => smul_sub_smul_id _ _ _ _ _

private theorem continuousOn_of_add {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {c : E}
    {A : Set ℝ} (h : ContinuousOn (fun θ => f θ + c) A) : ContinuousOn f A :=
  (h.sub (continuousOn_const (c := c))).congr fun _ _ => (add_sub_cancel_right _ _).symm

/-- **The index with a weight** is the sum of those of the ends, shifted by the exponents. -/
theorem isFredholm_index_endWeight (hX : IsMarking X) (hB : ContinuousOn B (upperHalf \ X))
    {T : ℂ → ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} {T' : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} {δ δ' : ℝ}
    (hend : ∀ a ∈ X, a.im = 0 → HasEnd B a (T a) ∧
      IsInvertibleEnd fun θ => T a θ + δ • .id ℝ (Fin d → ℂ))
    (htop : HasTop B T') (hT' : IsInvertibleEnd fun θ => T' θ + (δ - 2 * δ') • .id ℝ (Fin d → ℂ)) :
    (operator X (endWeight X δ δ') (realBoundary d) B).IsFredholm ∧
      (operator X (endWeight X δ δ') (realBoundary d) B).toLinearMap.index =
        endIndex (fun θ => T' θ + (δ - 2 * δ') • .id ℝ (Fin d → ℂ)) -
          ∑ a ∈ X with a.im = 0, endIndex fun θ => T a θ + δ • .id ℝ (Fin d → ℂ) := by
  obtain ⟨C, hw⟩ := isWeight_endWeight hX δ δ'
  have hL : HasLimits X (fun z => B z - weightTerm (endWeight X δ δ') z)
      (fun a θ => T a θ + δ • .id ℝ (Fin d → ℂ)) fun θ => T' θ + (δ - 2 * δ') • .id ℝ (Fin d → ℂ) :=
    ⟨hB.sub (continuousOn_weightTerm hw), fun a ha ha' => ⟨(hend a ha ha').2.1,
      (hend a ha ha').1.sub_weightTerm hX ha δ δ'⟩, hT'.1, htop.sub_weightTerm hX δ δ'⟩
  have hI := isFredholm_index hX hL (fun a ha ha' => (hend a ha ha').2) hT'
  have hA := isFredholm_index_of_weight hX hw (isTerm_of_ends hX hB
    (fun a ha ha' => ⟨T a, continuousOn_of_add (hend a ha ha').2.1, (hend a ha ha').1⟩)
      ⟨T', continuousOn_of_add hT'.1, htop⟩) hI.1
  exact ⟨hA.1, hA.2.trans hI.2⟩

/-- Finitely many conditions on small numbers have a common bound. -/
private theorem exists_common_bound {p : ℂ → Prop} {P : ℂ → ℝ → Prop}
    (h : ∀ a ∈ X, p a → ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) δ, P a s) {Q : ℝ → Prop}
    (hQ : ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) δ, Q s) :
    ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) δ, Q s ∧ ∀ a ∈ X, p a → P a s := by
  have hev {Q : ℝ → Prop} (h : ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) δ, Q s) : ∀ᶠ s in 𝓝[>] (0 : ℝ), Q s := by
    obtain ⟨δ, hδ, h⟩ := h
    exact mem_of_superset (Ioo_mem_nhdsGT hδ) h
  exact mem_nhdsGT_iff_exists_Ioo_subset.1 ((hev hQ).and ((Finset.eventually_all X).2 fun a ha =>
    eventually_imp_distrib_left.2 fun ha' => hev (h a ha ha')))

/-- **Slow ends.**  For small weights that let sections grow at infinity the index is the difference
of those of the ends; for weights that let them decay there it is one less. -/
theorem exists_index_endWeight (hX : IsMarking X) {B : ℂ → Vec →L[ℝ] Vec}
    (hB : ContinuousOn B (upperHalf \ X)) {T : ℂ → ℝ → Vec →L[ℝ] Vec} {n : ℂ → ℤ}
    (hend : ∀ a ∈ X, a.im = 0 → HasEnd B a (T a) ∧ IsSlowEnd (T a) (n a))
    {T' : ℝ → Vec →L[ℝ] Vec} {n' : ℤ} (htop : HasTop B T') (hslow : IsSlowEnd T' n') :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ δ' : ℝ, |2 * δ' - δ| < δ₀ → 2 * δ' ≠ δ →
      let A := operator X (endWeight X δ δ') (realBoundary 3) B
      A.IsFredholm ∧ A.toLinearMap.index =
        (if 2 * δ' < δ then n' else n' - 1) - ∑ a ∈ X with a.im = 0, n a := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_common_bound (fun a ha ha' => (hend a ha ha').2) hslow
  refine ⟨δ₀, hδ₀, fun δ hδ δ' hδ' hne => ?_⟩
  obtain ⟨hT', hn'⟩ : IsInvertibleEnd (fun θ => T' θ + (δ - 2 * δ') • .id ℝ Vec) ∧
      endIndex (fun θ => T' θ + (δ - 2 * δ') • .id ℝ Vec) = if 2 * δ' < δ then n' else n' - 1 := by
    split_ifs with hs
    · have h₁ := (h (δ - 2 * δ') ⟨by linarith, by linarith [neg_abs_le (2 * δ' - δ)]⟩).1
      exact ⟨h₁.1, h₁.2.1⟩
    · have h₁ := (h (2 * δ' - δ) ⟨sub_pos.2 (lt_of_le_of_ne (not_lt.1 hs) hne.symm),
        (le_abs_self _).trans_lt hδ'⟩).1.2.2
      simp only [← neg_sub δ, neg_smul (δ - 2 * δ') (ContinuousLinearMap.id ℝ Vec),
        sub_neg_eq_add] at h₁
      exact h₁
  have h₁ := isFredholm_index_endWeight hX hB
    (fun a ha ha' => ⟨(hend a ha ha').1, ((h δ hδ).2 a ha ha').1⟩) htop hT'
  refine ⟨h₁.1, h₁.2.trans ?_⟩
  rw [hn', Finset.sum_congr rfl fun a ha => ((h δ hδ).2 a (Finset.mem_filter.1 ha).1
    (Finset.mem_filter.1 ha).2).2.1]

end KnotContact
