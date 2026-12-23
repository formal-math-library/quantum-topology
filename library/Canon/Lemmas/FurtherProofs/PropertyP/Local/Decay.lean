/-
Decay of the energy of solutions of quadratic systems of Dirac type on small balls.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Weighted

/-!
# Energy decay

For a function on a ball of radius `ρ` in `ℝ⁴` whose image under an operator of Dirac type is
bounded, up to a small multiple of its derivatives and a quadratic term, and whose fourth powers
have a small integral, the energy on the concentric balls of radius `s` is at most a multiple of
`s`, and the square mean a multiple of `s ^ 3`.

## Main results

* `FurtherProofs.PropertyP.Local.exists_energy_decay`
-/

open MeasureTheory Metric Set
open scoped ContDiff

noncomputable section

namespace FurtherProofs.PropertyP.Local

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {γ : Fin 4 → F →L[ℝ] F}
  {c : EuclideanSpace ℝ (Fin 4)} {s : ℝ}

theorem weight_sq_le_add (hs : 0 < s) (x : EuclideanSpace ℝ (Fin 4)) {ρ : ℝ} (hρ : 0 < ρ) :
    weight c s x ^ 2 ≤ (ρ * (‖x - c‖ ^ 2 + s ^ 2)⁻¹ + ρ⁻¹) / 2 := by
  rw [← weight_pow_four hs]
  have h : ρ * weight c s x ^ 4 + ρ⁻¹ - 2 * weight c s x ^ 2 =
      ρ⁻¹ * (ρ * weight c s x ^ 2 - 1) ^ 2 := by
    field_simp
    ring
  have h' : 0 ≤ ρ⁻¹ * (ρ * weight c s x ^ 2 - 1) ^ 2 := by positivity
  linarith

/-- The weight is large near the point. -/
theorem inv_le_weight_sq (hs : 0 < s) {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ ball c s) :
    1 / (2 * s) ≤ weight c s x ^ 2 := by
  have h := weight_pow_four (c := c) hs x
  have h1 : ‖x - c‖ ^ 2 + s ^ 2 ≤ (2 * s) ^ 2 := by
    have := mem_ball_iff_norm.1 hx
    nlinarith [norm_nonneg (x - c)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← pow_mul, h, div_pow, one_pow, one_div]
  exact inv_anti₀ (norm_sq_add_pos hs x) h1

/-- The weight is small away from the point. -/
theorem weight_sq_le_inv (hs : 0 < s) {x : EuclideanSpace ℝ (Fin 4)} {ρ : ℝ} (hρ : 0 < ρ)
    (hx : x ∉ ball c ρ) : weight c s x ^ 2 ≤ 1 / ρ := by
  have h := weight_pow_four (c := c) hs x
  have h1 : ρ ^ 2 ≤ ‖x - c‖ ^ 2 + s ^ 2 := by
    have := not_lt.1 fun h => hx (mem_ball_iff_norm.2 h)
    nlinarith [norm_nonneg (x - c)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← pow_mul, h, div_pow, one_pow, one_div]
  exact inv_anti₀ (by positivity) h1

/-- The weight is bounded. -/
theorem weight_sq_le (hs : 0 < s) (x : EuclideanSpace ℝ (Fin 4)) : weight c s x ^ 2 ≤ s⁻¹ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← pow_mul, weight_pow_four hs, inv_pow]
  exact inv_anti₀ (by positivity) (le_add_of_nonneg_left (sq_nonneg _))

/-- The energy decay for functions that are smooth everywhere. -/
private theorem exists_energy_decay_aux [FiniteDimensional ℝ F] (hγ : IsDiracSymbol γ) {K : ℝ}
    (hK : 0 ≤ K) : ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (a : EuclideanSpace ℝ (Fin 4) → F)
      (f : EuclideanSpace ℝ (Fin 4) → ℝ) (c : EuclideanSpace ℝ (Fin 4)) (ρ Λ κ : ℝ),
      ContDiff ℝ ∞ a → 0 < ρ → Integrable f → 0 ≤ f → 0 ≤ κ → κ ≤ ε →
      (∀ x ∈ ball c ρ,
        ‖∑ i, γ i (pd i a x)‖ ^ 2 ≤ Λ ^ 2 + ε * gradSq a x + K * ‖a x‖ ^ 4 + f x) →
      ∫ x in ball c ρ, ‖a x‖ ^ 4 ≤ κ ^ 2 → ∀ s, 0 < s → s ≤ ρ / 2 →
      ∫ x in ball c s, ‖a x‖ ^ 2 ≤ C * s ^ 3 * (κ / ρ + Λ ^ 2 * ρ ^ 3 + s⁻¹ * ∫ x, f x) ∧
        ∫ x in ball c s, gradSq a x ≤
          C * s * (κ / ρ + Λ ^ 2 * ρ ^ 3 + s⁻¹ * ∫ x, f x) := by
  obtain ⟨M, hM, hcut⟩ := exists_cutoff (one_half_pos (α := ℝ)) one_half_lt_one
  obtain ⟨ε, hε, -, hen⟩ := exists_weighted_energy_le hγ hK
  set V := volume.real (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  refine ⟨ε, 8 * (40 * M * √V + 8 * (M + 1) * V + 16), hε, by positivity, ?_⟩
  intro a f c ρ Λ κ ha hρ hf hf0 hκ0 hκ hD hκ4 s hs hsρ
  obtain ⟨η, hη, hηs, hη01, hη1, hηB, hηM⟩ := hcut c ρ hρ
  rw [one_div_mul_eq_div] at hη1
  have key := hen a η f c s ρ Λ κ ha hη hηs hηB hf hs hκ0 hκ hD hκ4
  set W : EuclideanSpace ℝ (Fin 4) → F := fun y => (weight c s y * η y) • a y with hWdef
  set N := ∫ x, gradSq W x
  have hw := contDiff_weight (c := c) hs
  have hηg : ∀ x ∈ ball c (ρ / 2), gradSq η x = 0 := fun x hx => by
    have h : η =ᶠ[nhds x] fun _ => 1 := Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hη1
    simp [gradSq, pd, h.fderiv_eq]
  have hηB' : ∀ x ∉ ball c ρ, gradSq η x = 0 := fun x hx =>
    gradSq_eq_zero_of_notMem fun h => hx (hηB h)
  have hG : ∫ x, weight c s x ^ 2 * gradSq η x * ‖a x‖ ^ 2 ≤ 2 * M * √V * (κ / ρ) := by
    have h1 : ∫ x in ball c ρ, ‖a x‖ ^ 2 ≤ κ * (ρ ^ 2 * √V) := by
      have h := setIntegral_mul_le_sqrt (f := fun x => ‖a x‖ ^ 2) (g := fun _ => 1)
        (measurableSet_ball (x := c) (ε := ρ)) (ha.continuous.norm.pow 2).continuousOn
        continuousOn_const (fun x => sq_nonneg _) (fun _ => zero_le_one)
        (integrableOn_ball ((ha.continuous.norm.pow 2).pow 2) c ρ)
        (integrableOn_ball continuous_const c ρ)
      simp only [mul_one, one_pow, ← pow_mul, setIntegral_const, smul_eq_mul] at h
      refine h.trans (mul_le_mul ?_ (le_of_eq ?_) (Real.sqrt_nonneg _) hκ0)
      · exact (Real.sqrt_le_sqrt hκ4).trans_eq (Real.sqrt_sq hκ0)
      · rw [volume_real_ball c hρ.le, Real.sqrt_mul (by positivity),
          show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hηB' x hx]; ring]
    calc ∫ x in ball c ρ, weight c s x ^ 2 * gradSq η x * ‖a x‖ ^ 2
        ≤ ∫ x in ball c ρ, 2 * M / ρ ^ 3 * ‖a x‖ ^ 2 := by
          refine setIntegral_mono (integrableOn_ball (((hw.continuous.pow 2).mul
            (continuous_gradSq (hη.of_le (by simp)))).mul (ha.continuous.norm.pow 2)) c ρ)
            (integrableOn_ball (continuous_const.mul (ha.continuous.norm.pow 2)) c ρ) fun x => ?_
          dsimp only
          gcongr
          by_cases hx : x ∈ ball c (ρ / 2)
          · rw [hηg x hx, mul_zero]
            positivity
          · calc weight c s x ^ 2 * gradSq η x ≤ 1 / (ρ / 2) * (M / ρ ^ 2) :=
                  mul_le_mul (weight_sq_le_inv hs (by positivity) hx) (hηM x) (gradSq_nonneg _ _)
                    (by positivity)
              _ = 2 * M / ρ ^ 3 := by
                field_simp
      _ ≤ 2 * M / ρ ^ 3 * (κ * (ρ ^ 2 * √V)) := by
          rw [integral_const_mul]
          gcongr
      _ = 2 * M * √V * (κ / ρ) := by
          field_simp
  have hbd : ∀ (f : EuclideanSpace ℝ (Fin 4) → ℝ) (B : ℝ), Continuous f → (∀ x, f x ≤ B) →
      (∀ x ∉ ball c ρ, f x = 0) → ∫ x, f x ≤ B * (ρ ^ 4 * V) := fun f B hf hB h0 => by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
    refine (setIntegral_mono (integrableOn_ball hf c ρ) (integrableOn_ball continuous_const c ρ)
      hB).trans_eq ?_
    rw [setIntegral_const, volume_real_ball c hρ.le, smul_eq_mul, mul_comm]
  have hP : ∫ x, weight c s x ^ 2 * η x ^ 2 ≤ (M + 1) * V / 2 * ρ ^ 3 := by
    have i1 : Integrable fun x => ‖η x‖ ^ 2 / (‖x - c‖ ^ 2 + s ^ 2) :=
      Continuous.integrable_of_hasCompactSupport ((hη.continuous.norm.pow 2).div (by fun_prop)
        fun x => (norm_sq_add_pos hs x).ne') (HasCompactSupport.intro hηs fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport hx])
    have i2 : Integrable fun x => η x ^ 2 :=
      (hη.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.intro hηs
        fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
    have h1 := integral_sq_div_le (hη.of_le (by simp)) hηs c hs
    have h2 := hbd (gradSq η) _ (continuous_gradSq (hη.of_le (by simp))) hηM hηB'
    have h3 := hbd (fun x => η x ^ 2) 1 (hη.continuous.pow 2)
      (fun x => pow_le_one₀ (hη01 x).1 (hη01 x).2) fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport fun h => hx (hηB h)]
    calc ∫ x, weight c s x ^ 2 * η x ^ 2
        ≤ ∫ x, (ρ / 2 * (‖η x‖ ^ 2 / (‖x - c‖ ^ 2 + s ^ 2)) + ρ⁻¹ / 2 * η x ^ 2) := by
          refine integral_mono (((hw.continuous.pow 2).mul
            (hη.continuous.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.intro hηs
              fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]))
            ((i1.const_mul _).add (i2.const_mul _)) fun x => ?_
          have h := mul_le_mul_of_nonneg_right (weight_sq_le_add (c := c) hs x hρ)
            (sq_nonneg (η x))
          refine h.trans_eq ?_
          rw [Real.norm_eq_abs, sq_abs]
          ring
      _ = ρ / 2 * (∫ x, ‖η x‖ ^ 2 / (‖x - c‖ ^ 2 + s ^ 2)) + ρ⁻¹ / 2 * ∫ x, η x ^ 2 := by
          rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
            integral_const_mul]
      _ ≤ ρ / 2 * (M / ρ ^ 2 * (ρ ^ 4 * V)) + ρ⁻¹ / 2 * (1 * (ρ ^ 4 * V)) := by
          gcongr
          exact h1.trans h2
      _ = (M + 1) * V / 2 * ρ ^ 3 := by
          field_simp
  have hZ : ∫ x, weight c s x ^ 2 * η x ^ 2 * f x ≤ s⁻¹ * ∫ x, f x := by
    have h1 : ∀ x, weight c s x ^ 2 * η x ^ 2 ≤ s⁻¹ := fun x =>
      (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (hη01 x).1 (hη01 x).2)).trans
        (weight_sq_le hs x)
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (by positivity) (hf0 x))
      (hf.const_mul _) (ae_of_all _ fun x => mul_le_mul_of_nonneg_right (h1 x) (hf0 x))
  have hf1 : 0 ≤ s⁻¹ * ∫ x, f x := mul_nonneg (by positivity) (integral_nonneg hf0)
  have hN : N ≤ (40 * M * √V + 8 * (M + 1) * V + 16) *
      (κ / ρ + Λ ^ 2 * ρ ^ 3 + s⁻¹ * ∫ x, f x) := by
    have h1 : 0 ≤ (8 * (M + 1) * V + 16) * (κ / ρ) := by positivity
    have h2 : 0 ≤ (40 * M * √V + 16) * (Λ ^ 2 * ρ ^ 3) := by positivity
    have h3 := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ 16 * Λ ^ 2)
    have h4 : 0 ≤ (40 * M * √V + 8 * (M + 1) * V) * (s⁻¹ * ∫ x, f x) := by positivity
    linarith
  have hW : ContDiff ℝ ∞ W := (hw.mul hη).smul ha
  have hW0 : ∀ x ∉ tsupport η, W x = 0 := fun x hx => by
    simp [hWdef, image_eq_zero_of_notMem_tsupport hx]
  have hWs : HasCompactSupport W := HasCompactSupport.intro hηs hW0
  have hX := integral_sq_div_le (hW.of_le (by simp)) hWs c hs
  have iX : Integrable fun x => ‖W x‖ ^ 2 / (‖x - c‖ ^ 2 + s ^ 2) :=
    Continuous.integrable_of_hasCompactSupport ((hW.continuous.norm.pow 2).div (by fun_prop)
      fun x => (norm_sq_add_pos hs x).ne') (HasCompactSupport.intro hηs fun x hx => by
        simp [hW0 x hx])
  have iN : Integrable (gradSq W) :=
    (continuous_gradSq (hW.of_le (by simp))).integrable_of_hasCompactSupport
      (hasCompactSupport_gradSq hWs)
  have hsub : ball c s ⊆ ball c (ρ / 2) := ball_subset_ball hsρ
  have hN0 : 0 ≤ N := integral_nonneg fun x => gradSq_nonneg _ _
  have hX' : ∫ x in ball c s, ‖W x‖ ^ 2 / (‖x - c‖ ^ 2 + s ^ 2) ≤ N :=
    (setIntegral_le_integral iX (ae_of_all _ fun x => by positivity)).trans hX
  have hN' : ∫ x in ball c s, gradSq W x ≤ N :=
    setIntegral_le_integral iN (ae_of_all _ fun x => gradSq_nonneg _ _)
  constructor
  · calc ∫ x in ball c s, ‖a x‖ ^ 2
        ≤ ∫ x in ball c s, 8 * s ^ 3 * (‖W x‖ ^ 2 / (‖x - c‖ ^ 2 + s ^ 2)) := by
          refine setIntegral_mono_on (integrableOn_ball (ha.continuous.norm.pow 2) c s)
            (iX.integrableOn.const_mul _) measurableSet_ball fun x hx => ?_
          have h1 := pow_le_pow_left₀ (by positivity) (inv_le_weight_sq hs hx) 3
          have h2 : W x = (weight c s x * η x) • a x := rfl
          rw [h2, div_eq_mul_inv, ← weight_pow_four hs, hη1 x (hsub hx), mul_one, norm_smul,
            mul_pow, Real.norm_eq_abs, sq_abs]
          calc ‖a x‖ ^ 2 = 8 * s ^ 3 * ((1 / (2 * s)) ^ 3 * ‖a x‖ ^ 2) := by
                field_simp
                norm_num
            _ ≤ 8 * s ^ 3 * ((weight c s x ^ 2) ^ 3 * ‖a x‖ ^ 2) := by gcongr
            _ = _ := by ring
      _ ≤ 8 * s ^ 3 * N := by
          rw [integral_const_mul]
          gcongr
      _ ≤ 8 * s ^ 3 * ((40 * M * √V + 8 * (M + 1) * V + 16) *
          (κ / ρ + Λ ^ 2 * ρ ^ 3 + s⁻¹ * ∫ x, f x)) := by gcongr
      _ = _ := by ring
  · calc ∫ x in ball c s, gradSq a x
        ≤ ∫ x in ball c s, 2 * s * (2 * gradSq W x + ‖W x‖ ^ 2 / (‖x - c‖ ^ 2 + s ^ 2)) := by
          refine setIntegral_mono_on (integrableOn_ball (continuous_gradSq (ha.of_le (by simp)))
            c s) (((iN.integrableOn.const_mul _).add iX.integrableOn).const_mul _)
            measurableSet_ball fun x hx => ?_
          have h1 := weighted_gradSq_le (c := c) hs hη ha x
          rw [hηg x (hsub hx), hη1 x (hsub hx)] at h1
          have h2 := mul_le_mul_of_nonneg_right (inv_le_weight_sq hs hx) (gradSq_nonneg a x)
          calc gradSq a x = 2 * s * (1 / (2 * s) * gradSq a x) := by
                field_simp
            _ ≤ 2 * s * (weight c s x ^ 2 * gradSq a x) := by gcongr
            _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have h3 : W x = (weight c s x * η x) • a x := rfl
              rw [h3, hη1 x (hsub hx)]
              linarith
      _ ≤ 2 * s * (2 * N + N) := by
          rw [integral_const_mul, integral_add (iN.integrableOn.const_mul _) iX.integrableOn,
            integral_const_mul]
          gcongr
      _ ≤ 8 * s * N := by nlinarith
      _ ≤ 8 * s * ((40 * M * √V + 8 * (M + 1) * V + 16) *
          (κ / ρ + Λ ^ 2 * ρ ^ 3 + s⁻¹ * ∫ x, f x)) := by gcongr
      _ = _ := by ring

/-- **Energy decay**: a function on a ball whose image under an operator of Dirac type is bounded,
up to a small multiple of its derivatives, a quadratic term and an integrable function `f`, and
whose fourth powers have a small integral, has little energy on small concentric balls, up to the
integral of `f`. -/
theorem exists_energy_decay [FiniteDimensional ℝ F] (hγ : IsDiracSymbol γ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (a : EuclideanSpace ℝ (Fin 4) → F)
      (f : EuclideanSpace ℝ (Fin 4) → ℝ) (c : EuclideanSpace ℝ (Fin 4)) (ρ Λ κ : ℝ),
      ContDiffOn ℝ ∞ a (ball c ρ) → 0 < ρ → IntegrableOn (fun x => ‖a x‖ ^ 4) (ball c ρ) →
      IntegrableOn f (ball c ρ) → (∀ x ∈ ball c ρ, 0 ≤ f x) → 0 ≤ κ → κ ≤ ε →
      (∀ x ∈ ball c ρ,
        ‖∑ i, γ i (pd i a x)‖ ^ 2 ≤ Λ ^ 2 + ε * gradSq a x + K * ‖a x‖ ^ 4 + f x) →
      ∫ x in ball c ρ, ‖a x‖ ^ 4 ≤ κ ^ 2 → ∀ s, 0 < s → s ≤ ρ / 4 →
      ∫ x in ball c s, ‖a x‖ ^ 2 ≤
          C * s ^ 3 * (κ / ρ + Λ ^ 2 * ρ ^ 3 + s⁻¹ * ∫ x in ball c ρ, f x) ∧
        ∫ x in ball c s, gradSq a x ≤
          C * s * (κ / ρ + Λ ^ 2 * ρ ^ 3 + s⁻¹ * ∫ x in ball c ρ, f x) := by
  obtain ⟨M, -, hcut⟩ := exists_cutoff (one_half_pos (α := ℝ)) one_half_lt_one
  obtain ⟨ε, C, hε, hC, h⟩ := exists_energy_decay_aux hγ hK
  refine ⟨ε, 2 * C, hε, by positivity, ?_⟩
  intro a f c ρ Λ κ ha hρ hi hf hf0 hκ0 hκ hD hκ4 s hs hsρ
  obtain ⟨χ, hχ, -, -, hχ1, hχB, -⟩ := hcut c ρ hρ
  rw [one_div_mul_eq_div] at hχ1
  have hb : ContDiff ℝ ∞ fun x => χ x • a x :=
    contDiff_smul_of_tsupport_subset isOpen_ball hχ hχB ha
  have he : ∀ x ∈ ball c (ρ / 2), (fun x => χ x • a x) =ᶠ[nhds x] a := fun x hx => by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [hχ1 y hy, one_smul]
  have hpd : ∀ x ∈ ball c (ρ / 2), ∀ i, pd i (fun x => χ x • a x) x = pd i a x := fun x hx i => by
    rw [pd, (he x hx).fderiv_eq, pd]
  have hg : ∀ x ∈ ball c (ρ / 2), gradSq (fun x => χ x • a x) x = gradSq a x := fun x hx => by
    simp only [gradSq, hpd x hx]
  have hsub : ball c s ⊆ ball c (ρ / 2) := ball_subset_ball (by linarith)
  have hsub' : ball c (ρ / 2) ⊆ ball c ρ := ball_subset_ball (by linarith)
  have key := h _ ((ball c ρ).indicator f) c (ρ / 2) Λ κ hb (by positivity)
    ((integrable_indicator_iff measurableSet_ball).2 hf) (indicator_nonneg hf0) hκ0 hκ
    (fun x hx => by
      simp only [hpd x hx, hg x hx, hχ1 x hx, one_smul, indicator_of_mem (hsub' hx)]
      exact hD x (hsub' hx))
    (by
      rw [setIntegral_congr_fun measurableSet_ball fun x hx => by
        simp only [hχ1 x hx, one_smul]; rfl]
      exact (setIntegral_mono_set hi (ae_of_all _ fun x => by positivity)
        hsub'.eventuallyLE).trans hκ4) s hs (by linarith)
  rw [setIntegral_congr_fun measurableSet_ball fun x hx => by
      simp only [hχ1 x (hsub hx), one_smul]; rfl,
    setIntegral_congr_fun measurableSet_ball fun x hx => hg x (hsub hx),
    integral_indicator measurableSet_ball] at key
  set Z := s⁻¹ * ∫ x in ball c ρ, f x
  have hZ : 0 ≤ Z := mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_ball hf0)
  have h1 : κ / (ρ / 2) + Λ ^ 2 * (ρ / 2) ^ 3 + Z ≤ 2 * (κ / ρ + Λ ^ 2 * ρ ^ 3 + Z) := by
    have h2 : 0 ≤ Λ ^ 2 * ρ ^ 3 := by positivity
    have h3 : κ / (ρ / 2) = 2 * (κ / ρ) := by
      field_simp
    rw [h3]
    linarith
  refine ⟨key.1.trans ?_, key.2.trans ?_⟩
  · calc _ ≤ C * s ^ 3 * (2 * (κ / ρ + Λ ^ 2 * ρ ^ 3 + Z)) := by gcongr
      _ = _ := by ring
  · calc _ ≤ C * s * (2 * (κ / ρ + Λ ^ 2 * ρ ^ 3 + Z)) := by gcongr
      _ = _ := by ring

end FurtherProofs.PropertyP.Local
