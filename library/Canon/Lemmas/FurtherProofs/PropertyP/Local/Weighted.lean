/-
Weighted energy estimates for solutions of quadratic systems of Dirac type in dimension four.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Sobolev
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Kernel

/-!
# Weighted energy estimates

A function on a ball of `ℝ⁴` whose image under an operator of Dirac type is bounded, up to a small
multiple of its derivatives and a quadratic term, and whose fourth powers have a small integral,
has small energy near the centre: the energy with weight `1 / |x - c|` is bounded.

## Main results

* `FurtherProofs.PropertyP.Local.exists_weighted_energy_le`: the weighted energy estimate.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP.Local

/-- The regularised weight `|x - c| ^ (-1 / 2)`. -/
def weight (c : EuclideanSpace ℝ (Fin 4)) (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (‖x - c‖ ^ 2 + s ^ 2) ^ (-(1 / 4) : ℝ)

variable {c : EuclideanSpace ℝ (Fin 4)} {s : ℝ}

theorem norm_sq_add_pos (hs : 0 < s) (x : EuclideanSpace ℝ (Fin 4)) :
    0 < ‖x - c‖ ^ 2 + s ^ 2 := by
  positivity

theorem weight_pos (hs : 0 < s) (x : EuclideanSpace ℝ (Fin 4)) : 0 < weight c s x :=
  Real.rpow_pos_of_pos (norm_sq_add_pos hs x) _

theorem weight_pow_four (hs : 0 < s) (x : EuclideanSpace ℝ (Fin 4)) :
    weight c s x ^ 4 = (‖x - c‖ ^ 2 + s ^ 2)⁻¹ := by
  rw [weight, ← Real.rpow_natCast, ← Real.rpow_mul (norm_sq_add_pos hs x).le, ← Real.rpow_neg_one]
  norm_num

theorem contDiff_weight (hs : 0 < s) : ContDiff ℝ ∞ (weight c s) :=
  (((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const).rpow_const_of_ne
    fun x => (norm_sq_add_pos hs x).ne'

theorem gradSq_weight_le (hs : 0 < s) (x : EuclideanSpace ℝ (Fin 4)) :
    gradSq (weight c s) x ≤ 1 / 4 * (weight c s x ^ 2 / (‖x - c‖ ^ 2 + s ^ 2)) := by
  have hq := norm_sq_add_pos (c := c) hs x
  have h : ∀ i, pd i (weight c s) x =
      -(1 / 2) * (x i - c i) * (weight c s x / (‖x - c‖ ^ 2 + s ^ 2)) := fun i => by
    have h1 : HasFDerivAt (fun y => ‖y - c‖ ^ 2 + s ^ 2) _ x :=
      ((hasFDerivAt_id x).sub_const c).norm_sq.add_const (s ^ 2)
    have h2 : HasFDerivAt (weight c s) _ x := h1.rpow_const (p := -(1 / 4)) (Or.inl hq.ne')
    rw [pd, h2.fderiv, Real.rpow_sub_one hq.ne', ← weight]
    simp [EuclideanSpace.inner_single_right]
    ring
  have h2 : ∑ i, (x i - c i) ^ 2 ≤ ‖x - c‖ ^ 2 + s ^ 2 := by
    have : ∑ i, (x i - c i) ^ 2 = ‖x - c‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
    nlinarith [sq_nonneg s]
  calc gradSq (weight c s) x
      = 1 / 4 * (∑ i, (x i - c i) ^ 2) * (weight c s x / (‖x - c‖ ^ 2 + s ^ 2)) ^ 2 := by
        simp only [gradSq, h, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.sum_mul,
          ← Finset.mul_sum]
        norm_num
    _ ≤ 1 / 4 * (‖x - c‖ ^ 2 + s ^ 2) * (weight c s x / (‖x - c‖ ^ 2 + s ^ 2)) ^ 2 := by
        gcongr
    _ = _ := by
        field_simp

section Symbol

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {γ : Fin 4 → F →L[ℝ] F}

/-- The symbol at the differential of a function multiplies norms by the length of the
differential. -/
theorem norm_sum_pd_smul (hγ : IsDiracSymbol γ) (χ : EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (p : F) :
    ‖∑ i, pd i χ x • γ i p‖ ^ 2 = gradSq χ x * ‖p‖ ^ 2 := by
  have h := hγ.norm_sum_smul (WithLp.toLp 2 fun i => pd i χ x) p
  simp only at h
  rw [h, mul_pow, EuclideanSpace.norm_sq_eq, gradSq]

/-- The operator on a product with a scalar function. -/
theorem symbol_smul {χ : EuclideanSpace ℝ (Fin 4) → ℝ} {a : EuclideanSpace ℝ (Fin 4) → F}
    {x : EuclideanSpace ℝ (Fin 4)}
    (hχ : DifferentiableAt ℝ χ x) (ha : DifferentiableAt ℝ a x) :
    ∑ i, γ i (pd i (fun y => χ y • a y) x) =
      ∑ i, pd i χ x • γ i (a x) + χ x • ∑ i, γ i (pd i a x) := by
  simp only [pd_smul hχ ha, map_add, map_smul, Finset.sum_add_distrib, Finset.smul_sum]

end Symbol

section Energy

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {γ : Fin 4 → F →L[ℝ] F}
  {η : EuclideanSpace ℝ (Fin 4) → ℝ} {a : EuclideanSpace ℝ (Fin 4) → F}

/-- The image of the weighted function is bounded by Hardy's term, a cut-off term and the image
of the function. -/
theorem norm_sq_symbol_weighted_le (hγ : IsDiracSymbol γ) (hs : 0 < s)
    (hη : ContDiff ℝ ∞ η) (ha : ContDiff ℝ ∞ a) (x : EuclideanSpace ℝ (Fin 4)) :
    ‖∑ i, γ i (pd i (fun y => (weight c s y * η y) • a y) x)‖ ^ 2 ≤
      1 / 2 * (‖(weight c s x * η x) • a x‖ ^ 2 / (‖x - c‖ ^ 2 + s ^ 2)) +
        4 * (weight c s x ^ 2 * gradSq η x * ‖a x‖ ^ 2) +
        4 * (weight c s x ^ 2 * η x ^ 2 * ‖∑ i, γ i (pd i a x)‖ ^ 2) := by
  have hw : DifferentiableAt ℝ (weight c s) x := (contDiff_weight hs).differentiable (by simp) x
  have hη' : DifferentiableAt ℝ η x := hη.differentiable (by simp) x
  have hpd : ∀ i, pd i (fun y => weight c s y * η y) x =
      pd i (weight c s) x * η x + weight c s x * pd i η x := fun i => pd_smul hw hη' i
  have h1 := norm_sum_pd_smul hγ (weight c s) x (a x)
  have h2 := norm_sum_pd_smul hγ η x (a x)
  have h3 := gradSq_weight_le (c := c) hs x
  rw [symbol_smul (χ := fun y => weight c s y * η y) (hw.mul hη') (ha.differentiable (by simp) x)]
  have h4 : ∑ i, pd i (fun y => weight c s y * η y) x • γ i (a x) =
      η x • ∑ i, pd i (weight c s) x • γ i (a x) + weight c s x • ∑ i, pd i η x • γ i (a x) := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hpd, add_smul, smul_smul, smul_smul, mul_comm (η x)]
  rw [h4, add_assoc]
  set X := ∑ i, pd i (weight c s) x • γ i (a x)
  set Y := ∑ i, pd i η x • γ i (a x)
  set Z := ∑ i, γ i (pd i a x)
  have h5 : ‖η x • X + (weight c s x • Y + (weight c s x * η x) • Z)‖ ≤
      ‖η x • X‖ + (‖weight c s x • Y‖ + ‖(weight c s x * η x) • Z‖) :=
    (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
  have h6 : ‖η x • X‖ ^ 2 ≤ 1 / 4 * (‖(weight c s x * η x) • a x‖ ^ 2 /
      (‖x - c‖ ^ 2 + s ^ 2)) := by
    have h7 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ η x ^ 2 * ‖a x‖ ^ 2)
    rw [norm_smul, norm_smul, mul_pow, mul_pow, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
    calc η x ^ 2 * (gradSq (weight c s) x * ‖a x‖ ^ 2)
        = η x ^ 2 * ‖a x‖ ^ 2 * gradSq (weight c s) x := by ring
      _ ≤ _ := h7
      _ = _ := by ring
  have h7 : ‖weight c s x • Y‖ ^ 2 = weight c s x ^ 2 * gradSq η x * ‖a x‖ ^ 2 := by
    rw [norm_smul, mul_pow, h2, Real.norm_eq_abs, sq_abs, mul_assoc]
  have h8 : ‖(weight c s x * η x) • Z‖ ^ 2 = weight c s x ^ 2 * η x ^ 2 * ‖Z‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [← h7, ← h8]
  have h9 := pow_le_pow_left₀ (norm_nonneg _) h5 2
  nlinarith [sq_nonneg (‖η x • X‖ - (‖weight c s x • Y‖ + ‖(weight c s x * η x) • Z‖)),
    sq_nonneg (‖weight c s x • Y‖ - ‖(weight c s x * η x) • Z‖)]

/-- The derivatives of the function are bounded by those of the weighted function. -/
theorem weighted_gradSq_le (hs : 0 < s) (hη : ContDiff ℝ ∞ η) (ha : ContDiff ℝ ∞ a)
    (x : EuclideanSpace ℝ (Fin 4)) :
    weight c s x ^ 2 * η x ^ 2 * gradSq a x ≤
      2 * gradSq (fun y => (weight c s y * η y) • a y) x +
        ‖(weight c s x * η x) • a x‖ ^ 2 / (‖x - c‖ ^ 2 + s ^ 2) +
        4 * (weight c s x ^ 2 * gradSq η x * ‖a x‖ ^ 2) := by
  have hw : DifferentiableAt ℝ (weight c s) x := (contDiff_weight hs).differentiable (by simp) x
  have hη' : DifferentiableAt ℝ η x := hη.differentiable (by simp) x
  have hq := norm_sq_add_pos (c := c) hs x
  have hpd : ∀ i, pd i (fun y => weight c s y * η y) x =
      pd i (weight c s) x * η x + weight c s x * pd i η x := fun i => pd_smul hw hη' i
  have h1 : ∀ i, (weight c s x * η x) • pd i a x =
      pd i (fun y => (weight c s y * η y) • a y) x -
        pd i (fun y => weight c s y * η y) x • a x := fun i => by
    rw [pd_smul (χ := fun y => weight c s y * η y) (hw.mul hη') (ha.differentiable (by simp) x),
      add_sub_cancel_left]
  have h2 : ∀ i, weight c s x ^ 2 * η x ^ 2 * ‖pd i a x‖ ^ 2 ≤
      2 * ‖pd i (fun y => (weight c s y * η y) • a y) x‖ ^ 2 +
        4 * (η x ^ 2 * ‖a x‖ ^ 2 * ‖pd i (weight c s) x‖ ^ 2) +
        4 * (weight c s x ^ 2 * ‖a x‖ ^ 2 * ‖pd i η x‖ ^ 2) := fun i => by
    have h3 : weight c s x ^ 2 * η x ^ 2 * ‖pd i a x‖ ^ 2 =
        ‖(weight c s x * η x) • pd i a x‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow]
    have h4 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le (pd i (fun y => (weight c s y * η y) • a y) x)
        (pd i (fun y => weight c s y * η y) x • a x)) 2
    have h5 : ‖pd i (fun y => weight c s y * η y) x • a x‖ ^ 2 ≤
        2 * (η x ^ 2 * ‖a x‖ ^ 2 * ‖pd i (weight c s) x‖ ^ 2) +
          2 * (weight c s x ^ 2 * ‖a x‖ ^ 2 * ‖pd i η x‖ ^ 2) := by
      rw [norm_smul, mul_pow, hpd]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [mul_nonneg (sq_nonneg ‖a x‖)
        (sq_nonneg (pd i (weight c s) x * η x - weight c s x * pd i η x))]
    rw [h3, h1]
    nlinarith [sq_nonneg (‖pd i (fun y => (weight c s y * η y) • a y) x‖ -
      ‖pd i (fun y => weight c s y * η y) x • a x‖)]
  have h3 := mul_le_mul_of_nonneg_left (gradSq_weight_le (c := c) hs x)
    (by positivity : 0 ≤ 4 * (η x ^ 2 * ‖a x‖ ^ 2))
  have h4 : 4 * (η x ^ 2 * ‖a x‖ ^ 2) *
      (1 / 4 * (weight c s x ^ 2 / (‖x - c‖ ^ 2 + s ^ 2))) =
      ‖(weight c s x * η x) • a x‖ ^ 2 / (‖x - c‖ ^ 2 + s ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have h5 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h5
  rw [h4] at h3
  simp only [gradSq] at h3 ⊢
  linarith

/-- **The weighted energy estimate.**  For a function whose image under an operator of Dirac type
is bounded up to a small multiple of its derivatives, a quadratic term and an integrable function
`f`, and whose fourth powers have a small integral, the energy of the weighted function is bounded
by the cut-off terms and the weighted integral of `f`. -/
theorem exists_weighted_energy_le [FiniteDimensional ℝ F] (hγ : IsDiracSymbol γ) {K : ℝ}
    (hK : 0 ≤ K) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ (a : EuclideanSpace ℝ (Fin 4) → F)
      (η f : EuclideanSpace ℝ (Fin 4) → ℝ) (c : EuclideanSpace ℝ (Fin 4)) (s ρ Λ κ : ℝ),
      ContDiff ℝ ∞ a → ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ ball c ρ →
      Integrable f → 0 < s → 0 ≤ κ → κ ≤ ε →
      (∀ x ∈ ball c ρ,
        ‖∑ i, γ i (pd i a x)‖ ^ 2 ≤ Λ ^ 2 + ε * gradSq a x + K * ‖a x‖ ^ 4 + f x) →
      ∫ x in ball c ρ, ‖a x‖ ^ 4 ≤ κ ^ 2 →
      ∫ x, gradSq (fun y => (weight c s y * η y) • a y) x ≤
        20 * (∫ x, weight c s x ^ 2 * gradSq η x * ‖a x‖ ^ 2) +
          16 * Λ ^ 2 * (∫ x, weight c s x ^ 2 * η x ^ 2) +
          16 * ∫ x, weight c s x ^ 2 * η x ^ 2 * f x := by
  obtain ⟨S, hS, hSle⟩ := exists_integral_pow_four_le F
  refine ⟨min (1 / 96) (1 / (32 * (K * S + 1))), by positivity,
    (min_le_left _ _).trans (by norm_num), ?_⟩
  set ε := min (1 / 96) (1 / (32 * (K * S + 1))) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 96 := min_le_left _ _
  have hε2 : K * S * ε ≤ 1 / 32 := by
    have h : ε ≤ 1 / (32 * (K * S + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [hε0, h]
  intro a η f c s ρ Λ κ ha hη hηs hηB hf hs hκ0 hκ hD hκ4
  have hq := fun x => norm_sq_add_pos (c := c) hs x
  have hw := contDiff_weight (c := c) hs
  set W : EuclideanSpace ℝ (Fin 4) → F := fun y => (weight c s y * η y) • a y with hWdef
  have hW : ContDiff ℝ ∞ W := (hw.mul hη).smul ha
  have hW0 : ∀ x ∉ tsupport η, W x = 0 := fun x hx => by
    simp [hWdef, image_eq_zero_of_notMem_tsupport hx]
  have hWs : HasCompactSupport W := HasCompactSupport.intro hηs hW0
  have hη0 : ∀ x ∉ tsupport η, gradSq η x = 0 := fun x hx => by
    simp [gradSq, pd, fderiv_of_notMem_tsupport ℝ hx]
  have hWg : ∀ x ∉ tsupport η, gradSq W x = 0 := fun x hx => by
    have : x ∉ tsupport W := fun h => hx (closure_minimal (fun y hy => by
      by_contra h'
      exact hy (hW0 y h')) (isClosed_tsupport η) h)
    simp [gradSq, pd, fderiv_of_notMem_tsupport ℝ this]
  have hint : ∀ {h : EuclideanSpace ℝ (Fin 4) → ℝ}, Continuous h → (∀ x ∉ tsupport η, h x = 0) →
      Integrable h := fun {h} hc h0 =>
    hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hηs h0)
  have c1 := continuous_gradSq (hW.of_le (by simp))
  have c2 := continuous_gradSq (hη.of_le (by simp))
  have c3 := continuous_gradSq (ha.of_le (by simp))
  have cq : Continuous fun x : EuclideanSpace ℝ (Fin 4) => ‖x - c‖ ^ 2 + s ^ 2 :=
    by fun_prop
  set N := ∫ x, gradSq W x with hN
  set X := ∫ x, ‖W x‖ ^ 2 / (‖x - c‖ ^ 2 + s ^ 2) with hX
  set G := ∫ x, weight c s x ^ 2 * gradSq η x * ‖a x‖ ^ 2 with hG
  set P := ∫ x, weight c s x ^ 2 * η x ^ 2 with hP
  set T := ∫ x, weight c s x ^ 2 * η x ^ 2 * gradSq a x with hT
  set Q := ∫ x, ‖a x‖ ^ 2 * ‖W x‖ ^ 2 with hQ
  set Z := ∫ x, weight c s x ^ 2 * η x ^ 2 * f x with hZ
  have iN : Integrable (gradSq W) := hint c1 hWg
  have iX : Integrable fun x => ‖W x‖ ^ 2 / (‖x - c‖ ^ 2 + s ^ 2) :=
    hint ((hW.continuous.norm.pow 2).div cq fun x => (hq x).ne') fun x hx => by simp [hW0 x hx]
  have iG : Integrable fun x => weight c s x ^ 2 * gradSq η x * ‖a x‖ ^ 2 :=
    hint (((hw.continuous.pow 2).mul c2).mul (ha.continuous.norm.pow 2)) fun x hx => by
      simp [hη0 x hx]
  have iP : Integrable fun x => weight c s x ^ 2 * η x ^ 2 :=
    hint ((hw.continuous.pow 2).mul (hη.continuous.pow 2)) fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
  have iZ : Integrable fun x => weight c s x ^ 2 * η x ^ 2 * f x := by
    obtain ⟨B, hB⟩ := HasCompactSupport.exists_bound_of_continuous
      (f := fun x => weight c s x ^ 2 * η x ^ 2) (HasCompactSupport.intro hηs fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx])
      ((hw.continuous.pow 2).mul (hη.continuous.pow 2))
    exact hf.bdd_mul ((hw.continuous.pow 2).mul (hη.continuous.pow 2)).aestronglyMeasurable
      (ae_of_all _ hB)
  have iT : Integrable fun x => weight c s x ^ 2 * η x ^ 2 * gradSq a x :=
    hint (((hw.continuous.pow 2).mul (hη.continuous.pow 2)).mul c3) fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
  have iQ : Integrable fun x => ‖a x‖ ^ 2 * ‖W x‖ ^ 2 :=
    hint ((ha.continuous.norm.pow 2).mul (hW.continuous.norm.pow 2)) fun x hx => by
      simp [hW0 x hx]
  have hXN : X ≤ N := integral_sq_div_le (hW.of_le (by simp)) hWs c hs
  have hN0 : 0 ≤ N := integral_nonneg fun x => gradSq_nonneg _ _
  have hG0 : 0 ≤ G := integral_nonneg fun x => by
    have := gradSq_nonneg η x
    positivity
  have hTN : T ≤ 2 * N + X + 4 * G := by
    have h := integral_mono iT (((iN.const_mul 2).add iX).add (iG.const_mul 4)) fun x =>
      weighted_gradSq_le hs hη ha x
    rwa [integral_add' ((iN.const_mul 2).add iX) (iG.const_mul 4),
      integral_add' (iN.const_mul 2) iX, integral_const_mul, integral_const_mul] at h
  have hQN : Q ≤ κ * (S * N) := by
    have h1 : Q = ∫ x in ball c ρ, ‖a x‖ ^ 2 * ‖W x‖ ^ 2 :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [hW0 x fun h => hx (hηB h)]).symm
    have h2 := setIntegral_mul_le_sqrt (f := fun x => ‖a x‖ ^ 2) (g := fun x => ‖W x‖ ^ 2)
      (measurableSet_ball (x := c) (ε := ρ)) (ha.continuous.norm.pow 2).continuousOn
      (hW.continuous.norm.pow 2).continuousOn (fun x => sq_nonneg _) (fun x => sq_nonneg _)
      (integrableOn_ball ((ha.continuous.norm.pow 2).pow 2) c ρ)
      (integrableOn_ball ((hW.continuous.norm.pow 2).pow 2) c ρ)
    have h3 : ∫ x in ball c ρ, (‖W x‖ ^ 2) ^ 2 ≤ (S * N) ^ 2 := by
      refine le_trans ?_ (hSle W (hW.of_le (by simp)) hWs)
      simp only [← pow_mul]
      exact setIntegral_le_integral (hint (hW.continuous.norm.pow 4) fun x hx => by
        simp [hW0 x hx]) (ae_of_all _ fun x => by positivity)
    have h4 : ∫ x in ball c ρ, (‖a x‖ ^ 2) ^ 2 ≤ κ ^ 2 := by
      simp only [← pow_mul]
      exact hκ4
    rw [h1]
    refine h2.trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) hκ0)
    · exact (Real.sqrt_le_sqrt h4).trans_eq (Real.sqrt_sq hκ0)
    · exact (Real.sqrt_le_sqrt h3).trans_eq (Real.sqrt_sq (by positivity))
  have hNN : N ≤ 1 / 2 * X + 4 * G + 4 * (Λ ^ 2 * P + ε * T + K * Q + Z) := by
    have h1 := integral_norm_sq_symbol hγ (hW.of_le (WithTop.coe_le_coe.2 le_top)) hWs
    have iD : Integrable fun x => ‖∑ i, γ i (pd i W x)‖ ^ 2 := by
      refine hint (Continuous.pow (Continuous.norm (continuous_finsetSum _ fun i _ =>
        (γ i).continuous.comp (continuous_pd (hW.of_le (by simp)) i))) 2) fun x hx => ?_
      have h := hWg x hx
      have h' : ∀ i, pd i W x = 0 := fun i => by
        simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h i
          (Finset.mem_univ i)
      simp [h']
    have h2 := integral_mono iD (((iX.const_mul (1 / 2)).add (iG.const_mul 4)).add
      (((((iP.const_mul (Λ ^ 2)).add (iT.const_mul ε)).add (iQ.const_mul K)).add iZ).const_mul 4))
      fun x => by
        refine (norm_sq_symbol_weighted_le hγ hs hη ha x).trans ?_
        simp only [Pi.add_apply]
        gcongr
        by_cases hx : x ∈ ball c ρ
        · calc weight c s x ^ 2 * η x ^ 2 * ‖∑ i, γ i (pd i a x)‖ ^ 2
              ≤ weight c s x ^ 2 * η x ^ 2 *
                (Λ ^ 2 + ε * gradSq a x + K * ‖a x‖ ^ 4 + f x) := by
                gcongr
                exact hD x hx
            _ = Λ ^ 2 * (weight c s x ^ 2 * η x ^ 2) +
                ε * (weight c s x ^ 2 * η x ^ 2 * gradSq a x) +
                K * (‖a x‖ ^ 2 * ‖W x‖ ^ 2) + weight c s x ^ 2 * η x ^ 2 * f x := by
                rw [hWdef]
                simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
                ring
        · have h3 : η x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hηB h)
          rw [h3]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
            zero_add]
          positivity
    rw [h1] at h2
    rwa [integral_add' ((iX.const_mul (1 / 2)).add (iG.const_mul 4))
        (((((iP.const_mul (Λ ^ 2)).add (iT.const_mul ε)).add (iQ.const_mul K)).add iZ).const_mul 4),
      integral_add' (iX.const_mul (1 / 2)) (iG.const_mul 4), integral_const_mul,
      integral_const_mul, integral_const_mul,
      integral_add' (((iP.const_mul (Λ ^ 2)).add (iT.const_mul ε)).add (iQ.const_mul K)) iZ,
      integral_add' ((iP.const_mul (Λ ^ 2)).add (iT.const_mul ε)) (iQ.const_mul K),
      integral_add' (iP.const_mul (Λ ^ 2)) (iT.const_mul ε), integral_const_mul,
      integral_const_mul, integral_const_mul] at h2
  have h1 : ε * T ≤ 1 / 96 * (3 * N + 4 * G) := by
    have h3 : ε * T ≤ ε * (3 * N + 4 * G) := by
      gcongr
      linarith
    exact h3.trans (by gcongr)
  have h2 : K * Q ≤ 1 / 32 * N := by
    calc K * Q ≤ K * (κ * (S * N)) := by gcongr
      _ = K * S * κ * N := by ring
      _ ≤ K * S * ε * N := by gcongr
      _ ≤ 1 / 32 * N := by gcongr
  linarith

end Energy

end FurtherProofs.PropertyP.Local
