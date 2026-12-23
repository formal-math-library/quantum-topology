/-
The fixed point which gives the local slice of Coulomb gauge fixing.
-/
import Canon.Lemmas.Gauge.Uhlenbeck.Linearised
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The local slice in the Wiener algebras

Near a Coulomb form `a` the equation `d⋆ (exp ξ · b) = 0` has a small solution `ξ` of weight one,
found as a fixed point of a contraction built from the inverse of the linearised operator.  The
radius depends on the norm of `a` only.

## Main results

* `Gauge.Uhlenbeck.Wiener.transform`: the transform of a form by `exp ξ`.
* `Gauge.Uhlenbeck.Wiener.exists_transform_invDiv_eq_zero`: the local slice.
-/

open scoped NNReal

noncomputable section

namespace Gauge.Uhlenbeck.Wiener

variable {𝔹 : Type*} [CStarAlgebra 𝔹]

/-- The operator `b ↦ exp (-η) b exp η`. -/
def conjExp (η : Wiener 𝔹 0) : Wiener 𝔹 0 →L[ℂ] Wiener 𝔹 0 :=
  (ContinuousLinearMap.mul ℂ (Wiener 𝔹 0) (NormedSpace.exp (-η))).comp
    ((ContinuousLinearMap.mul ℂ (Wiener 𝔹 0)).flip (NormedSpace.exp η))

/-- The logarithmic derivative `exp (-ξ) ∂ᵢ exp ξ`. -/
def logDeriv (i : Fin 4) (ξ : Wiener 𝔹 1) : Wiener 𝔹 0 :=
  NormedSpace.exp (-incl ξ) * deriv i (NormedSpace.exp ξ)

/-- The transform of the form `b` by the gauge transformation `exp ξ`. -/
def transform (b : Fin 4 → Wiener 𝔹 0) (ξ : Wiener 𝔹 1) (i : Fin 4) : Wiener 𝔹 0 :=
  conjExp (incl ξ) (b i) + logDeriv i ξ

theorem conjExp_apply (η b : Wiener 𝔹 0) :
    conjExp η b = NormedSpace.exp (-η) * (b * NormedSpace.exp η) := by
  simp [conjExp]

/-- The derivative of one vanishes. -/
theorem deriv_one {s : ℕ} (i : Fin 4) : deriv i (1 : Wiener 𝔹 (s + 1)) = 0 := by
  ext n
  simp [coef_one, oneCoef, derivSymbol]
  intro h
  simp [h]

/-- At `ξ = 0` the transform is the form itself. -/
theorem transform_zero (b : Fin 4 → Wiener 𝔹 0) : transform b 0 = b := by
  funext i
  simp [transform, conjExp_apply, logDeriv, deriv_one]

/-- The inclusion does not increase the norm. -/
theorem norm_incl_le {s : ℕ} (f : Wiener 𝔹 (s + 1)) : ‖incl f‖ ≤ ‖f‖ := by
  refine norm_le_of_mass_le (norm_nonneg f) ?_
  rw [ofReal_norm, enorm_eq_mass, coef_incl]
  refine ENNReal.tsum_le_tsum fun n => mul_le_mul' ?_ le_rfl
  exact_mod_cast zpow_le_zpow_right₀ (one_le_wt n) (by omega : (s : ℤ) ≤ ((s + 1 : ℕ) : ℤ))

/-- The value of the transform at a point. -/
theorem eval_transform (b : Fin 4 → Wiener 𝔹 0) (ξ : Wiener 𝔹 1) (i : Fin 4) (x : Fin 4 → ℝ) :
    eval x (transform b ξ i) =
      NormedSpace.exp (-eval x ξ) * eval x (b i) * NormedSpace.exp (eval x ξ) +
        NormedSpace.exp (-eval x ξ) * eval x (deriv i (NormedSpace.exp ξ)) := by
  simp only [transform, conjExp_apply, logDeriv, map_add, eval_mul, eval_exp, map_neg, eval_incl,
    mul_assoc]

/-- The transform of a form with values in the Lie algebra has values in it. -/
theorem eval_transform_mem {G : Submonoid 𝔹} {𝔤 : Submodule ℝ 𝔹} (hG : GaugeGroup G 𝔤)
    {b : Fin 4 → Wiener 𝔹 0} (hb : ∀ i x, eval x (b i) ∈ 𝔤) {ξ : Wiener 𝔹 1}
    (hξ : ∀ x, eval x ξ ∈ 𝔤) (i : Fin 4) (x : Fin 4 → ℝ) :
    eval x (transform b ξ i) ∈ 𝔤 := by
  have hstar : star (NormedSpace.exp (eval x ξ)) = NormedSpace.exp (-eval x ξ) := by
    rw [NormedSpace.star_exp, hG.star_eq_neg _ (hξ x)]
  rw [eval_transform]
  refine 𝔤.add_mem ?_ ?_
  · rw [← hstar]
    exact hG.conj_mem _ (hG.exp_mem (hξ x)) _ (hb i x)
  · have hu : ∀ t : ℝ, eval (x + t • (Pi.single i 1 : Fin 4 → ℝ)) (NormedSpace.exp ξ) ∈ G :=
      fun t => by
        rw [eval_exp]
        exact hG.exp_mem (hξ _)
    have h := hG.logDeriv_mem _ 0 _ hu (hasDerivAt_eval_line i (NormedSpace.exp ξ) x)
    simp only [zero_smul, add_zero, eval_exp, hstar] at h
    exact h

/-- The exponential of a negative has derivative minus the identity at zero. -/
theorem hasStrictFDerivAt_exp_neg_zero {s : ℕ} :
    HasStrictFDerivAt (fun η : Wiener 𝔹 s => NormedSpace.exp (-η))
      (-(1 : Wiener 𝔹 s →L[ℂ] Wiener 𝔹 s)) 0 := by
  have h : HasStrictFDerivAt (NormedSpace.exp : Wiener 𝔹 s → Wiener 𝔹 s)
      (1 : Wiener 𝔹 s →L[ℂ] Wiener 𝔹 s) (-(0 : Wiener 𝔹 s)) := by
    rw [neg_zero]; exact hasStrictFDerivAt_exp_zero
  have h2 := h.comp (0 : Wiener 𝔹 s) ((ContinuousLinearMap.id ℂ (Wiener 𝔹 s)).hasStrictFDerivAt.neg)
  refine h2.congr_fderiv ?_
  ext η
  simp

/-- The first order expansion of the conjugation at zero. -/
theorem exists_conjExp_sub_le {c : ℝ} (hc : 0 < c) :
    ∃ r > 0, ∀ η ζ : Wiener 𝔹 0, ‖η‖ ≤ r → ‖ζ‖ ≤ r → ∀ b : Wiener 𝔹 0,
      ‖conjExp η b - conjExp ζ b - (b * (η - ζ) - (η - ζ) * b)‖ ≤ c * ‖η - ζ‖ * ‖b‖ := by
  set μ := ContinuousLinearMap.mul ℂ (Wiener 𝔹 0)
  have h1 := μ.hasStrictFDerivAt.comp (0 : Wiener 𝔹 0) hasStrictFDerivAt_exp_neg_zero
  have h2 := μ.flip.hasStrictFDerivAt.comp (0 : Wiener 𝔹 0) (hasStrictFDerivAt_exp_zero (𝕂 := ℂ))
  have h := (h1.clm_comp h2).isLittleO.def hc
  rw [Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε / 2, by positivity, fun η ζ hη hζ b => ?_⟩
  have hd : dist (η, ζ) ((0 : Wiener 𝔹 0), (0 : Wiener 𝔹 0)) < ε := by
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
    exact max_lt (by linarith) (by linarith)
  have hb := h hd
  refine le_trans ?_ ((ContinuousLinearMap.le_opNorm _ b).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg b)))
  refine le_of_eq (congrArg _ ?_)
  simp [conjExp, μ, NormedSpace.exp_zero]
  noncomm_ring

/-- The first order expansion of the logarithmic derivative at zero. -/
theorem exists_logDeriv_sub_le {c : ℝ} (hc : 0 < c) :
    ∃ r > 0, ∀ ξ ζ : Wiener 𝔹 1, ‖ξ‖ ≤ r → ‖ζ‖ ≤ r → ∀ i,
      ‖logDeriv i ξ - logDeriv i ζ - deriv i (ξ - ζ)‖ ≤ c * ‖ξ - ζ‖ := by
  have key : ∀ i : Fin 4, ∃ r > 0, ∀ ξ ζ : Wiener 𝔹 1, ‖ξ‖ ≤ r → ‖ζ‖ ≤ r →
      ‖logDeriv i ξ - logDeriv i ζ - deriv i (ξ - ζ)‖ ≤ c * ‖ξ - ζ‖ := by
    intro i
    have h1 : HasStrictFDerivAt (fun ξ : Wiener 𝔹 1 => NormedSpace.exp (-incl ξ))
        (-(incl (s := 0))) 0 := by
      have h0 : HasStrictFDerivAt (fun η : Wiener 𝔹 0 => NormedSpace.exp (-η))
          (-(1 : Wiener 𝔹 0 →L[ℂ] Wiener 𝔹 0)) (incl (0 : Wiener 𝔹 1)) := by
        rw [map_zero]; exact hasStrictFDerivAt_exp_neg_zero
      exact (h0.comp (0 : Wiener 𝔹 1) (incl (s := 0)).hasStrictFDerivAt).congr_fderiv (by ext; simp)
    have h2 := (deriv (𝔹 := 𝔹) (s := 0) i).hasStrictFDerivAt.comp (0 : Wiener 𝔹 1)
      (hasStrictFDerivAt_exp_zero (𝕂 := ℂ))
    have h := (h1.mul' h2).isLittleO.def hc
    rw [Metric.eventually_nhds_iff] at h
    obtain ⟨ε, hε, h⟩ := h
    refine ⟨ε / 2, by positivity, fun ξ ζ hξ hζ => ?_⟩
    have hd : dist (ξ, ζ) ((0 : Wiener 𝔹 1), (0 : Wiener 𝔹 1)) < ε := by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt (by linarith) (by linarith)
    have hb := h hd
    simp only at hb
    simp only [logDeriv]
    refine le_trans (le_of_eq ?_) hb
    congr 1
    simp [NormedSpace.exp_zero, deriv_one]
  choose r hr h using key
  refine ⟨Finset.univ.inf' Finset.univ_nonempty r, (Finset.lt_inf'_iff _).2 fun i _ => hr i,
    fun ξ ζ hξ hζ i => h i ξ ζ (hξ.trans (Finset.inf'_le _ (Finset.mem_univ i)))
      (hζ.trans (Finset.inf'_le _ (Finset.mem_univ i)))⟩

/-- The transform minus its linearisation at `(a, 0)`. -/
def remainder (a : Fin 4 → Wiener 𝔹 1) (b : Fin 4 → Wiener 𝔹 0) (ξ ζ : Wiener 𝔹 1) (i : Fin 4) :
    Wiener 𝔹 0 :=
  transform b ξ i - transform b ζ i - incl (a i * (ξ - ζ) - (ξ - ζ) * a i) - deriv i (ξ - ζ)

/-- The bound on the remainder. -/
theorem exists_remainder_le {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∃ r > 0, ∀ (a : Fin 4 → Wiener 𝔹 1) (b : Fin 4 → Wiener 𝔹 0) (d : ℝ), (∀ i, ‖a i‖ ≤ M) →
      (∀ i, ‖b i - incl (a i)‖ ≤ d) → d ≤ 1 → ∀ ξ ζ : Wiener 𝔹 1, ‖ξ‖ ≤ r → ‖ζ‖ ≤ r →
      ∀ i, ‖remainder a b ξ ζ i‖ ≤ (c + 2 * d) * ‖ξ - ζ‖ := by
  have hM2 : 0 < |M| + 2 := by positivity
  obtain ⟨r₁, hr₁, h₁⟩ := exists_conjExp_sub_le (𝔹 := 𝔹) (c := c / (|M| + 2)) (by positivity)
  obtain ⟨r₂, hr₂, h₂⟩ := exists_logDeriv_sub_le (𝔹 := 𝔹) (c := c / (|M| + 2)) (by positivity)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun a b d ha hb hd ξ ζ hξ hζ i => ?_⟩
  have e₁ := h₁ (incl ξ) (incl ζ) ((norm_incl_le ξ).trans (hξ.trans (min_le_left _ _)))
    ((norm_incl_le ζ).trans (hζ.trans (min_le_left _ _))) (b i)
  have e₂ := h₂ ξ ζ (hξ.trans (min_le_right _ _)) (hζ.trans (min_le_right _ _)) i
  set η := incl (ξ - ζ) with hη
  rw [← map_sub] at e₁
  have hηn : ‖η‖ ≤ ‖ξ - ζ‖ := norm_incl_le _
  have hbn : ‖b i‖ ≤ |M| + 1 := by
    have := norm_le_norm_sub_add (b i) (incl (a i))
    linarith [hb i, norm_incl_le (a i), ha i, le_abs_self M]
  have heq : remainder a b ξ ζ i =
      (conjExp (incl ξ) (b i) - conjExp (incl ζ) (b i) - (b i * η - η * b i)) +
      (logDeriv i ξ - logDeriv i ζ - deriv i (ξ - ζ)) +
      ((b i - incl (a i)) * η - η * (b i - incl (a i))) := by
    rw [remainder, transform, transform, map_sub, map_sub, incl_mul, incl_mul, ← map_sub, ← hη]
    noncomm_ring
  rw [heq]
  have e₁' : ‖conjExp (incl ξ) (b i) - conjExp (incl ζ) (b i) - (b i * η - η * b i)‖ ≤
      c / (|M| + 2) * ‖ξ - ζ‖ * (|M| + 1) :=
    e₁.trans (by gcongr)
  have e₃ : ‖(b i - incl (a i)) * η - η * (b i - incl (a i))‖ ≤ 2 * d * ‖ξ - ζ‖ := by
    calc ‖(b i - incl (a i)) * η - η * (b i - incl (a i))‖
        ≤ ‖b i - incl (a i)‖ * ‖η‖ + ‖η‖ * ‖b i - incl (a i)‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ = 2 * ‖b i - incl (a i)‖ * ‖η‖ := by ring
      _ ≤ 2 * d * ‖ξ - ζ‖ := by
        have hd0 : 0 ≤ d := (norm_nonneg _).trans (hb i)
        exact mul_le_mul (by linarith [hb i]) hηn (norm_nonneg _) (by positivity)
  refine (norm_add₃_le).trans ((add_le_add (add_le_add e₁' e₂) e₃).trans (le_of_eq ?_))
  field_simp
  ring

/-- The difference of two values of `Δ⁻¹ d⋆` of the transform. -/
theorem invDiv_transform_sub (a : Fin 4 → Wiener 𝔹 1) (b : Fin 4 → Wiener 𝔹 0) {ξ ζ : Wiener 𝔹 1}
    (hξ : coef ξ 0 = 0) (hζ : coef ζ 0 = 0) :
    invDiv (transform b ξ) - invDiv (transform b ζ) =
      ξ - ζ + linearPart a (ξ - ζ) + invDiv (remainder a b ξ ζ) := by
  have h : transform b ξ - transform b ζ = (fun i => deriv i (ξ - ζ)) +
      (fun i => incl (a i * (ξ - ζ) - (ξ - ζ) * a i)) + remainder a b ξ ζ := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, remainder]
    abel
  rw [← map_sub, h, map_add, map_add, invDiv_deriv _ (by simp [hξ, hζ]), linearPart_apply]

variable [FiniteDimensional ℂ 𝔹] {G : Submonoid 𝔹}

/-- **The local slice in the Wiener algebras.** -/
theorem exists_transform_invDiv_eq_zero {𝔤 : Submodule ℝ 𝔹} (hG : GaugeGroup G 𝔤) (M : ℝ) {τ : ℝ}
    (hτ : 0 < τ) :
    ∃ δ > 0, ∀ (a : Fin 4 → Wiener 𝔹 1) (b : Fin 4 → Wiener 𝔹 0), (∀ i, ‖a i‖ ≤ M) →
      (∀ i x, eval x (a i) ∈ 𝔤) → invDiv (fun i => incl (a i)) = 0 →
      (∀ ξ, 4 * sqMass 1 (coef (linearPart a ξ)) ≤ sqMass 1 (coef ξ)) →
      (∀ i x, eval x (b i) ∈ 𝔤) → (∀ i, ‖b i - incl (a i)‖ ≤ δ) →
      ∃ ξ ∈ fibre 𝔤, invDiv (transform b ξ) = 0 ∧ ∀ i, ‖transform b ξ i - incl (a i)‖ ≤ τ := by
  obtain ⟨C₁, hC₁, hsolve⟩ := exists_solve_linearPart 𝔤 hG M
  obtain ⟨C₂, hC₂, hbound⟩ := exists_le_norm_add_smul_linearPart (𝔹 := 𝔹) M
  set J : ℝ := ‖(invDiv (s := 0) : (Fin 4 → Wiener 𝔹 0) →L[ℂ] Wiener 𝔹 1)‖ + 1 with hJ
  have hJ0 : 0 < J := by positivity
  set c : ℝ := 1 / (4 * C₂ * J) with hc
  obtain ⟨r₀, hr₀, hrem⟩ := exists_remainder_le (𝔹 := 𝔹) (c := c) (by positivity) M
  set Λ : ℝ := c + 2 + 2 * |M| + ∑ i, ‖deriv (𝔹 := 𝔹) (s := 0) i‖ with hΛ
  have hΛ0 : 0 < Λ := by positivity
  set r : ℝ := min r₀ (τ / (2 * Λ)) with hr
  have hr' : 0 < r := lt_min hr₀ (by positivity)
  refine ⟨min (min 1 (1 / (8 * C₂ * J))) (min (r / (2 * C₁ * J)) (τ / 2)), by positivity,
    fun a b ha hag hdiv hK hbg hb => ?_⟩
  set δ := min (min 1 (1 / (8 * C₂ * J))) (min (r / (2 * C₁ * J)) (τ / 2)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ 1 / (8 * C₂ * J) := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ r / (2 * C₁ * J) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ τ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨S, hS, hSn⟩ := hsolve a ha hag hK
  have hJle : ∀ F : Fin 4 → Wiener 𝔹 0, ‖invDiv F‖ ≤ J * ‖F‖ := fun F =>
    ((invDiv (s := 0)).le_opNorm F).trans (by gcongr; linarith)
  have hΦ : ∀ ξ : fibre 𝔤, invDiv (transform b (ξ : Wiener 𝔹 1)) ∈ fibre 𝔤 := fun ξ =>
    invDiv_mem_fibre 𝔤 (eval_transform_mem hG hbg (mem_fibre.1 ξ.2).1)
  set T : fibre 𝔤 → fibre 𝔤 := fun ξ => ξ - S ⟨_, hΦ ξ⟩ with hT
  have hlip : ∀ ξ ζ : fibre 𝔤, ‖ξ‖ ≤ r → ‖ζ‖ ≤ r → ‖T ξ - T ζ‖ ≤ (1 / 2) * ‖ξ - ζ‖ := by
    intro ξ ζ hξ hζ
    have hw : ((T ξ - T ζ : fibre 𝔤) : Wiener 𝔹 1) +
        linearPart a ((T ξ - T ζ : fibre 𝔤) : Wiener 𝔹 1) =
        -invDiv (remainder a b (ξ : Wiener 𝔹 1) ζ) := by
      have h1 := hS ⟨_, hΦ ξ⟩
      have h2 := hS ⟨_, hΦ ζ⟩
      have h3 := invDiv_transform_sub a b (mem_fibre.1 ξ.2).2 (mem_fibre.1 ζ.2).2
      simp only at h1 h2
      rw [← h1, ← h2] at h3
      simp only [hT, AddSubgroupClass.coe_sub, map_sub] at h3 ⊢
      rw [← sub_eq_zero] at h3 ⊢
      rw [← neg_eq_zero, ← h3]
      abel
    have h4 := hbound a ha hK 1 (by simp) ((T ξ - T ζ : fibre 𝔤) : Wiener 𝔹 1)
    rw [one_smul, hw, norm_neg] at h4
    calc ‖T ξ - T ζ‖ ≤ C₂ * ‖invDiv (remainder a b (ξ : Wiener 𝔹 1) ζ)‖ := h4
      _ ≤ C₂ * (J * ((c + 2 * δ) * ‖ξ - ζ‖)) := by
          refine mul_le_mul_of_nonneg_left ((hJle _).trans (mul_le_mul_of_nonneg_left ?_ hJ0.le))
            hC₂.le
          exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
            hrem a b δ ha hb hδ1 _ _ (hξ.trans (min_le_left _ _)) (hζ.trans (min_le_left _ _)) i
      _ = C₂ * J * (c + 2 * δ) * ‖ξ - ζ‖ := by ring
      _ ≤ (1 / 2) * ‖ξ - ζ‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc C₂ * J * (c + 2 * δ) ≤ C₂ * J * (c + 2 * (1 / (8 * C₂ * J))) := by gcongr
            _ = 1 / 2 := by rw [hc]; field_simp; ring
  have hT0 : ‖T 0‖ ≤ r / 2 := by
    have h0 : invDiv (transform b ((0 : fibre 𝔤) : Wiener 𝔹 1)) =
        invDiv (fun i => b i - incl (a i)) := by
      rw [ZeroMemClass.coe_zero, transform_zero, show (fun i => b i - incl (a i)) =
        b - fun i => incl (a i) from rfl, map_sub, hdiv, sub_zero]
    calc ‖T 0‖ = ‖S ⟨_, hΦ 0⟩‖ := by simp [hT]
      _ ≤ C₁ * ‖invDiv (transform b ((0 : fibre 𝔤) : Wiener 𝔹 1))‖ := hSn _
      _ ≤ C₁ * (J * δ) := by
          rw [h0]
          refine mul_le_mul_of_nonneg_left ((hJle _).trans (mul_le_mul_of_nonneg_left ?_ hJ0.le))
            hC₁.le
          exact (pi_norm_le_iff_of_nonneg hδ0.le).2 hb
      _ ≤ C₁ * (J * (r / (2 * C₁ * J))) := by gcongr
      _ = r / 2 := by field_simp
  have : CompleteSpace (fibre 𝔤) := (isClosed_fibre 𝔤).completeSpace_coe
  have hmaps : Set.MapsTo T (Metric.closedBall 0 r) (Metric.closedBall 0 r) := fun ξ hξ => by
    rw [mem_closedBall_zero_iff] at hξ ⊢
    calc ‖T ξ‖ ≤ ‖T ξ - T 0‖ + ‖T 0‖ := norm_le_norm_sub_add _ _
      _ ≤ (1 / 2) * ‖ξ - 0‖ + r / 2 := add_le_add (hlip ξ 0 hξ (by simpa using hr'.le)) hT0
      _ ≤ r := by rw [sub_zero]; linarith
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict T _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ξ ζ => ?_⟩
    simp only [Subtype.dist_eq, Set.MapsTo.val_restrict_apply, dist_eq_norm]
    exact (hlip _ _ (mem_closedBall_zero_iff.1 ξ.2) (mem_closedBall_zero_iff.1 ζ.2)).trans_eq
      (by norm_num)
  obtain ⟨ξ, hξr, hfix, -⟩ := hcontr.exists_fixedPoint' (Metric.isClosed_closedBall).isComplete
    hmaps (Metric.mem_closedBall_self hr'.le) (edist_ne_top _ _)
  rw [mem_closedBall_zero_iff] at hξr
  have hSz : S ⟨_, hΦ ξ⟩ = 0 := sub_eq_self.1 hfix
  have hzero : invDiv (transform b (ξ : Wiener 𝔹 1)) = 0 := by
    have := hS ⟨_, hΦ ξ⟩
    simpa [hSz] using this.symm
  refine ⟨ξ, ξ.2, hzero, fun i => ?_⟩
  have hr2 := hrem a b δ ha hb hδ1 (ξ : Wiener 𝔹 1) 0 (hξr.trans (min_le_left _ _))
    (by simpa using hr₀.le) i
  simp only [remainder, transform_zero, sub_zero] at hr2
  set R := transform b (ξ : Wiener 𝔹 1) i - b i - incl (a i * (ξ : Wiener 𝔹 1) - (ξ : Wiener 𝔹 1) * a i) -
    deriv i (ξ : Wiener 𝔹 1) with hR
  have hbr : ‖a i * (ξ : Wiener 𝔹 1) - (ξ : Wiener 𝔹 1) * a i‖ ≤ 2 * |M| * ‖(ξ : Wiener 𝔹 1)‖ := by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
    nlinarith [norm_nonneg (ξ : Wiener 𝔹 1), ha i, le_abs_self M]
  have hdn : ‖deriv i (ξ : Wiener 𝔹 1)‖ ≤
      (∑ j, ‖deriv (𝔹 := 𝔹) (s := 0) j‖) * ‖(ξ : Wiener 𝔹 1)‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun j => ‖deriv (𝔹 := 𝔹) (s := 0) j‖)
        (fun j _ => norm_nonneg _) (Finset.mem_univ i)) (norm_nonneg _))
  have hsum : ‖transform b (ξ : Wiener 𝔹 1) i - incl (a i)‖ ≤ δ + Λ * ‖(ξ : Wiener 𝔹 1)‖ := by
    have heq : transform b (ξ : Wiener 𝔹 1) i - incl (a i) = R + (b i - incl (a i)) +
        incl (a i * (ξ : Wiener 𝔹 1) - (ξ : Wiener 𝔹 1) * a i) + deriv i (ξ : Wiener 𝔹 1) := by
      rw [hR]; abel
    rw [heq]
    refine (norm_add₄_le).trans ?_
    have := norm_incl_le (a i * (ξ : Wiener 𝔹 1) - (ξ : Wiener 𝔹 1) * a i)
    have hδle : 2 * δ * ‖(ξ : Wiener 𝔹 1)‖ ≤ 2 * ‖(ξ : Wiener 𝔹 1)‖ := by gcongr; linarith
    rw [hΛ]
    linarith [hb i]
  refine hsum.trans ?_
  have hξn : ‖(ξ : Wiener 𝔹 1)‖ ≤ τ / (2 * Λ) := hξr.trans (min_le_right _ _)
  have hh : Λ * ‖(ξ : Wiener 𝔹 1)‖ ≤ τ / 2 := by
    calc Λ * ‖(ξ : Wiener 𝔹 1)‖ ≤ Λ * (τ / (2 * Λ)) := by gcongr
      _ = τ / 2 := by field_simp
  linarith

end Gauge.Uhlenbeck.Wiener
