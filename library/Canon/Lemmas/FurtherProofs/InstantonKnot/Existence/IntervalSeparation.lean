/-
Separation in time over an interval by functions of transports that vanish near given connections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.PeriodMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.TimeSeparation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.CovDerivSMul
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Separation in time near one time

Let the derivatives of the functions of transports which vanish near given connections annihilate
forms `w t` along a path of connections `A t`, for the times of an interval.  Then in the middle of
the interval `w` is a multiple of the velocity plus a tangent to the gauge orbit.  If `w` is a
multiple of the velocity at all times, then the factor has the derivative zero.

## Main definition

* `FurtherProofs.InstantonKnot.IsTestFunction e S c f`: the functions of the transports.

## Main results

* `FurtherProofs.InstantonKnot.exists_eq_smul_formVelocity`: separation in time.
* `FurtherProofs.InstantonKnot.deriv_eq_zero_of_eq_smul`: the factor.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A change of the time which maps the line onto an interval. -/
private theorem exists_intervalTime (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ τ τ' : ℝ → ℝ,
    ContDiff ℝ ∞ τ ∧ ContDiff ℝ ∞ τ' ∧ (∀ t, HasDerivAt τ (τ' t) t) ∧ (∀ t, 0 < τ' t) ∧
      (∀ t, τ' t ≤ 2 * δ * Real.exp (-1 * |t|)) ∧ Function.Injective τ ∧
        range τ = Ioo (t₀ - δ) (t₀ + δ) ∧ τ 0 = t₀ ∧
          Tendsto τ atBot (𝓝 (t₀ - δ)) ∧ Tendsto τ atTop (𝓝 (t₀ + δ)) := by
  have h2δ : 0 < 2 * δ := by positivity
  have hσ : ContDiff ℝ ∞ Real.sigmoid := contDiff_sigmoid.of_le (by simp)
  refine ⟨fun t => t₀ - δ + 2 * δ * Real.sigmoid t,
    fun t => 2 * δ * (Real.sigmoid t * (1 - Real.sigmoid t)),
    contDiff_const.add (contDiff_const.mul hσ),
    contDiff_const.mul (hσ.mul (contDiff_const.sub hσ)),
    fun t => ((Real.hasDerivAt_sigmoid t).const_mul _).const_add _,
    fun t => mul_pos h2δ (mul_pos (Real.sigmoid_pos t) (sub_pos.2 (Real.sigmoid_lt_one t))),
    fun t => ?_, fun s t h => ?_, ?_, ?_, ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ h2δ.le
    rw [← Real.sigmoid_neg, neg_one_mul]
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, ← Real.sigmoid_mul_rexp_neg]
      have h1 := Real.sigmoid_le_one t
      have h2 := Real.sigmoid_nonneg t
      nlinarith [Real.exp_pos (-t), mul_le_one₀ h1 h2 h1]
    · have h3 := Real.sigmoid_mul_rexp_neg (-t)
      rw [neg_neg] at h3
      rw [abs_of_nonpos ht, neg_neg, ← h3]
      have h1 := Real.sigmoid_le_one (-t)
      have h2 := Real.sigmoid_nonneg (-t)
      nlinarith [Real.exp_pos t, mul_le_one₀ h1 h2 h1]
  · exact Real.sigmoid_injective (mul_left_cancel₀ h2δ.ne' (add_left_cancel h))
  · have h1 : (fun t => t₀ - δ + 2 * δ * Real.sigmoid t) =
        (fun s => 2 * δ * s + (t₀ - δ)) ∘ Real.sigmoid := funext fun t => add_comm _ _
    rw [h1, range_comp, Real.range_sigmoid, image_affine_Ioo h2δ]
    congr 1 <;> ring
  · simp only [Real.sigmoid_zero]
    ring
  · simpa using (Real.tendsto_sigmoid_atBot.const_mul (2 * δ)).const_add (t₀ - δ)
  · convert (Real.tendsto_sigmoid_atTop.const_mul (2 * δ)).const_add (t₀ - δ) using 2
    ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The functions of the transports along finitely many loops which vanish near the connections in
`S`. -/
structure IsTestFunction (S : Set (Form M)) {l : ℕ} {x₀ : M} (c : Fin l → ℝ → M)
    (f : (Fin l → ℍ[ℝ]) → ℝ) : Prop where
  isFlatPath : ∀ j, IsFlatPath x₀ x₀ (c j)
  contDiff : ContDiff ℝ ∞ f
  conj_eq : ∀ (g : ℍ[ℝ]) (q : Fin l → ℍ[ℝ]), ‖g‖ = 1 → f (fun j => g * q j * star g) = f q
  eventually_eq_zero : ∀ γ ∈ S, ∀ᶠ q in 𝓝 fun j => curveTransport e γ (c j) 1, f q = 0

variable [PreconnectedSpace M] {A w : ℝ → Form M} {S : Set (Form M)}

/-- **Separation in time near one time.** -/
theorem exists_eq_smul_formVelocity (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t))
    (hw : IsSmoothPath w) (hw' : ∀ t, IsConnection (w t)) {t₀ δ C : ℝ} (hδ : 0 < δ)
    (hwC : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ a x, ‖w t a x‖ ≤ C)
    (hAC : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ a x, ‖formVelocity A t a x‖ ≤ C)
    (hirr : IsIrreducible e (A t₀))
    (hvel : ∀ ξ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ → (∀ x, (ξ x).re = 0) →
      covDeriv e (A t₀) ξ ≠ formVelocity A t₀)
    (hne : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), t ≠ t₀ → ∀ g ∈ gaugeGroup M,
      gaugeTransform e g (A t₀) ≠ A t)
    (hS : ∀ γ ∈ S, IsConnection γ) (hsep : IsSeparated e (A t₀) S)
    (h0 : ∀ (l : ℕ) (x₀ : M) (c : Fin l → ℝ → M) (f : (Fin l → ℍ[ℝ]) → ℝ),
      IsTestFunction e S (x₀ := x₀) c f →
        ∫ t in t₀ - δ..t₀ + δ, loopVariation e f c (A t) (w t) = 0) :
    ∃ (r : ℝ) (ξ : M → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ ∧ (∀ x, (ξ x).re = 0) ∧
      w t₀ = r • formVelocity A t₀ + covDeriv e (A t₀) ξ := by
  obtain ⟨x₁, n, c₁, hc₁, η, hη, hsep⟩ := hsep
  obtain ⟨τ, τ', hτ, hτ's, hτ', hpos, hb, hinj, hrange, h00, hbot, htop⟩ :=
    exists_intervalTime t₀ hδ
  have hmem (t : ℝ) : τ t ∈ Ioo (t₀ - δ) (t₀ + δ) := hrange ▸ mem_range_self t
  have hmem' (t : ℝ) := Ioo_subset_Icc_self (hmem t)
  have hC : 0 ≤ C := (norm_nonneg _).trans (hwC t₀ ⟨by linarith, by linarith⟩ 0 x₁)
  have hcomp {B : ℝ → Form M} (hB : IsSmoothPath B) : IsSmoothPath fun t => B (τ t) := fun a =>
    (hB a).comp ((hτ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hv (t : ℝ) : formVelocity (fun t => A (τ t)) t = τ' t • formVelocity A (τ t) :=
    funext fun a => funext fun x =>
      ((hasDerivAt_formVelocity hA (τ t) a x).scomp t (hτ' t)).deriv
  have hsmall {B : Form M} (hB : ∀ a x, ‖B a x‖ ≤ C) (t : ℝ) (a : Fin 3) (x : M) :
      ‖(τ' t • B) a x‖ ≤ C * (2 * δ) * Real.exp (-1 * |t|) := by
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (hpos t).le, mul_comm,
      mul_assoc]
    exact mul_le_mul (hB a x) (hb t) (hpos t).le hC
  have hlim {s : ℝ} (hs : s ∈ Icc (t₀ - δ) (t₀ + δ)) {l : Filter ℝ} (hl : Tendsto τ l (𝓝 s))
      (a : Fin 3) : TendstoUniformly (fun t => A (τ t) a) (A s a) l := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    have h1 : Tendsto (fun t => C * ‖s - τ t‖) l (𝓝 0) := by
      simpa using ((hl.const_sub s).norm).const_mul C
    filter_upwards [h1.eventually_lt_const hε] with t ht x
    rw [dist_eq_norm]
    exact ((convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le (fun s _ =>
      (hasDerivAt_formVelocity hA s a x).hasDerivWithinAt) (fun s hs => hAC s hs a x)
        (hmem' t) hs).trans_lt ht
  have hτ0 : τ' 0 ≠ 0 := (hpos 0).ne'
  have hdiv {ξ : M → ℍ[ℝ]} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ) :
      covDeriv e (A t₀) ((τ' 0)⁻¹ • ξ) = (τ' 0)⁻¹ • covDeriv e (A t₀) ξ :=
    funext fun a => funext fun x =>
      Casson.covDeriv_smul_apply a _ (hξ.mdifferentiableAt (by simp))
  have hvel' (ξ : M → ℍ[ℝ]) (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ) (hξ0 : ∀ x, (ξ x).re = 0) :
      covDeriv e (A (τ 0)) ξ ≠ formVelocity (fun t => A (τ t)) 0 := fun h => by
    refine hvel ((τ' 0)⁻¹ • ξ) ((contDiff_const_smul (τ' 0)⁻¹).comp_contMDiff hξ)
      (fun x => by simp [hξ0 x]) ?_
    rw [hv, h00] at h
    rw [hdiv hξ, h, inv_smul_smul₀ hτ0]
  have h0' (l : ℕ) (x₀ : M) (c : Fin l → ℝ → M) (f : (Fin l → ℍ[ℝ]) → ℝ)
      (h : IsTestFunction e S (x₀ := x₀) c f) :
      ∫ t, loopVariation e f c (A (τ t)) (τ' t • w (τ t)) = 0 := by
    have h2 := h0 l x₀ c f h
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo, ← hrange,
      ← image_univ, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
        (fun t _ => (hτ' t).hasDerivWithinAt) hinj.injOn, setIntegral_univ] at h2
    rw [← h2]
    refine integral_congr_ae (.of_forall fun t => ?_)
    have h3 := loopVariation_smul_sub_smul e (fun j => (h.isFlatPath j).1) (h := f) (hA' (τ t))
      (hw' (τ t)) (hw' (τ t)) (τ' t) 0
    rw [zero_smul, sub_zero, zero_mul, sub_zero] at h3
    exact h3.trans (congrArg (· * _) (abs_of_pos (hpos t)).symm)
  obtain ⟨r, ξ, hξ, hξ0, h1⟩ := covDeriv_of_integral_loopVariation_near e (A := fun t => A (τ t))
    (w := fun t => τ' t • w (τ t)) (t₀ := 0) (C := C * (2 * δ)) (hcomp hA) (fun t => hA' _)
    (fun a => (hτ's.contMDiff.comp contMDiff_fst).smul (hcomp hw a)) (fun t => (hw' _).smul _)
    one_pos (fun t => hsmall (hwC _ (hmem' t)) t) (fun t a x => by
      rw [hv]
      refine (hsmall (hAC _ (hmem' t)) t a x).trans (mul_le_of_le_one_right (by positivity) ?_)
      exact Real.exp_le_one_iff.2 (by simp))
    (hA' _) (hA' _) (hlim ⟨le_rfl, by linarith⟩ hbot) (hlim ⟨by linarith, le_rfl⟩ htop)
    (by rwa [h00]) hvel'
    (fun t ht g hg => by
      rw [h00]
      exact hne _ (hmem' t) (fun h => ht (hinj (h.trans h00.symm))) g hg)
    (fun g hg => by
      rw [h00]
      exact hne _ ⟨le_rfl, by linarith⟩ (by linarith) g hg)
    (fun g hg => by
      rw [h00]
      exact hne _ ⟨by linarith, le_rfl⟩ (by linarith) g hg) hS hc₁ hη (by rwa [h00])
    fun l x₀ c f hc hf hf' hf0 => h0' l x₀ c f ⟨hc, hf, hf', hf0⟩
  refine ⟨r, (τ' 0)⁻¹ • ξ, (contDiff_const_smul (τ' 0)⁻¹).comp_contMDiff hξ,
    fun x => by simp [hξ0 x], ?_⟩
  rw [hv, h00] at h1
  rw [hdiv hξ, ← inv_smul_smul₀ hτ0 (w t₀), h1, smul_add, smul_comm r, inv_smul_smul₀ hτ0]

/-- **The factor is constant in time.** -/
theorem deriv_eq_zero_of_eq_smul (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t)) {t₀ δ : ℝ}
    (hδ : 0 < δ) (hirr : IsIrreducible e (A t₀))
    (hne : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), t ≠ t₀ → ∀ g ∈ gaugeGroup M,
      gaugeTransform e g (A t₀) ≠ A t) (hsep : IsSeparated e (A t₀) S) {r : ℝ → ℝ}
    (hr : ContDiffOn ℝ 1 r (Icc (t₀ - δ) (t₀ + δ)))
    (h0 : ∀ (l : ℕ) (x₀ : M) (c : Fin l → ℝ → M) (f : (Fin l → ℍ[ℝ]) → ℝ),
      IsTestFunction e S (x₀ := x₀) c f →
        ∫ t in t₀ - δ..t₀ + δ, r t * loopVariation e f c (A t) (formVelocity A t) = 0) :
    deriv r t₀ = 0 := by
  have : Nonempty M := ⟨hsep.choose⟩
  set J := Icc (t₀ - δ) (t₀ + δ)
  have hJ : t₀ - δ < t₀ + δ := by linarith
  have h0J : J ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hr' : ContinuousOn (derivWithin r J) J :=
    hr.continuousOn_derivWithin (uniqueDiffOn_Icc hJ) le_rfl
  by_contra h
  rw [← derivWithin_of_mem_nhds h0J] at h
  set ρ := derivWithin r J t₀
  -- the derivative has one sign near `t₀`
  obtain ⟨d, hd, hdδ, hρ⟩ : ∃ d > 0, d ≤ δ ∧ ∀ t, |t - t₀| < d → 0 < ρ * derivWithin r J t := by
    have h1 := ((continuousOn_const (c := ρ)).mul hr').continuousAt h0J
    obtain ⟨d, hd, h2⟩ := Metric.eventually_nhds_iff.1 (h1.eventually (lt_mem_nhds
      (show 0 < ρ * derivWithin r J t₀ from mul_self_pos.2 h)))
    exact ⟨min d δ, lt_min hd hδ, min_le_right _ _, fun t ht =>
      h2 (by rw [Real.dist_eq]; exact ht.trans_le (min_le_left _ _))⟩
  -- a function of transports which is zero away from `t₀`
  set K := J ∩ {t | d ≤ |t - t₀|}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  obtain ⟨x₁, n, c, hc, η, hη, h1⟩ := hsep.union (forall_mem_image.2 fun t _ => hA' t) (hA' t₀)
    (isSeparated_image (hA' t₀) hirr hA hA' hK fun t ht => hne t ht.1 fun h => by
      have := ht.2
      simp only [mem_ofPred_eq, h, sub_self, abs_zero] at this
      linarith)
  obtain ⟨κ, hκ, hκI, hκre, hκ1, hκ0⟩ := exists_loop_cutOff e hη h1
  set k : ℝ → ℝ := fun t => κ fun j => curveTransport e (A t) (c j) 1
  have hk0 {t : ℝ} (ht : t ∈ K) : k t = 0 :=
    (hκ0 (A t) (.inr (mem_image_of_mem A ht)) _ fun _ => rfl).self_of_nhds
  have hk (t : ℝ) : HasDerivAt k (loopVariation e κ c (A t) (formVelocity A t)) t :=
    hasDerivAt_loop_time e (fun j => (hc j).1) hκ hA hA' t
  have hkc : Continuous k := continuous_iff_continuousAt.2 fun t => (hk t).continuousAt
  have h2 := h0 n x₁ c κ ⟨hc, hκ, fun g q hg => hκre _ _ fun j => re_conj_unit hg _,
    fun γ hγ => hκ0 γ (.inl hγ) _ fun _ => rfl⟩
  have hu : uIcc (t₀ - δ) (t₀ + δ) = J := uIcc_of_le hJ.le
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt (u := r) (v := k)
    (u' := derivWithin r J) (fun t ht => hu ▸ ((hr.differentiableOn one_ne_zero) t
      (hu ▸ ht)).hasDerivWithinAt) (fun t _ => (hk t).hasDerivWithinAt)
      (ContinuousOn.intervalIntegrable (hu ▸ hr')) ((contDiff_loopVariation_time e
        (fun j => (hc j).1) hκ hA hA' (isSmoothPath_formVelocity hA)).continuous.intervalIntegrable
          _ _), hk0 ⟨right_mem_Icc.2 hJ.le, by simpa [abs_of_pos hδ] using hdδ⟩,
    hk0 ⟨left_mem_Icc.2 hJ.le, by simpa [abs_of_pos hδ] using hdδ⟩, mul_zero, mul_zero, sub_zero,
    zero_sub, neg_eq_zero] at h2
  have h3 : 0 < ∫ t in t₀ - δ..t₀ + δ, ρ * (derivWithin r J t * k t) := by
    refine intervalIntegral.integral_pos hJ (continuousOn_const.mul (hr'.mul hkc.continuousOn))
      (fun t ht => ?_) ⟨t₀, mem_of_mem_nhds h0J, ?_⟩
    · rw [← mul_assoc]
      rcases lt_or_ge |t - t₀| d with h | h
      · exact mul_nonneg (hρ t h).le (hκI _).1
      · rw [hk0 ⟨Ioc_subset_Icc_self ht, h⟩, mul_zero]
    · rw [show k t₀ = 1 from hκ1, mul_one]
      exact mul_self_pos.2 h
  rw [intervalIntegral.integral_const_mul, h2, mul_zero] at h3
  exact h3.false

end FurtherProofs.InstantonKnot
