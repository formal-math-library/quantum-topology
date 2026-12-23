import Canon.Lemmas.Hyperbolic.FrameFlow.Bump
import Canon.Lemmas.Hyperbolic.FrameFlow.Cartan
import Canon.Lemmas.Hyperbolic.FrameFlow.Mixing
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Correlations of a bump with its translates under a cocompact lattice

Exponential mixing of the frame flow, applied to periodised translates of one bump and combined
with the Cartan decomposition, shows that the sum over a cocompact lattice of the correlations of
the bump with its translates is one over the covolume up to a power saving in the size of the
translating element and a polynomial loss in the radius of the bump. This is the input of the
counting of good pants.

## Main results

* `Hyperbolic.FrameFlow.exists_lattice_correlation_bound`
-/

noncomputable section

open MeasureTheory Matrix Complex Filter Set
open scoped Matrix.Norms.Elementwise Topology ContDiff Pointwise

namespace Hyperbolic.FrameFlow

/-- The elementwise norm of a group element is controlled by the flow time in its Cartan
decomposition, and is at least a half. -/
lemma norm_sq_le_of_cartan {g : G} {t : ℝ} (ht : 0 ≤ t) (h : entrySq g = 2 * Real.cosh t) :
    ‖(g : Matrix (Fin 2) (Fin 2) ℂ)‖ ^ 2 ≤ 2 * Real.exp t ∧
      1 / 2 ≤ ‖(g : Matrix (Fin 2) (Fin 2) ℂ)‖ := by
  have hle : ∀ i j, normSq (g.1 i j) ≤ entrySq g := fun i j => by
    have := normSq_nonneg (g.1 0 0); have := normSq_nonneg (g.1 0 1)
    have := normSq_nonneg (g.1 1 0); have := normSq_nonneg (g.1 1 1)
    unfold entrySq
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  have hc : entrySq g ≤ 2 * Real.exp t := by
    rw [h, Real.cosh_eq]
    linarith [Real.exp_le_exp.2 (by linarith : -t ≤ t)]
  refine ⟨?_, ?_⟩
  · have h0 : 0 ≤ √(entrySq g) := Real.sqrt_nonneg _
    have hn : ‖(g : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ √(entrySq g) :=
      (Matrix.norm_le_iff h0).2 fun i j => by
        rw [norm_def]
        exact Real.sqrt_le_sqrt (hle i j)
    calc _ ≤ √(entrySq g) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = entrySq g := Real.sq_sqrt (by rw [h]; positivity)
      _ ≤ _ := hc
  · by_contra hlt
    have hsmall : ∀ i j, ‖g.1 i j‖ ≤ 1 / 2 := fun i j =>
      (norm_entry_le_entrywise_sup_norm (g : Matrix (Fin 2) (Fin 2) ℂ)).trans (not_le.1 hlt).le
    have hdet := g.2
    rw [det_fin_two] at hdet
    have := norm_sub_le (g.1 0 0 * g.1 1 1) (g.1 0 1 * g.1 1 0)
    rw [hdet, norm_one, norm_mul, norm_mul] at this
    nlinarith [mul_le_mul (hsmall 0 0) (hsmall 1 1) (norm_nonneg _) (by norm_num),
      mul_le_mul (hsmall 0 1) (hsmall 1 0) (norm_nonneg _) (by norm_num)]

variable {Γ : Subgroup G} [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] {F : Set G}

/-- The smooth periodised translates of a bump have bounded `C²` norm. -/
lemma smoothNorm_periodise_le {Φ : G → ℝ} (hc : HasCompactSupport Φ)
    (hd : Φ ∈ smoothFunctions G) {K : Set G} (hK : IsCompact K) (hsupp : tsupport Φ ⊆ K)
    {N : ℕ} (hN : ∀ h : G, {γ : Γ | h * γ ∈ K}.ncard ≤ N) {M : ℝ} (hM : 0 ≤ M)
    (h0 : ∀ g, |Φ g| ≤ M) (h1 : ∀ i g, |derivFun (SmoothRep.lieBasis i) Φ g| ≤ M)
    (h2 : ∀ i j g,
      |derivFun (SmoothRep.lieBasis i) (derivFun (SmoothRep.lieBasis j) Φ) g| ≤ M) :
    smoothNorm (Γ := Γ) ⟨periodise Γ Φ, periodise_mem_smoothFunctions_of_mem hc hd⟩ ≤
      43 * (N * M) := by
  have hNM : (0 : ℝ) ≤ N * M := by positivity
  have key : ∀ (Ψ : G → ℝ) (φ : smoothFunctions (G ⧸ Γ)), (φ : G ⧸ Γ → ℝ) = periodise Γ Ψ →
      tsupport Ψ ⊆ K → (∀ g, |Ψ g| ≤ M) → ‖toContMap φ‖ ≤ N * M := fun Ψ φ hφ hs hb => by
    refine (ContinuousMap.norm_le _ hNM).2 fun q => ?_
    rw [Real.norm_eq_abs, toContMap_apply, hφ]
    exact abs_periodise_le hM hK ((subset_tsupport Ψ).trans hs) hb hN q
  have hder : ∀ (X₀ : Matrix (Fin 2) (Fin 2) ℂ) (Ψ : G → ℝ) (φ : smoothFunctions (G ⧸ Γ)),
      HasCompactSupport Ψ → Ψ ∈ smoothFunctions G → (φ : G ⧸ Γ → ℝ) = periodise Γ Ψ →
      ((derivLin X₀ φ : smoothFunctions (G ⧸ Γ)) : G ⧸ Γ → ℝ) =
        periodise Γ (derivFun X₀ Ψ) := fun X₀ Ψ φ hs hm hφ => by
    rw [coe_derivLin, hφ, derivFun_periodise X₀ hs hm]
  have hts : ∀ X₀ : Matrix (Fin 2) (Fin 2) ℂ, tsupport (derivFun X₀ Φ) ⊆ tsupport Φ :=
    fun X₀ => closure_minimal (support_derivFun_subset X₀ Φ) (isClosed_tsupport Φ)
  unfold smoothNorm
  have e0 := key Φ ⟨periodise Γ Φ, periodise_mem_smoothFunctions_of_mem hc hd⟩ rfl hsupp h0
  have e1 := fun i => key _ _ (hder (SmoothRep.lieBasis i) Φ
    ⟨periodise Γ Φ, periodise_mem_smoothFunctions_of_mem hc hd⟩ hc hd rfl)
    ((hts _).trans hsupp) (h1 i)
  have e2 := fun i j => key _ _ (hder (SmoothRep.lieBasis i) _ _
    (hasCompactSupport_derivFun (SmoothRep.lieBasis j) hc) (derivFun_mem_smoothFunctions _ hd)
    (hder (SmoothRep.lieBasis j) Φ
      ⟨periodise Γ Φ, periodise_mem_smoothFunctions_of_mem hc hd⟩ hc hd rfl))
    ((closure_minimal (support_derivFun_subset _ _) (isClosed_tsupport _)).trans
      ((hts _).trans hsupp)) (h2 i j)
  refine (add_le_add (add_le_add e0 (Finset.sum_le_sum fun i _ => e1 i))
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => e2 i j)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

/-- **Correlations of bumps over the lattice.** For a compact set `K` there are `q > 0`, `p`, `C`
such that for every `w ∈ (0, 1]` some bump `ρ` of mass one within `w` of the identity has, for all
`g₀, g₁ ∈ K` and every `a`, the sum over `Γ` of `∫ ρ (a h γ g₁) ρ (h g₀)` within
`C w⁻ᵖ ‖a‖⁻q` of the inverse covolume. -/
theorem exists_lattice_correlation_bound (hF : IsFundamentalDomain Γ.op F μ) (hfin : μ F < ⊤)
    {K : Set G} (hK : IsCompact K) :
    0 < (μ.real F)⁻¹ ∧ ∃ (q C : ℝ) (p : ℕ), 0 < q ∧ 0 ≤ C ∧ ∀ w : ℝ, 0 < w → w ≤ 1 →
      ∃ ρ : G → ℝ, Continuous ρ ∧ HasCompactSupport ρ ∧
        Function.support ρ ⊆ {g : G | ‖g.1 - 1‖ ≤ w} ∧ (∀ g, 0 ≤ ρ g) ∧ ∫ g, ρ g ∂μ = 1 ∧
        ∀ g₀ ∈ K, ∀ g₁ ∈ K, ∀ a : G,
          Summable (fun γ : Γ => ∫ h, ρ (a * h * γ * g₁) * ρ (h * g₀) ∂μ) ∧
          |(∑' γ : Γ, ∫ h, ρ (a * h * γ * g₁) * ρ (h * g₀) ∂μ) - (μ.real F)⁻¹| ≤
            C * (w⁻¹) ^ p * ‖(a : Matrix (Fin 2) (Fin 2) ℂ)‖ ^ (-q) := by
  haveI := locallyCompactSpace_G
  haveI := secondCountableTopology_G
  haveI := isMulRightInvariant_of_isHaarMeasure μ
  letI : MeasurableSpace (G ⧸ Γ) := borel _
  haveI : BorelSpace (G ⧸ Γ) := ⟨rfl⟩
  haveI := smulInvariantMeasure_quotientMeasure μ hF
  have hFpos : 0 < μ.real F := by
    refine ENNReal.toReal_pos (fun h0 => ?_) hfin.ne
    haveI := countable_of_discrete Γ
    haveI : Countable Γ.op := Function.Injective.countable Γ.equivOp.symm.injective
    exact NeZero.ne (μ Set.univ) (hF.measure_zero_of_invariant _ (fun γ => smul_set_univ)
      (measure_mono_null Set.inter_subset_right h0))
  refine ⟨inv_pos.2 hFpos, ?_⟩
  obtain ⟨C, q, hC, hq, hmix⟩ := exists_exponential_mixing μ hF hfin
  set L : Set G := unitaryPart ∪ K ∪ {1}
  have hL : IsCompact L := (isCompact_unitaryPart.union hK).union isCompact_singleton
  obtain ⟨B, hB, hbump⟩ := exists_sobolev_bump μ hL
  set S : Set G := L⁻¹ * nearOne 1 * L⁻¹
  have hS : IsCompact S := (hL.inv.mul (isCompact_nearOne 1)).mul hL.inv
  obtain ⟨N, hN⟩ := exists_ncard_mul_mem_le Γ hS
  refine ⟨2 * q, C * (43 * (N * B)) ^ 2 * (2 : ℝ) ^ q, 20, by positivity, by positivity,
    fun w hw hw1 => ?_⟩
  obtain ⟨ρ, hρc, -, hρs, hρk, hρ0, hρ1, hρ⟩ := hbump w hw hw1
  refine ⟨ρ, hρc, hρk, (subset_tsupport ρ).trans hρs, hρ0, hρ1, fun g₀ hg₀ g₁ hg₁ a => ?_⟩
  have hΦc : ∀ b : G, Continuous fun g => ρ (g * b) := fun b => hρc.comp (continuous_mul_const b)
  have hΦk : ∀ b : G, HasCompactSupport fun g => ρ (g * b) := fun b =>
    hρk.comp_homeomorph (Homeomorph.mulRight b)
  obtain ⟨hsum, heq⟩ := integral_periodise_smul_mul_periodise μ hF (hΦc g₁) (hΦk g₁) (hΦc g₀)
    (hΦk g₀) a
  refine ⟨hsum, ?_⟩
  rw [← heq]
  obtain ⟨k₁, hk₁, t, ht, k₂, hk₂, hak, hat⟩ := exists_unitary_flow_unitary a
  have hmemL : ∀ {k : G}, k ∈ unitaryPart → k ∈ L := fun hk => Or.inl (Or.inl hk)
  have hKL : ∀ {k : G}, k ∈ K → k ∈ L := fun hk => Or.inl (Or.inr hk)
  have htr : ∀ x ∈ L, ∀ b ∈ L, ∃ φ : smoothFunctions (G ⧸ Γ),
      (∀ r, (φ : G ⧸ Γ → ℝ) r = periodise Γ (fun g => ρ (g * b)) (x • r)) ∧
      smoothNorm φ ≤ 43 * (N * (B / w ^ 10)) ∧
      ∫ r, (φ : G ⧸ Γ → ℝ) r ∂quotientMeasure μ Γ F = 1 := fun x hx b hb => by
    obtain ⟨hsm, hbd⟩ := hρ x hx b hb
    have hc' : HasCompactSupport fun g => ρ (x * g * b) :=
      hρk.comp_homeomorph ((Homeomorph.mulLeft x).trans (Homeomorph.mulRight b))
    have hts : tsupport (fun g => ρ (x * g * b)) ⊆ S := by
      refine closure_minimal (fun g hg => ?_) hS.isClosed
      refine ⟨x⁻¹ * (x * g * b), ⟨x⁻¹, Set.inv_mem_inv.2 hx, x * g * b, ?_, rfl⟩, b⁻¹,
        Set.inv_mem_inv.2 hb, by group⟩
      exact le_trans (hρs (subset_tsupport _ hg)) hw1
    refine ⟨⟨periodise Γ fun g => ρ (x * g * b), periodise_mem_smoothFunctions_of_mem hc' hsm⟩,
      fun r => (periodise_smul Γ (fun g => ρ (g * b)) x r).symm, ?_, ?_⟩
    · exact smoothNorm_periodise_le hc' hsm hS hts hN (by positivity) (fun g => (hbd g).1)
        (fun i g => (hbd g).2.1 i) fun i j g => (hbd g).2.2 i j
    · show ∫ r, periodise Γ (fun g => ρ (x * g * b)) r ∂quotientMeasure μ Γ F = 1
      rw [quotientMeasure, integral_map_mk_periodise μ hF (Φ := fun g => ρ (x * g * b))
        (hρc.comp (by fun_prop)) hc',
        integral_mul_left_eq_self (fun g => ρ (g * b)) x, integral_mul_right_eq_self ρ b, hρ1]
  obtain ⟨φ, hφ, hφn, hφi⟩ := htr k₁ (hmemL hk₁) g₁ (hKL hg₁)
  obtain ⟨ψ, hψ, hψn, hψi⟩ := htr k₂⁻¹ (hmemL (inv_mem_unitaryPart hk₂)) g₀ (hKL hg₀)
  have hint : ∫ r, (φ : G ⧸ Γ → ℝ) r * (ψ : G ⧸ Γ → ℝ) ((flow t)⁻¹ • r)
        ∂quotientMeasure μ Γ F =
      ∫ g in F, periodise Γ (fun g => ρ (g * g₁)) (a • (g : G ⧸ Γ)) *
        periodise Γ (fun g => ρ (g * g₀)) (g : G ⧸ Γ) ∂μ := by
    rw [← integral_smul_eq_self (μ := quotientMeasure μ Γ F) _ (g := flow t * k₂),
      quotientMeasure, integral_map measurable_mk.aemeasurable]
    · refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      simp only [hφ, hψ, smul_smul, hak, inv_mul_cancel_left, inv_mul_cancel, one_smul, mul_assoc]
    · exact (((continuous_of_mem_smoothFunctions φ.2).comp (continuous_const_smul _)).mul
        (((continuous_of_mem_smoothFunctions ψ.2).comp (continuous_const_smul _)).comp
          (continuous_const_smul _))).aestronglyMeasurable
  have h := hmix ψ φ t ht
  rw [hψi, hφi, mul_one, one_div] at h
  simp only [mul_comm ((ψ : G ⧸ Γ → ℝ) _), hint] at h
  refine h.trans ?_
  have hn := norm_sq_le_of_cartan ht hat
  set n := ‖(a : Matrix (Fin 2) (Fin 2) ℂ)‖
  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn.2
  have hexp : Real.exp (-(q * t)) ≤ (2 : ℝ) ^ q * n ^ (-(2 * q)) := by
    have e1 : (n ^ 2) ^ q ≤ (2 * Real.exp t) ^ q := Real.rpow_le_rpow (sq_nonneg n) hn.1 hq.le
    rw [Real.mul_rpow two_pos.le (Real.exp_pos t).le, ← Real.exp_mul, ← Real.rpow_natCast,
      ← Real.rpow_mul hn0.le] at e1
    push_cast at e1
    rw [Real.rpow_neg hn0.le, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hn0 _),
      inv_mul_le_iff₀ (Real.exp_pos _), mul_comm q t]
    linarith
  calc C * smoothNorm ψ * smoothNorm φ * Real.exp (-(q * t))
      ≤ C * (43 * (N * (B / w ^ 10))) * (43 * (N * (B / w ^ 10))) *
          ((2 : ℝ) ^ q * n ^ (-(2 * q))) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hψn hC) hφn (smoothNorm_nonneg _)
          (by positivity)) hexp (Real.exp_pos _).le (by positivity)
    _ = _ := by
        field_simp

end Hyperbolic.FrameFlow
