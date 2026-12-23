import Canon.Lemmas.Hyperbolic.FrameFlow.Haar
import Canon.Lemmas.Hyperbolic.FrameFlow.SmoothFunction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Algebra.Order.Chebyshev

/-!
# Periodisation of compactly supported functions on `SL(2, ℂ)`

For a discrete subgroup `Γ` and a function `Φ` on `G = SL(2, ℂ)` of compact support,
`periodise Γ Φ` is the function `hΓ ↦ ∑ γ, Φ (h γ)` on `G ⧸ Γ`. The sums are locally finite with a
bound on the number of terms uniform in `h`, they inherit continuity and smoothness in any
parameter, and their integrals over a fundamental domain unfold to integrals over the group.

## Main results

* `Hyperbolic.FrameFlow.exists_ncard_mul_mem_le`: the uniform bound on the number of terms.
* `Hyperbolic.FrameFlow.integral_periodise_mul`: unfolding of an integral over a fundamental domain.
* `Hyperbolic.FrameFlow.integral_periodise_smul_mul_periodise`: the correlation of two
  periodisations is a sum over `Γ` of integrals over the group.
* `Hyperbolic.FrameFlow.contDiffOn_periodise`: smoothness in a parameter.
* `Hyperbolic.FrameFlow.derivFun_periodise`: periodisation commutes with the Lie derivatives.
* `Hyperbolic.FrameFlow.setIntegral_periodise_sq_le`: the `L²` bound.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology Pointwise ContDiff Matrix.Norms.Elementwise

namespace Hyperbolic.FrameFlow

variable (Γ : Subgroup G)

/-- The periodisation `hΓ ↦ ∑ γ, Φ (h γ)` of a function on `SL(2, ℂ)`. -/
def periodise (Φ : G → ℝ) (q : G ⧸ Γ) : ℝ :=
  Quotient.liftOn' q (fun h => ∑' γ : Γ, Φ (h * γ)) fun a b hab => by
    have hmem : a⁻¹ * b ∈ Γ := QuotientGroup.leftRel_apply.1 hab
    rw [← (Equiv.mulLeft (⟨a⁻¹ * b, hmem⟩ : Γ)).tsum_eq fun γ : Γ => Φ (a * γ)]
    simp [mul_assoc]

/-- The periodisation at a coset is the sum over the coset. -/
lemma periodise_mk (Φ : G → ℝ) (h : G) :
    periodise Γ Φ (h : G ⧸ Γ) = ∑' γ : Γ, Φ (h * γ) := rfl

/-- Periodising a left translate gives the translated periodisation. -/
lemma periodise_smul (Φ : G → ℝ) (a : G) (q : G ⧸ Γ) :
    periodise Γ Φ (a • q) = periodise Γ (fun g => Φ (a * g)) q := by
  induction q using QuotientGroup.induction_on with
  | _ h => simp [periodise_mk, mul_assoc]

/-- A function on the quotient factors out of a periodisation. -/
lemma periodise_mul_comp_mk (Φ : G → ℝ) (ψ : G ⧸ Γ → ℝ) (q : G ⧸ Γ) :
    periodise Γ (fun g => Φ g * ψ (g : G ⧸ Γ)) q = periodise Γ Φ q * ψ q := by
  induction q using QuotientGroup.induction_on with
  | _ h =>
    rw [periodise_mk, periodise_mk, ← tsum_mul_right]
    refine tsum_congr fun γ => ?_
    rw [QuotientGroup.mk_mul_of_mem h γ.2]

variable [DiscreteTopology Γ]

/-- Only finitely many elements of a discrete subgroup lie in a compact set. -/
lemma finite_setOf_mem {C : Set G} (hC : IsCompact C) : {γ : Γ | (γ : G) ∈ C}.Finite :=
  ((Subgroup.isClosed_of_discrete (H := Γ)).isClosedEmbedding_subtypeVal.isCompact_preimage
    hC).finite_of_discrete

/-- Only finitely many translates by `Γ` of a compact set meet another one. -/
lemma finite_setOf_exists_mul_mem {C K : Set G} (hC : IsCompact C) (hK : IsCompact K) :
    {γ : Γ | ∃ h ∈ C, h * γ ∈ K}.Finite := by
  refine (finite_setOf_mem Γ (hC.inv.mul hK)).subset ?_
  rintro γ ⟨h, hh, hγ⟩
  exact ⟨h⁻¹, Set.inv_mem_inv.2 hh, h * γ, hγ, inv_mul_cancel_left h _⟩

/-- Only finitely many translates of a point by `Γ` lie in a compact set. -/
lemma finite_setOf_mul_mem {K : Set G} (hK : IsCompact K) (h : G) :
    {γ : Γ | h * γ ∈ K}.Finite :=
  (finite_setOf_exists_mul_mem Γ isCompact_singleton hK).subset fun _ hγ => ⟨h, rfl, hγ⟩

/-- A compact set contains a bounded number of translates of any point by `Γ`. -/
lemma exists_ncard_mul_mem_le {K : Set G} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ h : G, {γ : Γ | h * γ ∈ K}.ncard ≤ N := by
  have hfin := finite_setOf_exists_mul_mem Γ hK hK
  refine ⟨{γ : Γ | ∃ h ∈ K, h * γ ∈ K}.ncard, fun h => ?_⟩
  rcases eq_empty_or_nonempty {γ : Γ | h * γ ∈ K} with he | ⟨γ₀, hγ₀⟩
  · simp [he]
  · refine ncard_le_ncard_of_injOn (fun γ => γ₀⁻¹ * γ) (fun γ hγ => ⟨h * γ₀, hγ₀, ?_⟩)
      (fun _ _ _ _ e => mul_left_cancel e) hfin
    simpa [mul_assoc] using hγ

/-- The bound on the number of terms is uniform over translates by two compact sets. -/
lemma exists_ncard_translate_mem_le {A B K : Set G} (hA : IsCompact A) (hB : IsCompact B)
    (hK : IsCompact K) :
    ∃ N : ℕ, ∀ a ∈ A, ∀ b ∈ B, ∀ h : G, {γ : Γ | a * (h * γ) * b ∈ K}.ncard ≤ N := by
  have hC : IsCompact (A⁻¹ * K * B⁻¹) := (hA.inv.mul hK).mul hB.inv
  obtain ⟨N, hN⟩ := exists_ncard_mul_mem_le Γ hC
  refine ⟨N, fun a ha b hb h => (ncard_le_ncard (fun γ hγ => ?_)
    (finite_setOf_mul_mem Γ hC h)).trans (hN h)⟩
  refine ⟨a⁻¹ * (a * (h * γ) * b), ⟨a⁻¹, Set.inv_mem_inv.2 ha, _, hγ, rfl⟩, b⁻¹,
    Set.inv_mem_inv.2 hb, ?_⟩
  group

variable {Γ}

omit [DiscreteTopology Γ] in
/-- The sum defining a periodisation is a finite one. -/
lemma periodise_eq_sum {Φ : G → ℝ} {h : G} {s : Finset Γ}
    (hs : ∀ γ : Γ, Φ (h * γ) ≠ 0 → γ ∈ s) :
    periodise Γ Φ (h : G ⧸ Γ) = ∑ γ ∈ s, Φ (h * γ) := by
  rw [periodise_mk]
  exact tsum_eq_sum fun γ hγ => by_contra fun hne => hγ (hs γ hne)

/-- The sum defining a periodisation of a compactly supported function converges. -/
lemma summable_periodise {Φ : G → ℝ} (hΦ : HasCompactSupport Φ) (h : G) :
    Summable fun γ : Γ => Φ (h * γ) :=
  summable_of_hasFiniteSupport
    ((finite_setOf_mul_mem Γ hΦ h).subset fun _ hγ => subset_tsupport Φ hγ)

/-- A periodisation is bounded by the number of terms times the bound of the function. -/
lemma abs_periodise_le {Φ : G → ℝ} {K : Set G} {M : ℝ} {N : ℕ} (hM : 0 ≤ M)
    (hK : IsCompact K) (hsupp : Function.support Φ ⊆ K) (hΦ : ∀ g, |Φ g| ≤ M)
    (hN : ∀ h : G, {γ : Γ | h * γ ∈ K}.ncard ≤ N) (q : G ⧸ Γ) :
    |periodise Γ Φ q| ≤ N * M := by
  induction q using QuotientGroup.induction_on with
  | _ h =>
    have hfin := finite_setOf_mul_mem Γ hK h
    rw [periodise_eq_sum (s := hfin.toFinset) fun γ hγ => hfin.mem_toFinset.2 (hsupp hγ)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ M
      fun γ _ => hΦ _).trans ?_)
    rw [nsmul_eq_mul, ← ncard_eq_toFinset_card _ hfin]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hN h)) hM

/-- A periodisation is bounded. -/
lemma exists_abs_periodise_le {Φ : G → ℝ} (hc : Continuous Φ) (hΦ : HasCompactSupport Φ) :
    ∃ M : ℝ, ∀ q : G ⧸ Γ, |periodise Γ Φ q| ≤ M := by
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hΦ
  obtain ⟨N, hN⟩ := exists_ncard_mul_mem_le Γ hΦ
  exact ⟨N * M, abs_periodise_le ((norm_nonneg _).trans (hM 1)) hΦ (subset_tsupport Φ)
    (fun g => by simpa using hM g) hN⟩

/-- Near each point of a continuous path in the group finitely many terms suffice. -/
lemma exists_finset_periodise_eq {X : Type*} [TopologicalSpace X] {U : Set X} {σ : X → G}
    (hσ : ContinuousOn σ U) {Φ : G → ℝ} (hΦ : HasCompactSupport Φ) {x₀ : X} (hx₀ : x₀ ∈ U) :
    ∃ s : Finset Γ, (∀ γ : Γ, σ x₀ * γ ∈ tsupport Φ → γ ∈ s) ∧
      ∀ᶠ x in 𝓝[U] x₀, periodise Γ Φ (σ x : G ⧸ Γ) = ∑ γ ∈ s, Φ (σ x * γ) := by
  haveI := locallyCompactSpace_G
  obtain ⟨C, hC, hCn⟩ := exists_compact_mem_nhds (σ x₀)
  have hfin := finite_setOf_exists_mul_mem Γ hC hΦ
  refine ⟨hfin.toFinset,
    fun γ hγ => hfin.mem_toFinset.2 ⟨σ x₀, mem_of_mem_nhds hCn, hγ⟩, ?_⟩
  filter_upwards [(hσ x₀ hx₀).tendsto hCn] with x hx
  exact periodise_eq_sum fun γ hγ => hfin.mem_toFinset.2 ⟨σ x, hx, subset_tsupport Φ hγ⟩

/-- If all translates of a compactly supported function are smooth in a parameter, so is the
periodisation. -/
theorem contDiffOn_periodise {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}
    {σ : X → G} (hσ : ContinuousOn σ U) {Φ : G → ℝ} (hΦ : HasCompactSupport Φ)
    {n : WithTop ℕ∞} (hd : ∀ h : G, ContDiffOn ℝ n (fun x => Φ (σ x * h)) U) (h : G) :
    ContDiffOn ℝ n (fun x => periodise Γ Φ ((σ x * h : G) : G ⧸ Γ)) U := by
  intro x₀ hx₀
  obtain ⟨s, -, hs⟩ := exists_finset_periodise_eq (Γ := Γ) (σ := fun x => σ x * h)
    (hσ.mul continuousOn_const) hΦ hx₀
  have hsum : ContDiffWithinAt ℝ n (fun x => ∑ γ ∈ s, Φ (σ x * h * γ)) U x₀ :=
    ContDiffWithinAt.sum fun γ _ => by
      simpa [mul_assoc] using hd (h * γ) x₀ hx₀
  exact hsum.congr_of_eventuallyEq hs (hs.self_of_nhdsWithin hx₀)

/-- The periodisation of a continuous compactly supported function is continuous. -/
theorem continuous_periodise {Φ : G → ℝ} (hc : Continuous Φ) (hΦ : HasCompactSupport Φ) :
    Continuous (periodise Γ Φ) := by
  refine (QuotientGroup.isQuotientMap_mk Γ).continuous_iff.2
    (continuous_iff_continuousAt.2 fun h => ?_)
  obtain ⟨s, -, hs⟩ := exists_finset_periodise_eq (Γ := Γ) (σ := id) continuousOn_id hΦ
    (mem_univ h)
  rw [nhdsWithin_univ] at hs
  exact (continuous_finsetSum s fun γ _ => hc.comp (continuous_mul_const _)).continuousAt.congr
    (hs.mono fun x hx => hx.symm)

section Smooth

/-- A function with smooth orbit functions is continuous. -/
lemma continuous_of_mem_smoothFunctions_group {Φ : G → ℝ} (hΦ : Φ ∈ smoothFunctions G) :
    Continuous Φ := by
  have h : Continuous (orbitFun Φ (1 : G) ∘ fun g : G => (g⁻¹ : G).1) :=
    (hΦ 1).continuousOn.comp_continuous (continuous_subtype_val.comp continuous_inv)
      fun g => coe_mem_posDet g⁻¹
  exact h.congr fun g => by simp only [Function.comp_apply, orbitFun, nrm_coe, inv_inv, smul_eq_mul, mul_one]

/-- The inverse of the scaled matrix depends continuously on the matrix. -/
lemma continuousOn_nrm_inv : ContinuousOn (fun A => (nrm A)⁻¹) posDet :=
  continuous_inv.comp_continuousOn
    (Topology.IsInducing.subtypeVal.continuousOn_iff.2 contDiffOn_coe_nrm.continuousOn)

/-- The periodisation of a smooth compactly supported function is smooth. -/
theorem periodise_mem_smoothFunctions_of_mem {Φ : G → ℝ} (hΦ : HasCompactSupport Φ)
    (hd : Φ ∈ smoothFunctions G) : periodise Γ Φ ∈ smoothFunctions (G ⧸ Γ) := fun q => by
  induction q using QuotientGroup.induction_on with
  | _ h => exact contDiffOn_periodise continuousOn_nrm_inv hΦ (fun h' => hd h') h

/-- Lie derivatives do not enlarge the closed support. -/
lemma support_derivFun_subset (X₀ : Matrix (Fin 2) (Fin 2) ℂ) (Φ : G → ℝ) :
    Function.support (derivFun X₀ Φ) ⊆ tsupport Φ := fun g hg => by_contra fun hgs => hg <| by
  have h0 : orbitFun Φ g =ᶠ[𝓝 (1 : Matrix (Fin 2) (Fin 2) ℂ)] fun _ => (0 : ℝ) := by
    have hc : ContinuousAt (fun A => (nrm A)⁻¹ * g) (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      (continuousOn_nrm_inv.continuousAt (isOpen_posDet.mem_nhds one_mem_posDet)).mul
        continuousAt_const
    have hopen : (tsupport Φ)ᶜ ∈ 𝓝 ((nrm (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ * g) :=
      (isClosed_tsupport Φ).isOpen_compl.mem_nhds (by simpa using hgs)
    filter_upwards [hc.preimage_mem_nhds hopen] with A hA
    exact image_eq_zero_of_notMem_tsupport (f := Φ) hA
  simp [derivFun, h0.fderiv_eq]

/-- Lie derivatives of a compactly supported function are compactly supported. -/
lemma hasCompactSupport_derivFun (X₀ : Matrix (Fin 2) (Fin 2) ℂ) {Φ : G → ℝ}
    (hΦ : HasCompactSupport Φ) : HasCompactSupport (derivFun X₀ Φ) :=
  hΦ.mono' (support_derivFun_subset X₀ Φ)

/-- Periodisation commutes with the Lie derivatives. -/
theorem derivFun_periodise (X₀ : Matrix (Fin 2) (Fin 2) ℂ) {Φ : G → ℝ}
    (hΦ : HasCompactSupport Φ) (hd : Φ ∈ smoothFunctions G) :
    derivFun X₀ (periodise Γ Φ) = periodise Γ (derivFun X₀ Φ) := by
  funext q
  induction q using QuotientGroup.induction_on with
  | _ h =>
    obtain ⟨s, hmem, hs⟩ := exists_finset_periodise_eq (Γ := Γ)
      (σ := fun A => (nrm A)⁻¹ * h) (continuousOn_nrm_inv.mul continuousOn_const) hΦ
      one_mem_posDet
    rw [nhdsWithin_eq_nhds.2 (isOpen_posDet.mem_nhds one_mem_posDet)] at hs
    have hev : orbitFun (periodise Γ Φ) ((h : G ⧸ Γ)) =ᶠ[𝓝 (1 : Matrix (Fin 2) (Fin 2) ℂ)]
        ∑ γ ∈ s, orbitFun Φ (h * γ) := hs.mono fun A hA => by
      rw [Finset.sum_apply]
      simpa [orbitFun, smul_eq_mul, mul_assoc, ← MulAction.Quotient.smul_coe] using hA
    have hsum := HasFDerivAt.sum (u := s) fun (γ : Γ) _ =>
      hasFDerivAt_orbitFun hd (h * γ) one_mem_posDet
    have hfd := congrArg (fun L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ => L X₀) hsum.fderiv
    refine (congrArg (fun L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ => L X₀) hev.fderiv_eq).trans
      (hfd.trans ?_)
    refine (map_sum (AddMonoidHom.mk' (fun L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ => L X₀)
      fun _ _ => rfl) (fun γ : Γ => fderiv ℝ (orbitFun Φ (h * γ)) 1) s).trans ?_
    refine (periodise_eq_sum (Φ := derivFun X₀ Φ) fun γ hγ => hmem γ ?_).symm
    simpa using support_derivFun_subset X₀ Φ hγ

end Smooth

section Integral

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] {F : Set G}

/-- The integral of a periodisation over a fundamental domain is the integral over the group. -/
theorem setIntegral_periodise (hF : IsFundamentalDomain Γ.op F μ) {Φ : G → ℝ}
    (hc : Continuous Φ) (hΦ : HasCompactSupport Φ) :
    ∫ g in F, periodise Γ Φ (g : G ⧸ Γ) ∂μ = ∫ g, Φ g ∂μ := by
  haveI := locallyCompactSpace_G
  haveI := secondCountableTopology_G
  haveI := countable_of_discrete Γ
  haveI := isMulRightInvariant_of_isHaarMeasure μ
  haveI : Countable Γ.op := Function.Injective.countable Γ.equivOp.symm.injective
  have hint := hc.integrable_of_hasCompactSupport (μ := μ) hΦ
  rw [hF.integral_eq_tsum'' Φ hint, ← integral_tsum]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    show periodise Γ Φ (g : G ⧸ Γ) = ∑' γ : Γ.op, Φ (γ • g)
    rw [periodise_mk, ← Γ.equivOp.symm.tsum_eq fun γ : Γ => Φ (g * γ)]
    rfl
  · exact fun γ => (hc.comp (continuous_mul_const _)).aestronglyMeasurable
  · rw [← hF.lintegral_eq_tsum'' fun g => ‖Φ g‖ₑ]
    exact hint.2.ne

/-- An integral over a fundamental domain against a periodisation unfolds to the group. -/
theorem integral_periodise_mul (hF : IsFundamentalDomain Γ.op F μ) {Φ : G → ℝ}
    (hc : Continuous Φ) (hΦ : HasCompactSupport Φ) {ψ : G ⧸ Γ → ℝ} (hψ : Continuous ψ) :
    ∫ g in F, periodise Γ Φ (g : G ⧸ Γ) * ψ (g : G ⧸ Γ) ∂μ =
      ∫ g, Φ g * ψ (g : G ⧸ Γ) ∂μ := by
  simp only [← periodise_mul_comp_mk]
  exact setIntegral_periodise μ hF (hc.mul (hψ.comp continuous_quotient_mk'))
    hΦ.mul_right

/-- The correlation of two periodisations is the sum over `Γ` of correlations on the group. -/
theorem integral_periodise_smul_mul_periodise (hF : IsFundamentalDomain Γ.op F μ)
    {Φ Ψ : G → ℝ} (hcΦ : Continuous Φ) (hΦ : HasCompactSupport Φ) (hcΨ : Continuous Ψ)
    (hΨ : HasCompactSupport Ψ) (a : G) :
    Summable (fun γ : Γ => ∫ g, Φ (a * g * γ) * Ψ g ∂μ) ∧
      ∫ g in F, periodise Γ Φ (a • (g : G ⧸ Γ)) * periodise Γ Ψ (g : G ⧸ Γ) ∂μ =
        ∑' γ : Γ, ∫ g, Φ (a * g * γ) * Ψ g ∂μ := by
  haveI := locallyCompactSpace_G
  haveI := secondCountableTopology_G
  have hC : IsCompact ((a * ·) '' tsupport Ψ) := hΨ.image (continuous_const_mul a)
  have hfin := finite_setOf_exists_mul_mem Γ hC hΦ
  have hzero : ∀ γ ∉ hfin.toFinset, ∀ g, Φ (a * g * γ) * Ψ g = 0 := fun γ hγ g =>
    mul_eq_zero.2 <| (em (Ψ g = 0)).elim Or.inr fun hg => Or.inl <| by_contra fun h0 =>
      hγ (hfin.mem_toFinset.2 ⟨a * g, ⟨g, subset_tsupport Ψ hg, rfl⟩, subset_tsupport Φ h0⟩)
  have hzero' : ∀ γ ∉ hfin.toFinset, ∫ g, Φ (a * g * γ) * Ψ g ∂μ = 0 := fun γ hγ => by
    simp only [hzero γ hγ, integral_zero]
  refine ⟨summable_of_ne_finset_zero hzero', ?_⟩
  have hcP : Continuous fun q : G ⧸ Γ => periodise Γ Φ (a • q) :=
    (continuous_periodise hcΦ hΦ).comp (continuous_const_smul a)
  rw [tsum_eq_sum hzero']
  calc ∫ g in F, periodise Γ Φ (a • (g : G ⧸ Γ)) * periodise Γ Ψ (g : G ⧸ Γ) ∂μ
      = ∫ g in F, periodise Γ Ψ (g : G ⧸ Γ) * periodise Γ Φ (a • (g : G ⧸ Γ)) ∂μ := by
        simp only [mul_comm]
    _ = ∫ g, Ψ g * periodise Γ Φ (a • (g : G ⧸ Γ)) ∂μ :=
        integral_periodise_mul μ hF hcΨ hΨ hcP
    _ = ∫ g, ∑ γ ∈ hfin.toFinset, Φ (a * g * γ) * Ψ g ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun g => by
          show Ψ g * periodise Γ Φ ((a * g : G) : G ⧸ Γ) = _
          rw [periodise_mk, ← tsum_mul_left, tsum_congr fun γ : Γ => mul_comm (Ψ g) _]
          exact tsum_eq_sum fun γ hγ => hzero γ hγ g)
    _ = ∑ γ ∈ hfin.toFinset, ∫ g, Φ (a * g * γ) * Ψ g ∂μ :=
        integral_finsetSum _ fun γ _ => Continuous.integrable_of_hasCompactSupport
          ((hcΦ.comp (by fun_prop)).mul hcΨ) hΨ.mul_left

/-- The `L²` norm of a periodisation is bounded by the number of terms and that of the function. -/
theorem setIntegral_periodise_sq_le (hF : IsFundamentalDomain Γ.op F μ) (hF' : μ F ≠ ⊤)
    {Φ : G → ℝ} (hc : Continuous Φ) (hΦ : HasCompactSupport Φ) {N : ℕ}
    (hN : ∀ h : G, {γ : Γ | h * γ ∈ tsupport Φ}.ncard ≤ N) :
    ∫ g in F, periodise Γ Φ (g : G ⧸ Γ) ^ 2 ∂μ ≤ N * ∫ g, Φ g ^ 2 ∂μ := by
  haveI := locallyCompactSpace_G
  haveI := secondCountableTopology_G
  have hsq : HasCompactSupport fun g => Φ g ^ 2 :=
    hΦ.comp_left (g := fun x : ℝ => x ^ 2) (zero_pow two_ne_zero)
  have hint : ∀ {f : G ⧸ Γ → ℝ}, Continuous f → ∀ M, (∀ q, |f q| ≤ M) →
      IntegrableOn (fun g : G => f (g : G ⧸ Γ)) F μ := fun hf M hM =>
    ⟨(hf.comp continuous_quotient_mk').aestronglyMeasurable,
      HasFiniteIntegral.restrict_of_bounded M hF'.lt_top
        (Filter.Eventually.of_forall fun g => hM _)⟩
  obtain ⟨M₁, hM₁⟩ := exists_abs_periodise_le (Γ := Γ) hc hΦ
  obtain ⟨M₂, hM₂⟩ := exists_abs_periodise_le (Γ := Γ) (hc.pow 2) hsq
  calc ∫ g in F, periodise Γ Φ (g : G ⧸ Γ) ^ 2 ∂μ
      ≤ ∫ g in F, N * periodise Γ (fun x => Φ x ^ 2) (g : G ⧸ Γ) ∂μ := by
        refine integral_mono (hint ((continuous_periodise hc hΦ).pow 2) (M₁ ^ 2) fun q => ?_)
          ((hint (continuous_periodise (hc.pow 2) hsq) M₂ hM₂).const_mul _) fun h => ?_
        · rw [Pi.pow_apply, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM₁ q) 2
        · have hfin := finite_setOf_mul_mem Γ hΦ h
          rw [periodise_eq_sum (s := hfin.toFinset)
              fun γ hγ => hfin.mem_toFinset.2 (subset_tsupport Φ hγ),
            periodise_eq_sum (s := hfin.toFinset) (Φ := fun x => Φ x ^ 2)
              fun γ hγ => hfin.mem_toFinset.2 (subset_tsupport Φ (by simpa using hγ))]
          refine sq_sum_le_card_mul_sum_sq.trans
            (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          rw [← ncard_eq_toFinset_card _ hfin]
          exact_mod_cast hN h
    _ = _ := by rw [integral_const_mul, setIntegral_periodise μ hF (Φ := fun x => Φ x ^ 2) (hc.pow 2) hsq]

/-- The integral of a periodisation for the quotient measure is the integral over the group. -/
theorem integral_map_mk_periodise [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    (hF : IsFundamentalDomain Γ.op F μ) {Φ : G → ℝ} (hc : Continuous Φ)
    (hΦ : HasCompactSupport Φ) :
    ∫ q, periodise Γ Φ q ∂((μ.restrict F).map (QuotientGroup.mk : G → G ⧸ Γ)) = ∫ g, Φ g ∂μ := by
  have hm : Measurable (QuotientGroup.mk : G → G ⧸ Γ) := continuous_quotient_mk'.measurable
  rw [integral_map hm.aemeasurable (continuous_periodise hc hΦ).aestronglyMeasurable]
  exact setIntegral_periodise μ hF hc hΦ

end Integral

end Hyperbolic.FrameFlow
