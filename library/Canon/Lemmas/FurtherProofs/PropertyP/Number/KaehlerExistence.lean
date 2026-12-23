/-
Existence of anti-self-dual connections over Kähler manifolds of complex dimension two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Puncture
import Canon.Lemmas.FurtherProofs.PropertyP.Number.ComplexIteration
import Canon.Lemmas.FurtherProofs.PropertyP.Number.ComplexLimit
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Laplace
import Canon.Lemmas.FurtherProofs.PropertyP.Number.PoleExistence
import Canon.Lemmas.FurtherProofs.PropertyP.Number.SliceLimit
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.FarOut
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Translations

/-!
# Existence of anti-self-dual connections over Kähler manifolds

Let the ends of a framed four-manifold with a Kähler form have translations, and suppose that a
bound for the energy of a twisted connection bounds all functions by their covariant derivatives.
Then a connection whose self-dual curvature is a multiple of the Kähler form with compact support
has an anti-self-dual transform under a bounded complex gauge transformation: its energy remains
bounded along the way, because it is the sum of the charge and of the square of the self-dual
curvature.

## Main results

* `FurtherProofs.PropertyP.exists_hasLaplaceBound`: the Laplace equation.
* `FurtherProofs.PropertyP.exists_isSolution_isComplexGauge`: existence.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] [Fintype G]
  {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ} {A A₀ : Fin 4 → M → ℍ[ℝ]} {X : Type*}
  {κ : X → Measure M}

omit [Fintype G] in
/-- **The energy** of a connection which differs from another one by a test form. -/
theorem integral_energyDensity_eq_of_isTestForm (hA₀ : IsConnection I q A₀)
    (hE : Integrable (energyDensity he A₀) (frameVolume e)) {w : M → FormSpace}
    (hw : IsTestForm I q w)
    (hF : MemLp (selfDualForm (selfDualCurvature he (A₀ + components w))) 2 (frameVolume e)) :
    Integrable (energyDensity he (A₀ + components w)) (frameVolume e) ∧
      ∫ x, energyDensity he (A₀ + components w) x ∂frameVolume e =
        ∫ x, ‖selfDualForm (selfDualCurvature he (A₀ + components w)) x‖ ^ 2 ∂frameVolume e +
          2 * ∫ x, chargeDensity he A₀ x ∂frameVolume e := by
  set A := A₀ + components w
  have hA : IsConnection I q A := hA₀.add hw.isConnection
  have h1 := integral_chargeDensity_sub_eq_zero he (fun i => (hA₀ i).1) (fun i => (hA₀ i).2.1)
    (fun i => (hA i).1) (fun i => (hA i).2.1) fun i => by
      have h2 : (fun x => A i x - A₀ i x) = components w i :=
        funext fun x => add_sub_cancel_left _ _
      rw [h2]
      exact (isTestForm_iff.1 hw i).hasCompactSupport
  have h2 : Integrable (chargeDensity he A₀) (frameVolume e) :=
    hE.mono' hA₀.continuous_chargeDensity.aestronglyMeasurable
      (ae_of_all _ fun x => abs_chargeDensity_le he A₀ x)
  have h3 : Integrable (chargeDensity he A) (frameVolume e) :=
    (h1.1.add h2).congr (ae_of_all _ fun x => sub_add_cancel _ _)
  have h4 : ∫ x, chargeDensity he A x ∂frameVolume e = ∫ x, chargeDensity he A₀ x ∂frameVolume e :=
    sub_eq_zero.1 ((integral_sub h3 h2).symm.trans h1.2)
  have h5 : energyDensity he A = fun x => ‖selfDualForm (selfDualCurvature he A) x‖ ^ 2 +
      2 * chargeDensity he A x := funext fun x => by
    rw [energyDensity_eq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ (n := 3)]
    simp [selfDualForm]
  have h6 := (memLp_two_iff_integrable_sq_norm hF.1).1 hF
  rw [h5, ← h4, ← integral_const_mul]
  exact ⟨h6.add (h3.const_mul 2), integral_add h6 (h3.const_mul 2)⟩

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [Fintype G] in
/-- Estimates and small errors give solutions of the Laplace equation. -/
theorem hasLaplaceBound_of_apriori {K₀ : ℝ≥0} (hA : IsConnection I q A)
    (hK : ∀ f, IsTwistedTest I q f →
      (∀ y, ‖f y‖ₑ ≤ K₀ * sourceNorm (frameVolume e) κ (covLaplacian he A f)) ∧
      fieldNorm (frameVolume e) κ (covForm e A f) ≤
        K₀ * sourceNorm (frameVolume e) κ (covLaplacian he A f))
    (hd : ∀ r, IsTwistedTest I q r → ∀ δ : ℝ≥0∞, 0 < δ → ∃ f, IsTwistedTest I q f ∧
      sourceNorm (frameVolume e) κ (fun x => covLaplacian he A f x - r x) ≤ δ) :
    HasLaplaceBound he κ q A (2 * K₀) := by
  intro r n ε hr hn hε hrn
  obtain ⟨f, hf, hfr⟩ := hd r hr (min ε n : ℝ≥0) (ENNReal.coe_pos.2 (lt_min hε hn))
  have hc : Continuous (covLaplacian he A f) :=
    (contMDiff_covLaplacian he (fun i => (hA i).1) hf.contMDiff).continuous
  have h2 : sourceNorm (frameVolume e) κ (covLaplacian he A f) ≤ (2 * n : ℝ≥0) := by
    have h3 := sourceNorm_add_le (μ := frameVolume e) (κ := κ)
      (hc.sub hr.contMDiff.continuous) hr.contMDiff.continuous
    rw [sub_add_cancel] at h3
    refine h3.trans ((add_le_add (hfr.trans (ENNReal.coe_le_coe.2 (min_le_right _ _)))
      hrn).trans_eq ?_)
    push_cast
    ring
  have h5 : (K₀ : ℝ≥0∞) * sourceNorm (frameVolume e) κ (covLaplacian he A f) ≤
      (2 * K₀ * n : ℝ≥0) := (mul_le_mul_right h2 _).trans_eq (by push_cast; ring)
  obtain ⟨h3, h4⟩ := hK f hf
  refine ⟨f, hf, hfr.trans (ENNReal.coe_le_coe.2 (min_le_left _ _)), fun y => ?_, ?_⟩
  · have h6 := (h3 y).trans h5
    rw [enorm_eq_nnnorm, ENNReal.coe_le_coe] at h6
    exact_mod_cast h6
  · exact (h4.trans h5).trans_eq (ENNReal.coe_mul _ _)

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [Fintype G] in
/-- Functions with compact support are right sides of Laplace equations. -/
theorem IsKernelFamily.sourceNorm_ne_top_of_hasCompactSupport {C : ℝ≥0}
    (hκ : IsKernelFamily he κ C) {V : Type*} [NormedAddCommGroup V] {f : M → V} (hf : Continuous f)
    (hfc : HasCompactSupport f) : sourceNorm (frameVolume e) κ f ≠ ⊤ := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf
  have h1 : eLpNorm f 2 (frameVolume e) ≠ ⊤ := (hf.memLp_of_hasCompactSupport hfc).2.ne
  have h2 : ∀ x, eLpNorm f 1 (κ x) ≤ C * ENNReal.ofReal B := fun x => by
    refine (eLpNorm_le_of_ae_bound (ae_of_all _ hB)).trans (mul_le_mul_left ?_ _)
    simpa using hκ.measure_univ_le x
  exact (max_lt h1.lt_top ((iSup_le h2).trans_lt (by finiteness))).ne

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The second derivatives of the time are bounded on manifolds whose ends have translations. -/
theorem HasTranslations.exists_frameDeriv_frameDeriv_le {τ : M → ℝ} (h : HasTranslations e τ)
    (he : IsLocalFrameOn I E ∞ e univ) (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hc : IsCompact {x | τ x ≤ 1}) :
    ∃ B : ℝ, ∀ x i, |frameDeriv e i (frameDeriv e i τ) x| ≤ B := by
  have h1 : ∀ {f : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ f → ∀ i, ContMDiff I 𝓘(ℝ) ∞ (frameDeriv e i f) :=
    fun hf i => contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) hf
  choose B hB using fun i =>
    hc.exists_bound_of_continuousOn (h1 (h1 hτ i) i).continuous.continuousOn
  refine ⟨∑ i, |B i|, fun x i => ?_⟩
  have h2 : B i ≤ ∑ i, |B i| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |B i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
  rcases le_or_gt (τ x) 1 with hx | hx
  · exact (hB i x hx).trans h2
  obtain ⟨σ, hσ, hσs, hσt⟩ := h (τ x - 1) (by linarith)
  obtain ⟨z, hz, rfl⟩ := hσt x (by linarith)
  have h3 : ∀ {f g : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ f → (∀ y, 0 < τ y → f (σ y) = g y) →
      ∀ y, 0 < τ y → frameDeriv e i f (σ y) = frameDeriv e i g y := fun {f g} hf hfg y hy => by
    have h4 : f ∘ σ =ᶠ[𝓝 y] g := by
      filter_upwards [(isOpen_lt continuous_const hτ.continuous).mem_nhds hy] with w hw
      exact hfg w hw
    rw [← hσ.frameDeriv_comp (hσs y hy).1 i (hf.mdifferentiableAt (by simp))]
    unfold frameDeriv
    rw [h4.mfderiv_eq]
    rfl
  have h4 : ∀ y, 0 < τ y → frameDeriv e i τ (σ y) = frameDeriv e i τ y := fun y hy => by
    rw [h3 hτ (fun y hy => (hσs y hy).2) y hy, frameDeriv_fun_add e i
      (hτ.mdifferentiableAt (by simp)) mdifferentiableAt_const, frameDeriv_fun_const, add_zero]
  rw [h3 (h1 hτ i) h4 z hz]
  exact (hB i z (show τ z ≤ 1 by linarith [(hσs z hz).2])).trans h2

section Existence

variable (ht : IsTwist e q) {s : M → ℍ[ℝ]} (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s)
  (hs2 : ∀ x, s x * s x = -1) (hsG : ∀ (g : G) x, s (g • x) = s x)
  (h0 : ∀ x, leftCommutator he s x = 0) {τ : M → ℝ} (hτ : IsExhaustion e τ)
  (hτG : ∀ (g : G) x, τ (g • x) = τ x)
  (hgap : ∀ b : ℝ, ∃ C₀ : ℝ≥0, ∀ A, IsConnection I q A →
    Integrable (energyDensity he A) (frameVolume e) →
      ∫ x, energyDensity he A x ∂frameVolume e ≤ b → HasGap (I := I) e q A C₀)
  (hA₀ : IsConnection I q A₀) (hE₀ : Integrable (energyDensity he A₀) (frameVolume e))
  (hF : HasCompactSupport (selfDualForm (selfDualCurvature he A₀)))

include ht hs2 hτ hτG hgap hA₀ hE₀ hF in
/-- **The Laplace equation** for all connections with bounded self-dual curvature which differ by
test forms: the charge bounds the energy. -/
theorem exists_hasLaplaceBound {N : ℝ≥0} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (hτ2 : ∃ B : ℝ, ∀ x i, |frameDeriv e i (frameDeriv e i τ) x| ≤ B) {C : ℝ≥0}
    (hκ : IsKernelFamily he κ C) (n : ℝ≥0) : ∃ K : ℝ≥0, 1 ≤ K ∧ ∀ w φ, IsTestForm I q w →
      HasKaehlerCurvature he s (A₀ + components w) φ → sourceNorm (frameVolume e) κ φ ≤ n →
        HasLaplaceBound he κ q (A₀ + components w) K ∧
        HasGap (I := I) e q (A₀ + components w) K ∧
        Integrable (energyDensity he (A₀ + components w)) (frameVolume e) := by
  set b : ℝ := n ^ 2 + |2 * ∫ x, chargeDensity he A₀ x ∂frameVolume e|
  have hb0 : 0 ≤ b := by positivity
  obtain ⟨C₀, hC₀⟩ := hgap b
  obtain ⟨K₀, hK₀⟩ := hκ.exists_apriori hN q C₀ (√b).toNNReal
  refine ⟨2 * max (max K₀ C₀) 1, one_le_two.trans (le_mul_of_one_le_right zero_le_two
    (le_max_right _ _)), fun w φ hw hφ hφn => ?_⟩
  have hA := hA₀.add hw.isConnection
  have h1 : eLpNorm (selfDualForm (selfDualCurvature he (A₀ + components w))) 2 (frameVolume e) ≤
      n := by
    refine (eLpNorm_congr_norm_ae (ae_of_all _ fun x => ?_)).trans_le (sourceNorm_le_iff.1 hφn).1
    rw [hφ x, norm_formLeft, norm_eq_one_of_mul_self (hs2 x), one_mul, norm_functionForm]
  have h2 : MemLp (selfDualForm (selfDualCurvature he (A₀ + components w))) 2 (frameVolume e) :=
    ⟨(hw.selfDualForm ht hA₀ hF).contMDiff.continuous.aestronglyMeasurable,
      h1.trans_lt ENNReal.coe_lt_top⟩
  rw [eLpNorm_two_eq_ofReal_sqrt h2, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff n.coe_nonneg, Real.sqrt_le_left n.coe_nonneg] at h1
  obtain ⟨h3, h4⟩ := integral_energyDensity_eq_of_isTestForm hA₀ hE₀ hw h2
  have h5 := h4.trans_le (add_le_add h1 (le_abs_self _))
  have h6 := hC₀ _ hA h3 h5
  refine ⟨hasLaplaceBound_of_apriori hA (fun f hf => ?_) fun r hr δ hδ =>
    exists_sourceNorm_covLaplacian_sub_le ht hN hκ hτ hτG hτ2 hA h6 hr hδ, fun φ hφ =>
      (h6 φ hφ).trans ?_, h3⟩
  · obtain ⟨h7, h8⟩ := hK₀ hA h6 h3
      (by rwa [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt hb0]) hf
    have h9 : K₀ ≤ max (max K₀ C₀) 1 := (le_max_left _ _).trans (le_max_left _ _)
    exact ⟨fun y => (h7 y).trans (by gcongr), h8.trans (by gcongr)⟩
  · have h9 : C₀ ≤ 2 * max (max K₀ C₀) 1 := ((le_max_right _ _).trans (le_max_left _ _)).trans
      (le_mul_of_one_le_left zero_le one_le_two)
    gcongr

include ht hs hs2 hsG h0 hτ hτG hgap hA₀ hE₀ hF

/-- **Existence of anti-self-dual connections** over Kähler manifolds: a bounded connection whose
self-dual curvature is a multiple of the Kähler form, with compact support, has an anti-self-dual
transform under a bounded complex gauge transformation. -/
theorem exists_isSolution_isComplexGauge (hE : finrank ℝ E = 4) (h : HasTranslations e τ)
    {R : ℝ} (hR : ∀ i x, ‖A₀ i x‖ ≤ R) {φ₀ : M → ℍ[ℝ]} (hφ₀ : HasKaehlerCurvature he s A₀ φ₀) :
    ∃ A p r, IsSolution he (0 : Perturbation (I := I) e q) A ∧ IsNear e A A₀ ∧
      IsComplexGauge e s A A₀ p r ∧ IsTwisted q p ∧ IsTwisted q r ∧ ∃ K, ∀ x, ‖p x‖ ≤ K := by
  obtain ⟨N, hN⟩ := h.exists_structureFunction_le he (hτ.isCompact_le 1)
  have hN' : ∀ x i j k, |structureFunction he i j k x| ≤ N.toNNReal := fun x i j k =>
    (hN x i j k).trans (Real.le_coe_toNNReal N)
  obtain ⟨κ, C, hκ⟩ := h.exists_isKernelFamily he hτ.contMDiff.continuous (hτ.isCompact_le 1)
  obtain ⟨n, hn, hφn⟩ : ∃ n : ℝ≥0, 0 < n ∧ sourceNorm (frameVolume e) κ φ₀ ≤ n := by
    have h1 : A₀ + components (0 : M → FormSpace) = A₀ := add_zero A₀
    have h2 := HasKaehlerCurvature.isTwistedTest (φ := φ₀) ht hs hs2 hsG hA₀ hF
      (isComplexStep_zero e s q ht.ne_zero A₀).isTestForm (by rwa [h1])
    lift sourceNorm (frameVolume e) κ φ₀ to ℝ≥0 using
      hκ.sourceNorm_ne_top_of_hasCompactSupport h2.contMDiff.continuous h2.hasCompactSupport with n
    exact ⟨n + 1, by positivity, by exact_mod_cast le_self_add⟩
  obtain ⟨K, hK1, hK⟩ := exists_hasLaplaceBound ht hs2 hτ hτG hgap hA₀ hE₀ hF hN'
    (h.exists_frameDeriv_frameDeriv_le he hτ.contMDiff (hτ.isCompact_le 1)) hκ (n + 1)
  obtain ⟨ε, hε, hε1, hεK⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ ε ≤ 1 ∧ 2 ^ 12 * K ^ 2 * ε ≤ 1 :=
    ⟨min (2 ^ 12 * K ^ 2)⁻¹ 1, by positivity, min_le_right _ _, (mul_le_mul_right (min_le_left _ _)
      _).trans (mul_inv_cancel₀ (by positivity)).le⟩
  obtain ⟨w₁, p₁, t₁, φ₁, hw₁, ⟨R₁, hp₁⟩, hφ₁, hφ₁ε⟩ := exists_isComplexStep_le ht hs hs2 hsG h0 hA₀
    hF hK1 (fun w φ hw hφ hφn => (hK w φ hw hφ (hφn.trans (by exact_mod_cast le_self_add))).1) hn
      hφ₀ hφn hε
  set A₁ := A₀ + components w₁
  have hA₁ : IsConnection I q A₁ := hA₀.add hw₁.isTestForm.isConnection
  have hF₁ := (hw₁.isTestForm.selfDualForm ht hA₀ hF).hasCompactSupport
  have hadd : ∀ w, A₀ + components (w₁ + w) = A₁ + components w := fun w =>
    (add_assoc A₀ (components w₁) (components w)).symm
  obtain ⟨w, p, t, hseq⟩ := exists_seq_steps ht hs hs2 hsG h0 hA₁ hF₁ hK1 (fun w φ hw hφ hφn => by
    rw [← hadd] at hφ ⊢
    exact (hK _ φ (hw₁.isTestForm.add hw) hφ
      (hφn.trans (by exact_mod_cast hε1.trans le_add_self))).1) hε hεK hφ₁ hφ₁ε
  obtain ⟨-, hgap₁, hE₁⟩ := hK w₁ φ₁ hw₁.isTestForm hφ₁
    (hφ₁ε.trans (by exact_mod_cast hε1.trans le_add_self))
  obtain ⟨S, hS⟩ := h.exists_isSobolevPiece_univ he hE hτ
  obtain ⟨B, hB⟩ := hw₁.isTestForm.hasCompactSupport.exists_bound_of_continuous
    hw₁.isTestForm.contMDiff.continuous
  obtain ⟨D, hD⟩ := hF₁.exists_bound_of_continuous
    (hw₁.isTestForm.selfDualForm ht hA₀ hF).contMDiff.continuous
  have hR₁ : ∀ i x, ‖A₁ i x‖ ≤ R + B := fun i x => norm_add_le_of_le (hR i x)
    ((PiLp.norm_apply_le (w₁ x) i).trans (hB x))
  have hm : ∀ x, ‖deformationPotential he A₁ x‖ ≤ 64 * (N + (R + B)) := fun x =>
    norm_deformationPotential_le (hN x) fun i => hR₁ i x
  have hT : IsSliceBound he (0 : Perturbation (I := I) e q) A₁
      (max (max N.toNNReal (64 * (N + (R + B))).toNNReal) (max D.toNNReal K)) :=
    { structureFunction_le := fun x i j k => (hN' x i j k).trans
        (by exact_mod_cast le_max_of_le_left (le_max_left _ _))
      potential_le := fun x => (hm x).trans ((Real.le_coe_toNNReal _).trans
        (by exact_mod_cast le_max_of_le_left (le_max_right _ _)))
      curvature_le := fun i x => (PiLp.norm_apply_le (selfDualForm _ x) i.succ).trans
        ((hD x).trans ((Real.le_coe_toNNReal _).trans
          (by exact_mod_cast le_max_of_le_right (le_max_left _ _))))
      hasGap := fun φ hφ => (hgap₁ φ hφ).trans
        (by gcongr; exact le_max_of_le_right (le_max_right _ _))
      bound_le := zero_le }
  have hC1 : ∀ k : ℕ, 8 * (K * (ε / 2 ^ k)) ≤ 16 * (K * ε) / 2 ^ k := fun k => by
    rw [← mul_div_assoc K, ← mul_div_assoc]
    gcongr
    norm_num
  have hC2 : ∀ k : ℕ, ε / 2 ^ k ≤ 16 * (K * ε) / 2 ^ k := fun k => by
    gcongr
    exact (le_mul_of_one_le_left zero_le hK1).trans (le_mul_of_one_le_left zero_le (by norm_num))
  obtain ⟨J, v, hv, heq, hlim⟩ := exists_isSmoothJet_of_seq ht hA₁ hF₁
    (fun k => (hseq k).1.isTestForm) (fun k => (hseq k).2.2.2.1)
    (fun k => (hseq k).2.2.2.2.1.trans (ENNReal.coe_le_coe.2 (hC1 k)))
    (fun k => (hseq k).2.2.2.2.2.1.trans (ENNReal.coe_le_coe.2 (hC2 k)))
    (fun k => (hseq k).2.2.2.2.2.2.trans (ENNReal.coe_le_coe.2 (hC2 k))) hE hτ hS hT
  have hre : ∀ x i, (v x i).re = 0 := fun x i => (hv.isConnection i).2.1 x
  obtain ⟨p', t', hg, hp', ht'⟩ := exists_isComplexGauge_of_seq (fun i => (hA₁ i).1)
    (fun i => (hA₁ i).2.1) hs hs2 h0 (fun k => (hseq k).1.isComplexGauge) (fun k => (hseq k).2.1)
    (fun k x => ((hseq k).2.2.1 x).1) (fun k x => ((hseq k).2.2.1 x).2)
    (fun k => (hseq k).1.isTestForm.contMDiff.continuous) hv.contMDiff hre hlim
  have hC := hτ.isEmbedded he hS q
  obtain ⟨V, hV⟩ : ∃ V, ∀ x, ‖v x‖ ≤ V :=
    h.exists_norm_le_of_sliceEquation hτ.contMDiff.continuous hτ.isCompact_le hA₁ (R := 0)
      (fun x _ => hm x) (fun x _ => hD x) hv.contMDiff hv.isConnection
      ⟨hv.contMDiff.continuous.aestronglyMeasurable,
        (hv.eLpNorm_le hC).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top)⟩
      fun x _ => congrFun heq x
  have hsub : toForm (A₁ + components v - A₀) = w₁ + v := by
    rw [← hadd]
    funext x
    ext i : 1
    exact add_sub_cancel_left _ _
  have htw : ∀ {f : ℕ → M → ℍ[ℝ]} {g : M → ℍ[ℝ]}, (∀ k, IsTwisted q (f k)) →
      (∀ x, Tendsto (fun k => f k x) atTop (𝓝 (g x))) → IsTwisted q g := fun hf hfg a x =>
    tendsto_nhds_unique (hfg (a • x)) ((((hfg x).const_mul (q a)).mul_const (q a)⁻¹).congr
      fun k => (hf k a x).symm)
  have htp := htw (fun k => (hseq k).1.isTwisted_left) hp'
  have htt := htw (fun k => (hseq k).1.isTwisted_right) ht'
  have := isLocallyFiniteMeasure_frameVolume he
  refine ⟨A₁ + components v, _, _, hv.isSolution_add hA₁ hC hE₁ hN hR₁ heq,
    ⟨?_, B + V, fun x => ?_⟩, hg.trans hw₁.isComplexGauge hs2, ?_, ?_, 2 * R₁ + 2 * R₁,
    fun x => ?_⟩
  · rw [hsub]
    exact (hw₁.isTestForm.contMDiff.continuous.memLp_of_hasCompactSupport
      hw₁.isTestForm.hasCompactSupport).add ⟨hv.contMDiff.continuous.aestronglyMeasurable,
        hv.eLpNorm_two_le.trans_lt enorm_lt_top⟩
  · rw [hsub]
    exact norm_add_le_of_le (hB x) (hV x)
  · exact (htp.mul ht.ne_zero hw₁.isTwisted_left).sub (htt.mul ht.ne_zero hw₁.isTwisted_right)
  · exact (htp.mul ht.ne_zero hw₁.isTwisted_right).add (htt.mul ht.ne_zero hw₁.isTwisted_left)
  · have h1 : ‖p' x‖ ≤ 2 :=
      le_of_tendsto (hp' x).norm (Eventually.of_forall fun k => (hseq k).2.1 x)
    exact norm_sub_le_of_le (norm_mul_le_of_le h1 (hp₁ x)) (norm_mul_le_of_le
      ((hg.norm_right_le x).trans h1) ((hw₁.isComplexGauge.norm_right_le x).trans (hp₁ x)))

end Existence

end FurtherProofs.PropertyP
