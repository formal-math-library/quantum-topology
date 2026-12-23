/-
The spectral flow carries the spectral projections below a gap.
-/
import Canon.Lemmas.LatticeDynamics.PairSmearing
import Canon.Lemmas.Analysis.FilterFunction
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-!
# The spectral flow

Let `H` be a differentiable path of self-adjoint elements with finite spectrum in a C⋆-algebra
(every self-adjoint element of a finite-dimensional one is of this kind), let `μ` be continuous
with no spectrum of `H s` in `(μ s, μ s + γ)`, and let `P s` be the spectral projection on
`(-∞, μ s]`.  If the Fourier integral of `W` is `-i / ω` for `γ ≤ |ω|` and
`D s = smearedEvolution W (H s) (H' s)`, every unitary solution of `U' = -i D U` carries `P` along.

* `LatticeDynamics.hasDerivWithinAt_gapProjection`: the derivative of the projection.
* `LatticeDynamics.spectralFlow_conj_gapProjection`: the flow carries the projections.
* `LatticeDynamics.continuousOn_sInf_spectrum`: continuity of the lowest spectral point.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace LatticeDynamics

variable {A : Type*} [CStarAlgebra A]

/-- The spectral projection of `H` on the half-line `(-∞, μ]`. -/
noncomputable def gapProjection (H : A) (μ : ℝ) : A := cfc ((Iic μ).indicator (1 : ℝ → ℝ)) H

/-- The complementary projection. -/
theorem one_sub_gapProjection {H : A} (hH : IsSelfAdjoint H) (hfin : (spectrum ℝ H).Finite)
    (μ : ℝ) : 1 - gapProjection H μ = cfc ((Ioi μ).indicator (1 : ℝ → ℝ)) H := by
  rw [gapProjection, ← cfc_one ℝ H hH,
    ← cfc_sub _ _ H (hfin.continuousOn _) (hfin.continuousOn _)]
  refine cfc_congr fun x _ => ?_
  by_cases h : x ≤ μ <;> simp [h, not_le.1, not_lt.2]

/-- A spectral projection has norm at most one. -/
theorem norm_cfc_indicator_le (H : A) (S : Set ℝ) :
    ‖cfc (S.indicator (1 : ℝ → ℝ)) H‖ ≤ 1 :=
  norm_cfc_le zero_le_one fun x _ => by by_cases h : x ∈ S <;> simp [h]

/-- Scalars pass through the two-sided average. -/
theorem smearedPair_smul (W : ℝ → ℝ) (H K : A) (c : ℝ) (a : A) :
    smearedPair W H K (c • a) = c • smearedPair W H K a := by
  simp only [smearedPair, mul_smul_comm, smul_mul_assoc, smul_comm (W _) c]
  exact integral_smul c _

variable {γ μ₁ μ₂ : ℝ} {H₁ H₂ : A}

/-- The spectral points below the first level and above the second are separated by half the gap
when the levels are half a gap close. -/
theorem half_le_abs_sub_of_indicator_mul_ne_zero
    (h₂gap : spectrum ℝ H₂ ∩ Ioo μ₂ (μ₂ + γ) = ∅) {δ : ℝ} (hμ : μ₁ - μ₂ ≤ γ - δ) :
    ∀ x ∈ spectrum ℝ H₁, ∀ y ∈ spectrum ℝ H₂,
      (Iic μ₁).indicator (1 : ℝ → ℝ) x * (Ioi μ₂).indicator (1 : ℝ → ℝ) y ≠ 0 → δ ≤ |x - y| := by
  intro x _ y hy h
  have hx : x ≤ μ₁ := mem_Iic.1 (mem_of_indicator_ne_zero (left_ne_zero_of_mul h))
  have hy' : μ₂ < y := mem_Ioi.1 (mem_of_indicator_ne_zero (right_ne_zero_of_mul h))
  have hy'' : μ₂ + γ ≤ y :=
    le_of_not_gt fun h' => (eq_empty_iff_forall_notMem.1 h₂gap) y ⟨hy, hy', h'⟩
  rw [abs_sub_comm]
  exact le_trans (by linarith) (le_abs_self _)

/-- The product of the projection below one gap and the complementary projection of a nearby
Hamiltonian is the averaged evolution of their difference between the two projections. -/
theorem gapProjection_mul_one_sub {W₂ : ℝ → ℝ} (hW₂ : Integrable W₂) (hγ : 0 < γ)
    (hF₂ : ∀ ω : ℝ, γ / 2 ≤ |ω| →
      ∫ t, (W₂ t : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I) = -Complex.I / ω)
    (h₁ : IsSelfAdjoint H₁) (h₂ : IsSelfAdjoint H₂) (h₁f : (spectrum ℝ H₁).Finite)
    (h₂f : (spectrum ℝ H₂).Finite) (h₂gap : spectrum ℝ H₂ ∩ Ioo μ₂ (μ₂ + γ) = ∅)
    (hμ : μ₁ - μ₂ ≤ γ / 2) :
    gapProjection H₁ μ₁ * (1 - gapProjection H₂ μ₂) = Complex.I •
      (gapProjection H₁ μ₁ * smearedPair W₂ H₁ H₂ (H₁ - H₂) * (1 - gapProjection H₂ μ₂)) := by
  rw [one_sub_gapProjection h₂ h₂f]
  have hc1 : Commute H₁ (gapProjection H₁ μ₁) := ((Commute.refl H₁).cfc_real _).symm
  have hc2 : Commute H₂ (cfc ((Ioi μ₂).indicator (1 : ℝ → ℝ)) H₂) :=
    ((Commute.refl H₂).cfc_real _).symm
  have key := smearedPair_sylvester hW₂ (half_pos hγ) hF₂ h₁ h₂ h₁f h₂f
    ((Iic μ₁).indicator 1) ((Ioi μ₂).indicator 1)
    (half_le_abs_sub_of_indicator_mul_ne_zero h₂gap (by linarith)) 1
  rw [show cfc ((Iic μ₁).indicator (1 : ℝ → ℝ)) H₁ = gapProjection H₁ μ₁ from rfl, mul_one,
    ← mul_assoc, hc1.eq,
    mul_assoc (gapProjection H₁ μ₁) (cfc ((Ioi μ₂).indicator (1 : ℝ → ℝ)) H₂) H₂, ← hc2.eq,
    mul_assoc (gapProjection H₁ μ₁), ← mul_sub, ← sub_mul, ← mul_assoc] at key
  have h := congrArg (Complex.I • ·) key
  simp only [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg] at h
  rw [← h]
  exact congrArg (Complex.I • ·)
    (smearedPair_cfc_factor hW₂ h₁ h₂ ((Iic μ₁).indicator 1) ((Ioi μ₂).indicator 1) _)

variable {S : Set ℝ} {H H' : ℝ → A} {μ : ℝ → ℝ}

/-- The spectral projection below a gap varies continuously. -/
theorem continuousWithinAt_gapProjection (hγ : 0 < γ) {s : ℝ} (hs : s ∈ S)
    (hsa : ∀ t ∈ S, IsSelfAdjoint (H t)) (hfin : ∀ t ∈ S, (spectrum ℝ (H t)).Finite)
    (hgap : ∀ t ∈ S, spectrum ℝ (H t) ∩ Ioo (μ t) (μ t + γ) = ∅)
    (hμ : ContinuousWithinAt μ S s) (hH : ContinuousWithinAt H S s) :
    ContinuousWithinAt (fun t => gapProjection (H t) (μ t)) S s := by
  obtain ⟨W₂, hW₂, -, -, -, hF₂⟩ := exists_odd_filter_fourier_eq_neg_I_div (half_pos hγ)
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun t => (2 * ∫ r, |W₂ r|) * ‖H t - H s‖)
    (.of_forall fun t => norm_nonneg _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, hμ.eventually (Metric.closedBall_mem_nhds (μ s)
      (half_pos hγ))] with t ht hd
    rw [Real.dist_eq, abs_le] at hd
    have h1 := gapProjection_mul_one_sub hW₂ hγ hF₂ (hsa t ht) (hsa s hs) (hfin t ht) (hfin s hs)
      (hgap s hs) (μ₁ := μ t) (by linarith)
    have h2 := gapProjection_mul_one_sub hW₂ hγ hF₂ (hsa s hs) (hsa t ht) (hfin s hs) (hfin t ht)
      (hgap t ht) (μ₁ := μ s) (by linarith)
    have hbd : ∀ (p q : A) (Hp Hq : A), ‖p‖ ≤ 1 → ‖q‖ ≤ 1 → IsSelfAdjoint Hp → IsSelfAdjoint Hq →
        ‖Complex.I • (p * smearedPair W₂ Hp Hq (Hp - Hq) * q)‖ ≤
          (∫ r, |W₂ r|) * ‖Hp - Hq‖ := by
      intro p q Hp Hq hp hq hHp hHq
      rw [norm_smul, Complex.norm_I, one_mul]
      calc ‖p * smearedPair W₂ Hp Hq (Hp - Hq) * q‖
          ≤ ‖p‖ * ‖smearedPair W₂ Hp Hq (Hp - Hq)‖ * ‖q‖ := norm_mul₃_le
        _ ≤ 1 * ‖smearedPair W₂ Hp Hq (Hp - Hq)‖ * 1 := by gcongr
        _ ≤ _ := by rw [one_mul, mul_one]; exact norm_smearedPair_le hW₂ hHp hHq _
    set P := gapProjection (H t) (μ t) with hP
    set P₀ := gapProjection (H s) (μ s) with hP₀
    have hPsa : IsSelfAdjoint P := cfc_predicate _ _
    have hP₀sa : IsSelfAdjoint P₀ := cfc_predicate _ _
    have hq₀ : ‖1 - P₀‖ ≤ 1 := by
      rw [hP₀, one_sub_gapProjection (hsa s hs) (hfin s hs)]
      exact norm_cfc_indicator_le _ _
    have hq : ‖1 - P‖ ≤ 1 := by
      rw [hP, one_sub_gapProjection (hsa t ht) (hfin t ht)]
      exact norm_cfc_indicator_le _ _
    have hsplit : P - P₀ = P * (1 - P₀) - star (P₀ * (1 - P)) := by
      rw [star_mul, star_sub, star_one, hPsa.star_eq, hP₀sa.star_eq, mul_sub, sub_mul]
      simp
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_star, h1, h2]
    refine (add_le_add (hbd _ _ _ _ (norm_cfc_indicator_le _ _) hq₀ (hsa t ht) (hsa s hs))
      (hbd _ _ _ _ (norm_cfc_indicator_le _ _) hq (hsa s hs) (hsa t ht))).trans_eq ?_
    rw [norm_sub_rev (H s) (H t)]
    ring
  · simpa using ((hH.tendsto.sub_const (H s)).norm).const_mul (2 * ∫ r, |W₂ r|)

/-- The derivative of the spectral projection below a gap is its commutator with the generator of
the spectral flow. -/
theorem hasDerivWithinAt_gapProjection {W : ℝ → ℝ} (hW : Integrable W) (hγ : 0 < γ)
    (hF : ∀ ω : ℝ, γ ≤ |ω| →
      ∫ t, (W t : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I) = -Complex.I / ω)
    {s : ℝ} (hs : s ∈ S) (hsa : ∀ t ∈ S, IsSelfAdjoint (H t)) (hsa' : IsSelfAdjoint (H' s))
    (hfin : ∀ t ∈ S, (spectrum ℝ (H t)).Finite)
    (hgap : ∀ t ∈ S, spectrum ℝ (H t) ∩ Ioo (μ t) (μ t + γ) = ∅)
    (hμ : ContinuousWithinAt μ S s) (hH : HasDerivWithinAt H (H' s) S s) :
    HasDerivWithinAt (fun t => gapProjection (H t) (μ t))
      (Complex.I • (gapProjection (H s) (μ s) * smearedEvolution W (H s) (H' s) -
        smearedEvolution W (H s) (H' s) * gapProjection (H s) (μ s))) S s := by
  obtain ⟨W₂, hW₂, -, -, -, hF₂⟩ := exists_odd_filter_fourier_eq_neg_I_div (half_pos hγ)
  set P := fun t => gapProjection (H t) (μ t) with hPdef
  set D := smearedEvolution W (H s) (H' s) with hD
  have hPc : Tendsto P (𝓝[S \ {s}] s) (𝓝 (P s)) :=
    (continuousWithinAt_gapProjection hγ hs hsa hfin hgap hμ hH.continuousWithinAt).mono
      sdiff_subset
  have hsl := hasDerivWithinAt_iff_tendsto_slope.1 hH
  have hev : ∀ᶠ t in 𝓝[S \ {s}] s, IsSelfAdjoint (H t) :=
    eventually_nhdsWithin_of_forall fun t ht => hsa t ht.1
  have hevs : ∀ᶠ _ in 𝓝[S \ {s}] s, IsSelfAdjoint (H s) := .of_forall fun _ => hsa s hs
  have hHc : Tendsto H (𝓝[S \ {s}] s) (𝓝 (H s)) := hH.continuousWithinAt.mono sdiff_subset
  have hD₂ : P s * smearedPair W₂ (H s) (H s) (H' s) * (1 - P s) = P s * D * (1 - P s) := by
    have hQ : 1 - P s = cfc ((Ioi (μ s)).indicator (1 : ℝ → ℝ)) (H s) :=
      one_sub_gapProjection (hsa s hs) (hfin s hs) _
    rw [hQ, hD, ← smearedPair_self W (hsa s hs)]
    show cfc _ (H s) * _ * _ = cfc _ (H s) * _ * _
    rw [← smearedPair_cfc_factor hW₂ (hsa s hs) (hsa s hs),
      ← smearedPair_cfc_factor hW (hsa s hs) (hsa s hs)]
    exact smearedPair_eq_of_separated hW₂ hW
      (fun ω hω => by rw [hF₂ ω (by linarith), hF ω hω]) (hsa s hs) (hsa s hs) (hfin s hs)
      (hfin s hs) _ _ (half_le_abs_sub_of_indicator_mul_ne_zero (hgap s hs) (by simp)) _
  have hlim1 : Tendsto (fun t => Complex.I •
      (P t * smearedPair W₂ (H t) (H s) (slope H s t) * (1 - P s))) (𝓝[S \ {s}] s)
      (𝓝 (Complex.I • (P s * D * (1 - P s)))) := by
    rw [← hD₂]
    exact ((hPc.mul (tendsto_smearedPair hW₂ hev hevs hHc tendsto_const_nhds hsl)).mul_const
      _).const_smul _
  have hlim2 : Tendsto (fun t => star (Complex.I •
      (P s * smearedPair W₂ (H s) (H t) (slope H s t) * (1 - P t)))) (𝓝[S \ {s}] s)
      (𝓝 (star (Complex.I • (P s * D * (1 - P s))))) := by
    rw [← hD₂]
    exact (((tendsto_const_nhds.mul (tendsto_smearedPair hW₂ hevs hev tendsto_const_nhds hHc
      hsl)).mul (tendsto_const_nhds.sub hPc)).const_smul _).star
  have hPsa : IsSelfAdjoint (P s) := cfc_predicate _ _
  have hDsa : IsSelfAdjoint D := isSelfAdjoint_smearedEvolution W (hsa s hs) hsa'
  have hval : Complex.I • (P s * D - D * P s) =
      Complex.I • (P s * D * (1 - P s)) + star (Complex.I • (P s * D * (1 - P s))) := by
    simp only [star_smul, star_mul, star_sub, hPsa.star_eq, hDsa.star_eq, RCLike.star_def,
      Complex.conj_I, neg_smul, mul_sub, mul_one, mul_assoc, smul_sub]
    abel
  rw [hasDerivWithinAt_iff_tendsto_slope, hval]
  refine (hlim1.add hlim2).congr' ?_
  filter_upwards [self_mem_nhdsWithin, (hμ.mono sdiff_subset).eventually
    (Metric.closedBall_mem_nhds (μ s) (half_pos hγ))] with t ht hd
  rw [Real.dist_eq, abs_le] at hd
  have h1 := gapProjection_mul_one_sub hW₂ hγ hF₂ (hsa t ht.1) (hsa s hs) (hfin t ht.1)
    (hfin s hs) (hgap s hs) (μ₁ := μ t) (by linarith)
  have h2 := gapProjection_mul_one_sub hW₂ hγ hF₂ (hsa s hs) (hsa t ht.1) (hfin s hs)
    (hfin t ht.1) (hgap t ht.1) (μ₁ := μ s) (by linarith)
  have hPtsa : IsSelfAdjoint (P t) := cfc_predicate _ _
  have hsplit : P t - P s = P t * (1 - P s) - star (P s * (1 - P t)) := by
    rw [star_mul, star_sub, star_one, hPtsa.star_eq, hPsa.star_eq, mul_sub, sub_mul]
    simp
  have hneg : H s - H t = (-1 : ℝ) • (H t - H s) := by rw [neg_one_smul, neg_sub]
  rw [slope_def_module, slope_def_module, hsplit, h1, h2, hneg,
    smearedPair_smul W₂ (H s) (H t) (-1)]
  generalize H t - H s = Δ
  simp only [smearedPair_smul, mul_smul_comm, smul_mul_assoc, smul_comm Complex.I, star_smul,
    star_trivial, neg_one_smul, smul_add, smul_neg, mul_neg, neg_mul, star_neg, sub_neg_eq_add,
    hPdef]

/-- **The spectral flow.** A unitary solution of `U' = -i D U` for the averaged generator carries
the spectral projections below the gap into each other. -/
theorem spectralFlow_conj_gapProjection {W : ℝ → ℝ} (hW : Integrable W) (hγ : 0 < γ)
    (hF : ∀ ω : ℝ, γ ≤ |ω| →
      ∫ t, (W t : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I) = -Complex.I / ω)
    {a b : ℝ} (hsa : ∀ t ∈ Icc a b, IsSelfAdjoint (H t))
    (hsa' : ∀ t ∈ Icc a b, IsSelfAdjoint (H' t))
    (hfin : ∀ t ∈ Icc a b, (spectrum ℝ (H t)).Finite)
    (hgap : ∀ t ∈ Icc a b, spectrum ℝ (H t) ∩ Ioo (μ t) (μ t + γ) = ∅)
    (hμ : ContinuousOn μ (Icc a b))
    (hH : ∀ t ∈ Icc a b, HasDerivWithinAt H (H' t) (Icc a b) t) {U : ℝ → A}
    (hUu : ∀ t ∈ Icc a b, U t ∈ unitary A)
    (hU : ∀ t ∈ Icc a b, HasDerivWithinAt U
      (generatorField (fun r => smearedEvolution W (H r) (H' r)) t (U t)) (Icc a b) t)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    gapProjection (H t) (μ t) * (U t * star (U s)) =
      U t * star (U s) * gapProjection (H s) (μ s) := by
  set f := fun r => star (U r) * gapProjection (H r) (μ r) * U r with hf
  have hd : ∀ r ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) r := by
    intro r hr
    have hP := hasDerivWithinAt_gapProjection hW hγ hF hr hsa (hsa' r hr) hfin hgap (hμ r hr)
      (hH r hr)
    refine (((hU r hr).star.mul hP).mul (hU r hr)).congr_deriv ?_
    simp only [generatorField, star_neg, star_smul, star_mul, RCLike.star_def, Complex.conj_I,
      (isSelfAdjoint_smearedEvolution W (hsa r hr) (hsa' r hr)).star_eq, neg_smul, neg_neg,
      Pi.mul_apply, smul_mul_assoc, mul_smul_comm, mul_neg, smul_sub, sub_mul, mul_sub,
      add_mul, mul_assoc]
    abel
  have hconst : ∀ r ∈ Icc a b, f r = f a :=
    constant_of_has_deriv_right_zero (fun r hr => (hd r hr).continuousWithinAt) fun r hr =>
      (hd r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hr.2) (Icc_subset_Icc hr.1 le_rfl))
  have heq := (hconst t ht).trans (hconst s hs).symm
  simp only [hf] at heq
  calc gapProjection (H t) (μ t) * (U t * star (U s))
      = U t * (star (U t) * gapProjection (H t) (μ t) * U t) * star (U s) := by
        simp only [← mul_assoc, Unitary.mul_star_self_of_mem (hUu t ht), one_mul]
    _ = U t * (star (U s) * gapProjection (H s) (μ s) * U s) * star (U s) := by rw [heq]
    _ = _ := by simp only [mul_assoc, Unitary.mul_star_self_of_mem (hUu s hs), mul_one]

/-- The lowest spectral point of self-adjoint elements is Lipschitz with constant one. -/
theorem abs_sInf_spectrum_sub_le {x y : A} (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    |sInf (spectrum ℝ x) - sInf (spectrum ℝ y)| ≤ ‖x - y‖ := by
  rcases subsingleton_or_nontrivial A with h | h
  · simp [spectrum.of_subsingleton]
  set c := max ‖x‖ ‖y‖ with hc
  have key : ∀ z : A, IsSelfAdjoint z → ‖z‖ ≤ c →
      ‖algebraMap ℝ A c - z‖ = c - sInf (spectrum ℝ z) := by
    intro z hz hzc
    have hne := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) z hz
    have hcpt : IsCompact (spectrum ℝ z) :=
      ContinuousFunctionalCalculus.isCompact_spectrum z
    have hle : ∀ r ∈ spectrum ℝ z, r ≤ c := fun r hr =>
      (le_abs_self r).trans ((spectrum.norm_le_norm_of_mem hr).trans hzc)
    have hgr := IsGreatest.norm_cfc (fun r : ℝ => c - r) z (by fun_prop) hz
    rw [cfc_sub _ _ z, cfc_const c z hz, cfc_id' ℝ z hz] at hgr
    refine hgr.unique ⟨⟨_, hcpt.sInf_mem hne, ?_⟩, ?_⟩
    · show ‖c - sInf (spectrum ℝ z)‖ = _
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hle _ (hcpt.sInf_mem hne)))]
    · rintro _ ⟨r, hr, rfl⟩
      show ‖c - r‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hle r hr))]
      exact sub_le_sub_left (csInf_le hcpt.bddBelow hr) c
  have h := abs_norm_sub_norm_le (algebraMap ℝ A c - y) (algebraMap ℝ A c - x)
  rwa [key x hx (le_max_left _ _), key y hy (le_max_right _ _), sub_sub_sub_cancel_left,
    sub_sub_sub_cancel_left] at h

/-- The lowest spectral point varies continuously along a continuous self-adjoint path. -/
theorem continuousOn_sInf_spectrum (hH : ContinuousOn H S) (hsa : ∀ t ∈ S, IsSelfAdjoint (H t)) :
    ContinuousOn (fun t => sInf (spectrum ℝ (H t))) S := by
  intro s hs
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun t => ‖H t - H s‖) (.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_iff_norm_sub_tendsto_zero.1 (hH s hs))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact abs_sInf_spectrum_sub_le (hsa t ht) (hsa s hs)

end LatticeDynamics
