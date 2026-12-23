/-
The Schwarzian derivative of a normalised solution to second order in the coefficient.
-/
import Canon.Lemmas.Kleinian.Deformation.InfinitesimallyTrivial
import Canon.Lemmas.Kleinian.Schwarzian.Rigidity
import Canon.Lemmas.Kleinian.Schwarzian.SecondOrder

/-!
# The Schwarzian derivative below of a coefficient carried by the upper half plane

For coefficients `μ`, `ν` carried by the upper half plane and bounded by `s < 1/2` the solutions of
`t μ`, `t ν` form holomorphic families, so their Schwarzian derivatives on the lower half plane are `O(s)` for the
norm `y² |·|`, and differ by `O(s²)` when `μ` and `ν` have the same integrals against the
holomorphic functions integrable on the upper half plane: then the first variations agree.

## Main results

* `Kleinian.Schwarzian.exists_family`: the family.
* `Kleinian.Schwarzian.exists_schwarzianOf_le`: the bound `O(s)`.
* `Kleinian.Schwarzian.exists_schwarzianOf_sub_le_of_pairing`: the bound `O(s²)`.
-/

open Complex Filter Function MeasureTheory Metric Set Topology
open MeasurableRiemann StableMappingClass.Moduli TopologicalRecursion

noncomputable section

namespace Kleinian.Schwarzian

variable {μ : ℂ → ℂ} {F : ℂ ≃ₜ ℂ} {p : ℂ → ℂ}

/-- The solutions of the multiples of a coefficient bounded by `s` carried by the upper half plane:
a holomorphic family over the disc of radius `1 / (2 s)` of maps holomorphic below, starting at
the identity, with the first variation as derivative. -/
theorem exists_family {s : ℝ} (hs : 0 < s) (hs2 : s < 1 / 2) (hμ : AEStronglyMeasurable μ volume)
    (hb : ∀ᵐ z, ‖μ z‖ ≤ s) (hsupp : ∀ᵐ z, z.im ≤ 0 → μ z = 0) (F0 : F 0 = 0) (F1 : F 1 = 1)
    (hF : HasWeakWirtinger F p fun z => μ z * p z) :
    ∃ G : ℂ → ℂ ≃ₜ ℂ, G 0 = Homeomorph.refl ℂ ∧ G 1 = F ∧
      (∀ t ∈ ball (0 : ℂ) (1 / (2 * s)), IsNormalisedQC (1 / 2) (G t) ∧
        DifferentiableOn ℂ (G t) {z | z.im < 0}) ∧
      ∀ w, DifferentiableOn ℂ (fun t => G t w) (ball 0 (1 / (2 * s))) ∧
        deriv (fun t => G t w) 0 = ∫ x, μ x * variationKernel w x := by
  set R := 1 / (2 * s)
  have hR : 0 < R := by positivity
  have hmem : MemLp μ ⊤ volume := memLp_top_of_bound hμ s hb
  set v := hmem.toLp μ
  have hv : ‖v‖ ≤ s := by
    rw [Lp.norm_toLp, eLpNorm_exponent_top]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hb)).trans_eq
      (ENNReal.toReal_ofReal hs.le)
  have hve : v =ᵐ[volume] μ := hmem.coeFn_toLp
  have hsmall : ∀ t ∈ ball (0 : ℂ) R, ‖t • v‖ < 1 / 2 := fun t ht => by
    have ht' := mem_ball_zero_iff.1 ht
    rw [lt_div_iff₀ (by positivity)] at ht'
    calc ‖t • v‖ ≤ ‖t‖ * s := by rw [norm_smul]; gcongr
      _ < 1 / 2 := by linarith
  have hm : DifferentiableOn ℂ (fun t : ℂ => t • v) (ball 0 R) :=
    (differentiable_id.smul_const v).differentiableOn
  choose! G p' hG0 hG1 hGp using fun t (ht : t ∈ ball (0 : ℂ) R) =>
    Teichmueller.exists_solution (norm_nonneg _) ((hsmall t ht).trans one_half_lt_one)
      (Lp.aestronglyMeasurable (t • v)) (ae_norm_coeFn_le (t • v))
  have hcoef : ∀ t : ℂ, (t • v : Lp ℂ ⊤ (volume : Measure ℂ)) =ᵐ[volume] fun x => t * μ x :=
    fun t => (Lp.coeFn_smul t v).trans (hve.mono fun x hx => by simp [hx])
  have hzero : ∀ t : ℂ, ∀ᵐ x, x ∈ {z : ℂ | z.im < 0} →
      (t • v : Lp ℂ ⊤ (volume : Measure ℂ)) x = 0 := fun t => by
    filter_upwards [hcoef t, hsupp] with x hx hx' hxi
    rw [hx, hx' (le_of_lt hxi), mul_zero]
  have hq : ∀ t ∈ ball (0 : ℂ) R, IsNormalisedQC (1 / 2) (G t) ∧
      DifferentiableOn ℂ (G t) {z | z.im < 0} := fun t ht =>
    ⟨⟨hG0 t ht, hG1 t ht, _, _, Lp.aestronglyMeasurable (t • v),
      (ae_norm_coeFn_le (t • v)).mono fun z hz => hz.trans (hsmall t ht).le, hGp t ht⟩,
      differentiableOn_of_coefficient_eq_zero (hGp t ht) (ae_of_all _ fun _ => rfl) isOpen_im_neg
        (hzero t)⟩
  have hbel : ∀ t ∈ ball (0 : ℂ) R, IsBeltramiSolution (fun x => t * v x) (G t) := fun t ht =>
    isBeltramiSolution_congr_ae ((Lp.coeFn_smul t v).trans (ae_of_all _ fun _ => rfl))
      (isBeltramiSolution_of_hasWeakWirtinger (G t).continuous.locallyIntegrable (hGp t ht)
        (EventuallyEq.refl _ _))
  have hol : ∀ w, DifferentiableOn ℂ (fun t => G t w) (ball 0 R) := fun w => by
    choose e he hed using fun n => exists_normalised_family (m := fun t : ℂ => t • v) isOpen_ball hm
      (fun t ht => (hsmall t ht).trans one_half_lt_one) n
    exact differentiableOn_of_tendsto_normalised isOpen_ball hm.continuousOn
      (fun t ht => (hsmall t ht).trans one_half_lt_one) (fun n t ht => (he n t ht).1)
      (fun n => hed n w) fun t ht => tendsto_solution ((hsmall t ht).trans one_half_lt_one)
        (fun n => he n t ht) (hG0 t ht) (hG1 t ht)
        (isBeltramiSolution_of_hasWeakWirtinger (G t).continuous.locallyIntegrable (hGp t ht)
          (EventuallyEq.refl _ _)) w
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ (by positivity)]
    linarith
  have h00 := mem_ball_self (x := (0 : ℂ)) hR
  refine ⟨G, ?_, ?_, hq, fun w => ⟨hol w, ?_⟩⟩
  · refine IsNormalisedQC.eq_refl ⟨hG0 0 h00, hG1 0 h00, _, _, Lp.aestronglyMeasurable _,
      (hcoef 0).mono fun z hz => ?_, hGp 0 h00⟩
    simp
  · exact eq_of_coefficient hs.le (by linarith) hμ hb (hG0 1 h1) (hG1 1 h1) (hGp 1 h1)
      ((hcoef 1).mono fun x hx => by simp only [hx, one_mul]) F0 F1 hF (ae_of_all _ fun _ => rfl)
  · rw [(hasDerivAt_solution hR (fun t ht => ⟨hG0 t ht, hG1 t ht, hbel t ht⟩) w).deriv]
    exact integral_congr_ae (hve.mono fun x hx => by simp only [hx])

/-- **The Schwarzian derivative below is `O(s)`.** -/
theorem exists_schwarzianOf_le :
    ∃ C, 0 ≤ C ∧ ∀ {s : ℝ} {μ : ℂ → ℂ} {F : ℂ ≃ₜ ℂ} {p : ℂ → ℂ}, 0 < s → s < 1 / 2 →
      AEStronglyMeasurable μ volume → (∀ᵐ z, ‖μ z‖ ≤ s) → (∀ᵐ z, z.im ≤ 0 → μ z = 0) →
      F 0 = 0 → F 1 = 1 → HasWeakWirtinger F p (fun z => μ z * p z) →
      ∀ z : ℂ, z.im < 0 → z.im ^ 2 * ‖schwarzianOf (deriv F) z‖ ≤ C * s := by
  obtain ⟨C, hC, h⟩ := exists_schwarzianOf_sub_le
  refine ⟨2 * C, by positivity, fun {s μ F p} hs hs2 hμ hb hsupp F0 F1 hF z hz => ?_⟩
  obtain ⟨G, G0, G1, hG, hGw⟩ := exists_family hs hs2 hμ hb hsupp F0 F1 hF
  have hid : DifferentiableOn ℂ (Homeomorph.refl ℂ) {z : ℂ | z.im < 0} := differentiableOn_id
  have hR : 0 < 1 / (2 * s) := by positivity
  have := h (G := G) (H := fun _ => Homeomorph.refl ℂ) (n := 1) (Or.inl rfl) hG
    (fun t _ => ⟨G0 ▸ (hG 0 (mem_ball_self hR)).1, hid⟩)
    (fun w _ => ⟨(hGw w).1, differentiableOn_const _, by rw [G0], fun h => absurd h (by norm_num)⟩)
    1 (by rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ (by positivity)]; linarith) z hz
  rw [G1, show schwarzianOf (deriv (Homeomorph.refl ℂ)) z = 0 by simp [schwarzianOf], sub_zero]
    at this
  refine this.trans_eq ?_
  rw [norm_one, pow_one, one_div_one_div]
  ring

/-- **Equal pairings give Schwarzian derivatives `O(s²)` apart.** -/
theorem exists_schwarzianOf_sub_le_of_pairing :
    ∃ C, 0 ≤ C ∧ ∀ {s : ℝ} {μ ν : ℂ → ℂ} {F H : ℂ ≃ₜ ℂ} {p q : ℂ → ℂ}, 0 < s → s < 1 / 2 →
      AEStronglyMeasurable μ volume → (∀ᵐ z, ‖μ z‖ ≤ s) → (∀ᵐ z, z.im ≤ 0 → μ z = 0) →
      AEStronglyMeasurable ν volume → (∀ᵐ z, ‖ν z‖ ≤ s) → (∀ᵐ z, z.im ≤ 0 → ν z = 0) →
      (∀ f : ℂ → ℂ, DifferentiableOn ℂ f {z | 0 < z.im} → IntegrableOn f {z | 0 < z.im} →
        ∫ z in {z : ℂ | 0 < z.im}, μ z * f z = ∫ z in {z : ℂ | 0 < z.im}, ν z * f z) →
      F 0 = 0 → F 1 = 1 → HasWeakWirtinger F p (fun z => μ z * p z) →
      H 0 = 0 → H 1 = 1 → HasWeakWirtinger H q (fun z => ν z * q z) →
      ∀ z : ℂ, z.im < 0 →
        z.im ^ 2 * ‖schwarzianOf (deriv F) z - schwarzianOf (deriv H) z‖ ≤ C * s ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_schwarzianOf_sub_le
  refine ⟨4 * C, by positivity, fun {s μ ν F H p q} hs hs2 hμ hμb hμs hν hνb hνs hperp F0 F1 hF
    H0 H1 hH z hz => ?_⟩
  obtain ⟨G, G0, G1, hG, hGw⟩ := exists_family hs hs2 hμ hμb hμs F0 F1 hF
  obtain ⟨K, K0, K1, hK, hKw⟩ := exists_family hs hs2 hν hνb hνs H0 H1 hH
  have := h (G := G) (H := K) (n := 2) (Or.inr rfl) hG hK
    (fun w hw => ⟨(hGw w).1, (hKw w).1, by rw [G0, K0], fun _ => ?_⟩)
    1 (by rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ (by positivity)]; linarith) z hz
  · rw [G1, K1, norm_one, one_div_one_div] at this
    exact this.trans_eq (by ring)
  have hoff : ∀ {τ : ℂ → ℂ}, (∀ᵐ x, x.im ≤ 0 → τ x = 0) →
      ∫ x, τ x * variationKernel w x = ∫ x in {x : ℂ | 0 < x.im}, τ x * variationKernel w x :=
    fun hτ => (setIntegral_eq_integral_of_ae_compl_eq_zero
      (hτ.mono fun x hx hxU => by rw [hx (not_lt.1 hxU), zero_mul])).symm
  rw [(hGw w).2, (hKw w).2, hoff hμs, hoff hνs]
  exact hperp _ (Deformation.differentiableOn_variationKernel (by simp) (by simp) (not_lt.2 hw))
    (integrable_variationKernel w).integrableOn

end Kleinian.Schwarzian
