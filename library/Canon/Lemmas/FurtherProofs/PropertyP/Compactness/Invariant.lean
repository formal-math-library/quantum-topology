/-
Gauge transformations, gaps and errors.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.CovariantProjection
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.GaugeVariation
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Smooth

/-!
# Gauge transformations, gaps and errors

## Main results

* `FurtherProofs.PropertyP.HasGap.gaugeTransform`: the gap of a transform.
* `FurtherProofs.PropertyP.norm_selfDualForm_gaugeTransform`: the error of a transform.
* `FurtherProofs.PropertyP.IsWeakGauge.isGaugeEquivalent`: two smooth transforms of a form which
  need not be smooth.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q}
  {A B B' : Fin 4 → M → ℍ[ℝ]} {u u' : M → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] in
/-- The covariant derivative of a conjugate. -/
theorem covForm_gaugeTransform {x : M} (hu : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) u x) (h0 : u x ≠ 0)
    {φ : M → ℍ[ℝ]} (hφ : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) φ x) (i : Fin 4) :
    covForm e (gaugeTransform e u A) (fun y => (u y)⁻¹ * φ y * u y) x i =
      (u x)⁻¹ * covForm e A φ x i * u x := by
  have h1 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => (u y)⁻¹) x :=
    (hasFDerivAt_inv' (𝕜 := ℝ) h0).differentiableAt.comp_mdifferentiableAt hu
  have h2 : ∀ a : ℍ[ℝ], u x * ((u x)⁻¹ * a) = a := mul_inv_cancel_left₀ h0
  have h3 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => (u y)⁻¹ * φ y) x :=
    (h1.hasMFDerivAt.mul' hφ.hasMFDerivAt).mdifferentiableAt
  rw [covForm_apply, covForm_apply, frameDeriv_fun_mul e i h3 hu, frameDeriv_fun_mul e i h1 hφ,
    frameDeriv_inv hu h0]
  simp only [gaugeTransform, Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, h2,
    neg_mul]
  abel

omit [BoundarylessManifold I M] in
/-- **Transforms have the same gap.** -/
theorem HasGap.gaugeTransform (ht : IsTwist e q) {C : ℝ≥0} (h : HasGap (I := I) e q A C)
    (hu : u ∈ gaugeGroup I q) : HasGap (I := I) e q (PropertyP.gaugeTransform e u A) C :=
  fun φ hφ => by
  have h0 := ne_zero_of_mem_gaugeGroup hu
  have h1 : ∀ (x : M) (a : ℍ[ℝ]), ‖u x * a * (u x)⁻¹‖ = ‖a‖ := fun x a => by simp [hu.2.1 x]
  have hut := isTwisted_of_mem_gaugeGroup ht hu
  set ψ : M → ℍ[ℝ] := fun x => u x * φ x * (u x)⁻¹
  have hψ : IsTwistedTest I q ψ := ⟨contDiff_mul.comp_contMDiff
    ((contDiff_mul.comp_contMDiff (hu.1.prodMk_space hφ.contMDiff)).prodMk_space
      (inv_mem_gaugeGroup hu).1), (hφ.hasCompactSupport.mul_left).mul_right, fun x => by
        rw [re_mul_comm, inv_mul_cancel_left₀ (h0 x), hφ.re_eq_zero],
    (hut.mul ht.ne_zero hφ.isTwisted).mul ht.ne_zero hut.inv⟩
  have h2 : φ = fun x => (u x)⁻¹ * ψ x * u x := funext fun x => by
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (h0 x), one_mul, inv_mul_cancel_right₀ (h0 x)]
  have h3 : eLpNorm (covForm e A ψ) 2 (frameVolume e) =
      eLpNorm (covForm e (PropertyP.gaugeTransform e u A) φ) 2 (frameVolume e) :=
    eLpNorm_congr_norm_ae (ae_of_all _ fun x => by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, h2]
      simp only [covForm_gaugeTransform (hu.1.mdifferentiable (by simp) x) (h0 x)
        (hψ.contMDiff.mdifferentiable (by simp) x), norm_mul, norm_inv, hu.2.1 x, inv_one, one_mul,
          mul_one])
  rw [← h3]
  exact (eLpNorm_congr_norm_ae (ae_of_all _ fun x => (h1 x (φ x)).symm)).trans_le (h ψ hψ)

/-- The error of a transform. -/
theorem norm_selfDualForm_gaugeTransform (hA : IsConnection I q A) (hu : u ∈ gaugeGroup I q)
    (x : M) : ‖selfDualForm
      (selfDualCurvature he (gaugeTransform e u A) + P.toFun (gaugeTransform e u A)) x‖ =
        ‖selfDualForm (selfDualCurvature he A + P.toFun A) x‖ := by
  have h1 : ∀ i,
      (selfDualCurvature he (gaugeTransform e u A) + P.toFun (gaugeTransform e u A)) i x =
        (u x)⁻¹ * (selfDualCurvature he A + P.toFun A) i x * u x := fun i => by
    simp only [Pi.add_apply, P.gaugeTransform i x hA hu, mul_add, add_mul,
      selfDualCurvature_gaugeTransform he hu.1 (ne_zero_of_mem_gaugeGroup hu) (fun i => (hA i).1)]
  have h2 : ∀ f : Fin 3 → M → ℍ[ℝ], ‖selfDualForm f x‖ = √(∑ i, ‖f i x‖ ^ 2) := fun f => by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_succ]
    simp [selfDualForm]
  simp only [h2, h1, norm_mul, norm_inv, hu.2.1 x, inv_one, one_mul, mul_one]

/-- Weak gauge transformations only depend on the classes of the forms. -/
theorem IsWeakGauge.congr (h : IsWeakGauge he q A B u) (hB : ∀ i, B i =ᵐ[frameVolume e] B' i) :
    IsWeakGauge he q A B' u := by
  have h2 : ∀ i, (fun x => u x * B i x - A i x * u x) =ᵐ[frameVolume e]
      fun x => u x * B' i x - A i x * u x := fun i => by
    filter_upwards [hB i] with x hx
    rw [hx]
  exact ⟨h.norm_eq_one, h.smul_mul, h.isLocalJet.memLp,
    fun i K hK => (h.isLocalJet.memLp_deriv i K hK).ae_eq (ae_restrict_of_ae (h2 i)),
    fun i => (h.isLocalJet.isWeakFrameDeriv i).congr (ae_eq_refl _) (h2 i)⟩

/-- **Smooth transforms of a form** which need not be smooth are equivalent. -/
theorem IsWeakGauge.isGaugeEquivalent [T2Space M] [SigmaCompactSpace M] (ht : IsTwist e q)
    (h : IsWeakGauge he q A B u) (h' : IsWeakGauge he q A B' u') (hA : ∀ i x, (A i x).re = 0)
    (hB : IsConnection I q B) (hB' : IsConnection I q B') : IsGaugeEquivalent e q B B' := by
  have h1 : IsWeakGauge he q B B' fun x => star (u x) * u' x := by
    refine ⟨fun x => by rw [norm_mul, norm_star, h.norm_eq_one, h'.norm_eq_one, one_mul],
      fun g x => ?_, ?_⟩
    · have h2 := congrArg star (h.smul_mul g x)
      have h3 : star (q g) = (q g)⁻¹ := (inv_eq_of_mul_eq_one_left (by
        rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ht.norm_eq_one, one_mul,
          Quaternion.coe_one])).symm
      rw [star_mul, star_mul, h3, inv_mul_eq_iff_eq_mul₀ (ht.ne_zero g)] at h2
      rw [mul_assoc, h'.smul_mul, h2, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        inv_mul_cancel_right₀ (ht.ne_zero g)]
    · have h2 : IsLocalJet he (fun x => star (u x)) fun i x => star (u x * B i x - A i x * u x) :=
        ⟨fun K hK => conjugation.comp_memLp' (h.isLocalJet.memLp K hK),
          fun i K hK => conjugation.comp_memLp' (h.isLocalJet.memLp_deriv i K hK),
          fun i => (h.isLocalJet.isWeakFrameDeriv i).clm_comp conjugation⟩
      have h3 := h2.mul h'.isLocalJet (C := 1) (fun x => by rw [norm_star, h.norm_eq_one])
        fun x => (h'.norm_eq_one x).le
      convert h3 using 3 with i x
      rw [star_sub, star_mul, star_mul, Quaternion.star_eq_neg.2 (hA i x),
        Quaternion.star_eq_neg.2 ((hB i).2.1 x)]
      noncomm_ring
  obtain ⟨v, hv, -, hvA⟩ := h1.exists_mem_gaugeGroup ht (fun i => (hB i).1) fun i => (hB' i).1
  exact ⟨v, hv, hvA⟩

end FurtherProofs.PropertyP
