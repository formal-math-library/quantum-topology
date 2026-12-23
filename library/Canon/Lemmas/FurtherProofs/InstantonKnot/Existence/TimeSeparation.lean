/-
Separation in time by functions of transports that vanish near given connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.ExponentialIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.LoopSeparation

/-!
# Separation in time away from given connections

A decaying path `w` of forms along a path of connections `A` is at the time `t₀` a multiple of the
velocity plus a tangent to the gauge orbit if it is annihilated, in space and time, by the
derivatives of the functions of based transports that vanish near the transports of given
connections, provided that finitely many loops separate `A t₀` from them.

A cut-off `κ` of the connections that is one near `A t₀` and zero near the given ones turns all
functions into such functions.  After an integration by parts, all functions annihilate
`κ (A) w - F A'`, where `F` is the primitive of the derivative of `κ` along `w`.

## Main results

* `FurtherProofs.InstantonKnot.covDeriv_of_integral_loopVariation_near`: the statement.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A function of exponential decay with integral zero has a primitive of exponential decay. -/
theorem exists_primitive_decay {m : ℝ → ℝ} (hm : Continuous m) {K δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ t, |m t| ≤ K * Real.exp (-δ * |t|)) (h0 : ∫ t, m t = 0) :
    ∃ F : ℝ → ℝ, (∀ t, HasDerivAt F (m t) t) ∧ ∀ t, |F t| ≤ K / δ * Real.exp (-δ * |t|) := by
  have hi : Integrable m := ((integrable_exp_neg_mul_abs hδ).const_mul K).mono'
    hm.aestronglyMeasurable (ae_of_all _ hb)
  have hF : ∀ t, ∫ s in Iic t, m s = (∫ s in Iic 0, m s) + ∫ s in (0 : ℝ)..t, m s := fun t => by
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,
      add_sub_cancel]
  refine ⟨fun t => ∫ s in Iic t, m s, fun t => ?_, fun t => ?_⟩
  · rw [funext hF]
    exact (intervalIntegral.integral_hasDerivAt_right (hm.intervalIntegrable _ _)
      hm.stronglyMeasurable.stronglyMeasurableAtFilter hm.continuousAt).const_add _
  · rw [← Real.norm_eq_abs, div_mul_eq_mul_div, mul_div_assoc]
    beta_reduce
    rcases le_total t 0 with ht | ht
    · rw [abs_of_nonpos ht, neg_mul_neg, ← integral_exp_mul_Iic hδ, ← integral_const_mul]
      refine norm_integral_le_of_norm_le ((integrableOn_exp_mul_Iic hδ t).const_mul K)
        ((ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun s hs => ?_))
      have h1 := hb s
      rwa [abs_of_nonpos ((mem_Iic.1 hs).trans ht), neg_mul_neg] at h1
    · have h1 : ∫ s in Iic t, m s = -∫ s in Ioi t, m s := by
        rw [eq_neg_iff_add_eq_zero, ← h0, ← integral_add_compl measurableSet_Iic hi, compl_Iic]
      rw [h1, norm_neg, abs_of_nonneg ht, ← neg_div_neg_eq,
        ← integral_exp_mul_Ioi (neg_neg_iff_pos.2 hδ), ← integral_const_mul]
      refine norm_integral_le_of_norm_le
        ((integrableOn_exp_mul_Ioi (neg_neg_iff_pos.2 hδ) t).const_mul K)
        ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => ?_))
      have h1 := hb s
      rwa [abs_of_nonneg (ht.trans (mem_Ioi.1 hs).le)] at h1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- **Separation in time**, by functions of transports that vanish near those of connections from
which loops separate the one at the given time. -/
theorem covDeriv_of_integral_loopVariation_near [PreconnectedSpace M] {A w : ℝ → Form M}
    (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t)) (hw : IsSmoothPath w)
    (hw' : ∀ t, IsConnection (w t)) {C δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ t a x, ‖w t a x‖ ≤ C * Real.exp (-δ * |t|))
    (hvelb : ∀ t a x, ‖formVelocity A t a x‖ ≤ C) {α β : Form M} (hα : IsConnection α)
    (hβ : IsConnection β) (hlα : ∀ a, TendstoUniformly (fun t => A t a) (α a) atBot)
    (hlβ : ∀ a, TendstoUniformly (fun t => A t a) (β a) atTop) {t₀ : ℝ}
    (hirr : IsIrreducible e (A t₀))
    (hvel : ∀ ξ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ → (∀ x, (ξ x).re = 0) →
      covDeriv e (A t₀) ξ ≠ formVelocity A t₀)
    (hne : ∀ t ≠ t₀, ∀ g ∈ gaugeGroup M, gaugeTransform e g (A t₀) ≠ A t)
    (hneα : ∀ g ∈ gaugeGroup M, gaugeTransform e g (A t₀) ≠ α)
    (hneβ : ∀ g ∈ gaugeGroup M, gaugeTransform e g (A t₀) ≠ β) {S : Set (Form M)}
    (hS : ∀ γ ∈ S, IsConnection γ) {x₁ : M} {n : ℕ} {c₁ : Fin n → ℝ → M}
    (hc₁ : ∀ j, IsFlatPath x₁ x₁ (c₁ j)) {η : ℝ} (hη : 0 < η)
    (hsep : ∀ γ ∈ S, η ≤ ∑ j, ((curveTransport e γ (c₁ j) 1).re -
      (curveTransport e (A t₀) (c₁ j) 1).re) ^ 2)
    (h0 : ∀ (l : ℕ) (x₀ : M) (c : Fin l → ℝ → M) (h : (Fin l → ℍ[ℝ]) → ℝ),
      (∀ j, IsFlatPath x₀ x₀ (c j)) → ContDiff ℝ ∞ h →
      (∀ (g : ℍ[ℝ]) (q : Fin l → ℍ[ℝ]), ‖g‖ = 1 → h (fun j => g * q j * star g) = h q) →
      (∀ γ ∈ S, ∀ᶠ q in 𝓝 fun j => curveTransport e γ (c j) 1, h q = 0) →
      ∫ t, loopVariation e h c (A t) (w t) = 0) :
    ∃ (r : ℝ) (ξ : M → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ ∧ (∀ x, (ξ x).re = 0) ∧
      w t₀ = r • formVelocity A t₀ + covDeriv e (A t₀) ξ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hvelb 0 0 x₁)
  have hv' := isConnection_formVelocity hA hA'
  obtain ⟨κ, hκ, hκI, hκre, hκ1, hκ0⟩ := exists_loop_cutOff e hη hsep
  have hκb (v) : |κ v| ≤ 1 := (abs_of_nonneg (hκI v).1).trans_le (hκI v).2
  have hinv : ∀ (g : ℍ[ℝ]) (q : Fin n → ℍ[ℝ]), ‖g‖ = 1 → κ (fun j => g * q j * star g) = κ q :=
    fun g q hg => hκre _ _ fun j => re_conj_unit hg _
  -- sizes of the derivatives along `w`
  have hsize : ∀ {l : ℕ} {c : Fin l → ℝ → M} {h : (Fin l → ℍ[ℝ]) → ℝ},
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c j)) → ContDiff ℝ ∞ h → ∃ K, 0 ≤ K ∧
        ∀ t, |loopVariation e h c (A t) (w t)| ≤ K * Real.exp (-δ * |t|) := fun hc hh => by
    obtain ⟨K, hK0, hK⟩ := exists_abs_loopVariation_le e hc hh
    exact ⟨K * C, mul_nonneg hK0 hC, fun t => (hK _ _ _ (hA' t)
      (mul_nonneg hC (Real.exp_pos _).le) (hbound t)).trans_eq (mul_assoc _ _ _).symm⟩
  set k : ℝ → ℝ := fun t => κ fun j => curveTransport e (A t) (c₁ j) 1
  set m : ℝ → ℝ := fun t => loopVariation e κ c₁ (A t) (w t)
  have hm : ContDiff ℝ ∞ m := contDiff_loopVariation_time e (fun j => (hc₁ j).1) hκ hA hA' hw
  obtain ⟨K, hK0, hmb⟩ := hsize (fun j => (hc₁ j).1) hκ
  obtain ⟨F, hF, hFb⟩ := exists_primitive_decay hm.continuous hδ hmb (h0 n x₁ c₁ κ hc₁ hκ hinv
    fun γ hγ => hκ0 γ hγ _ fun _ => rfl)
  have hFs : ContDiff ℝ ∞ F := contDiff_infty_iff_deriv.2 ⟨fun t => (hF t).differentiableAt, by
    rwa [funext fun t => (hF t).deriv]⟩
  have hT : ∀ {c : ℝ → M}, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c →
      ContDiff ℝ ∞ fun t => curveTransport e (A t) c 1 := fun hc =>
    (contDiff_curveTransport_time e hc hA' hA).comp (f := fun t : ℝ => ((1 : ℝ), t)) (by fun_prop)
  have hks : ContDiff ℝ ∞ k := hκ.comp (contDiff_pi.2 fun j => hT (hc₁ j).1)
  -- the path which all functions annihilate
  set w' : ℝ → Form M := fun t => k t • w t - F t • formVelocity A t
  have hws : IsSmoothPath w' := fun a => ((hks.comp_contMDiff contMDiff_fst).smul (hw a)).sub
    ((hFs.comp_contMDiff contMDiff_fst).smul (isSmoothPath_formVelocity hA a))
  have hwc : ∀ t, IsConnection (w' t) := fun t a => ⟨contMDiff_slice (hws a) t, fun x => by
    simp [w', (hw' t a).2 x, (hv' t a).2 x]⟩
  have hwb : ∀ t a x, ‖w' t a x‖ ≤ (C + K / δ * C) * Real.exp (-δ * |t|) := fun t a x => by
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add ?_ ?_
    · rw [Pi.smul_apply, Pi.smul_apply, norm_smul]
      exact (mul_le_mul (hκb _) (hbound t a x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [Pi.smul_apply, Pi.smul_apply, norm_smul, mul_right_comm]
      exact mul_le_mul (hFb t) (hvelb t a x) (norm_nonneg _) (by positivity)
  have key : ∀ (l : ℕ) (x₀ : M) (c : Fin l → ℝ → M) (h : (Fin l → ℍ[ℝ]) → ℝ),
      (∀ j, IsFlatPath x₀ x₀ (c j)) → ContDiff ℝ ∞ h →
      (∀ (g : ℍ[ℝ]) (q : Fin l → ℍ[ℝ]), ‖g‖ = 1 → h (fun j => g * q j * star g) = h q) →
      ∫ t, loopVariation e h c (A t) (w' t) = 0 := by
    intro l x₀ c h hc hh hinv'
    have hc' := fun j => (hc j).1
    choose c₂ hc₂ hc₂re using fun j => exists_loop_re_eq e (hc₁ j) x₀
    set f : ℝ → ℝ := fun t => h fun j => curveTransport e (A t) (c j) 1
    let H : (Fin (l + n) → ℍ[ℝ]) → ℝ := fun v =>
      κ (fun j => v (Fin.natAdd l j)) * h fun j => v (Fin.castAdd n j)
    have hH : ContDiff ℝ ∞ H :=
      (hκ.comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℍ[ℝ] (Fin.natAdd l j))).mul
        (hh.comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℍ[ℝ] (Fin.castAdd n j)))
    have hc₃ : ∀ j, IsFlatPath x₀ x₀ (Fin.append c c₂ j) :=
      Fin.addCases (by simpa using hc) (by simpa using hc₂)
    have hκ₂ : ∀ B, IsConnection B → κ (fun j => curveTransport e B (c₂ j) 1) =
        κ fun j => curveTransport e B (c₁ j) 1 := fun B hB => hκre _ _ fun j => hc₂re j B hB
    have hvar : ∀ t, loopVariation e H (Fin.append c c₂) (A t) (w t) =
        m t * f t + k t * loopVariation e h c (A t) (w t) := fun t => by
      have h1 := (hasDerivAt_loop_line e (fun j => (hc₁ j).1) hκ (hA' t) (hw' t)).mul
        (hasDerivAt_loop_line e hc' hh (hA' t) (hw' t))
      simp only [zero_smul, add_zero] at h1
      refine (hasDerivAt_loop_line e (fun j => (hc₃ j).1) hH (hA' t) (hw' t)).unique
        (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
      simp only [H, Fin.append_left, Fin.append_right, Pi.mul_apply]
      rw [hκ₂ _ ((hA' t).add ((hw' t).smul s))]
    have hint := h0 (l + n) x₀ (Fin.append c c₂) H hc₃ hH (fun g q hg => by
      simp only [H]
      rw [hinv _ _ hg, hinv' _ _ hg]) fun γ hγ => by
        have h1 : Continuous fun (v : Fin (l + n) → ℍ[ℝ]) j => v (Fin.natAdd l j) := by fun_prop
        refine (h1.continuousAt.eventually (hκ0 γ hγ _ fun j => ?_)).mono fun v hv => ?_
        · simpa using hc₂re j γ (hS γ hγ)
        · simp only [H, hv, zero_mul]
    simp only [hvar] at hint
    obtain ⟨K₁, -, hK₁⟩ := hsize hc' hh
    obtain ⟨K₂, hK₂0, hK₂⟩ := exists_abs_loopVariation_le e hc' hh
    obtain ⟨K₃, hK₃⟩ := (isCompact_closedBall (0 : Fin l → ℍ[ℝ]) 1).exists_bound_of_continuousOn
      hh.continuous.continuousOn
    have hfb : ∀ t, |f t| ≤ K₃ := fun t => hK₃ _ (by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun j => (norm_curveTransport e (hc' j) (hA' t) 1).le)
    have hfc : Continuous f := (hh.comp (contDiff_pi.2 fun j => hT (hc' j))).continuous
    have hLw := (contDiff_loopVariation_time e hc' hh hA hA' hw).continuous
    have hLv := (contDiff_loopVariation_time e hc' hh hA hA'
      (isSmoothPath_formVelocity hA)).continuous
    have hi : ∀ {g : ℝ → ℝ} {N : ℝ}, Continuous g → (∀ t, |g t| ≤ N * Real.exp (-δ * |t|)) →
        Integrable g := fun hg hb => ((integrable_exp_neg_mul_abs hδ).const_mul _).mono'
      hg.aestronglyMeasurable (ae_of_all _ hb)
    have hmf : Integrable fun t => m t * f t := by
      refine hi (N := K * K₃) (hm.continuous.mul hfc) fun t => ?_
      rw [abs_mul, mul_right_comm]
      exact mul_le_mul (hmb t) (hfb t) (abs_nonneg _) (by positivity)
    have hi₁ : Integrable fun t => m t * f t + k t * loopVariation e h c (A t) (w t) := by
      refine hmf.add (hi (g := fun t => k t * loopVariation e h c (A t) (w t)) (N := K₁)
        (hks.continuous.mul hLw) fun t => ?_)
      rw [abs_mul]
      exact (mul_le_mul (hκb _) (hK₁ t) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hi₂ : Integrable fun t =>
        m t * f t + F t * loopVariation e h c (A t) (formVelocity A t) := by
      refine hmf.add (hi (g := fun t => F t * loopVariation e h c (A t) (formVelocity A t))
        (N := K / δ * (K₂ * C)) (hFs.continuous.mul hLv) fun t => ?_)
      rw [abs_mul, mul_right_comm]
      exact mul_le_mul (hFb t) (hK₂ _ _ _ (hA' t) hC (hvelb t)) (abs_nonneg _) (by positivity)
    have hlim : ∀ L : Filter ℝ, Tendsto (fun t : ℝ => |t|) L atTop →
        Tendsto (fun t => F t * f t) L (𝓝 0) := fun L hL => by
      refine squeeze_zero_norm (a := fun t => K / δ * K₃ * Real.exp (-δ * |t|)) (fun t => ?_) (by
        simpa using (Real.tendsto_exp_atBot.comp
          (hL.const_mul_atTop_of_neg (neg_neg_iff_pos.2 hδ))).const_mul (K / δ * K₃))
      rw [norm_mul, mul_right_comm]
      exact mul_le_mul (hFb t) (hfb t) (abs_nonneg _) (by positivity)
    have hint₂ : ∫ t, (m t * f t + F t * loopVariation e h c (A t) (formVelocity A t)) = 0 :=
      (integral_of_hasDerivAt_of_tendsto
        (fun t => (hF t).mul (hasDerivAt_loop_time e hc' hh hA hA' t)) hi₂
        (hlim _ tendsto_abs_atBot_atTop) (hlim _ tendsto_abs_atTop_atTop)).trans (sub_self 0)
    have h2 := integral_sub hi₁ hi₂
    rw [hint, hint₂, sub_zero] at h2
    rw [← h2]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [w', loopVariation_smul_sub_smul e hc' (hA' t) (hw' t) (hv' t)]
    ring
  obtain ⟨r, ξ, hξ, hξre, hξw⟩ := covDeriv_of_integral_loopVariation e hA hA' hws hwc hδ hwb hα hβ
    hlα hlβ hirr hvel hne hneα hneβ key
  refine ⟨r + F t₀, ξ, hξ, hξre, ?_⟩
  have h1 : w' t₀ = w t₀ - F t₀ • formVelocity A t₀ := by
    simp only [w', k, hκ1, one_smul]
  rw [add_smul, add_right_comm, ← hξw, h1, sub_add_cancel]

end FurtherProofs.InstantonKnot

end
