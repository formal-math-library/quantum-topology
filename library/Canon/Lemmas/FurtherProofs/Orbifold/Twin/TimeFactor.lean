/-
Multiples of the velocity of a path of connections which no function of twin traces sees.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.TimeTwin

/-!
# Multiples of the velocity

The twin traces of a connection of a path differ from those at all other times and from those of the
two ends.  Near this time the path of forms `w` is the product of the velocity with a function `r`.
If the products of `w` with the derivatives of all functions of twin traces have integral zero, then
the derivative of `r` is zero at this time.

## Main results

* `FurtherProofs.Orbifold.deriv_eq_zero_of_integral_eq_zero`: the statement for a family of
  functions of the time.
* `FurtherProofs.Orbifold.deriv_eq_zero_of_twin`: the statement for twin traces.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

/-- **The factor is constant.**  The functions `f i` with the derivatives `V i` tell the time `t₀`
apart from all other times and from both ends.  The variations `D i` are annihilated in the mean by
all smooth functions of finitely many values, and near the time `t₀` they are products of the
derivatives with a function.  The derivative of this function is zero at the time `t₀`. -/
theorem deriv_eq_zero_of_integral_eq_zero {ι : Type*} {f V D : ι → ℝ → ℝ}
    (hf : ∀ i t, HasDerivAt (f i) (V i t) t) (hV : ∀ i, Continuous (V i)) {a b : ι → ℝ}
    (ha : ∀ i, Tendsto (f i) atBot (𝓝 (a i))) (hb : ∀ i, Tendsto (f i) atTop (𝓝 (b i))) {t₀ : ℝ}
    (hne : ∀ t ≠ t₀, ∃ i, f i t ≠ f i t₀) (hna : ∃ i, a i ≠ f i t₀) (hnb : ∃ i, b i ≠ f i t₀)
    (h0 : ∀ (l : ℕ) (c : Fin l → ι) (h : (Fin l → ℝ) → ℝ), ContDiff ℝ ∞ h →
      ∫ t, fderiv ℝ h (fun j => f (c j) t) (fun j => D (c j) t) = 0) {r : ℝ → ℝ}
    (hr : ContDiffAt ℝ 1 r t₀) (hD : ∀ᶠ t in 𝓝 t₀, ∀ i, D i t = r t * V i t) :
    deriv r t₀ = 0 := by
  by_contra hne'
  have hr' : ContinuousAt (deriv r) t₀ :=
    (hr.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  obtain ⟨ρ, hρ, hρs⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hD.and (hr.eventually (by simp))).and
      ((continuousAt_const.mul hr').eventually_const_lt (mul_self_pos.2 hne')))
  rw [Real.closedBall_eq_Icc] at hρs
  have ht₀ : t₀ ∈ Ioo (t₀ - ρ) (t₀ + ρ) := ⟨by linarith, by linarith⟩
  have hle : t₀ - ρ ≤ t₀ + ρ := (ht₀.1.trans ht₀.2).le
  have hfc (i : ι) : Continuous (f i) :=
    continuous_iff_continuousAt.2 fun t => (hf i t).continuousAt
  obtain ⟨n, c, η, hη, hc⟩ := isFarFrom_curve hfc ha hb finite_empty hne hna hnb
    (fun _ h => h.elim) isOpen_Ioo ht₀
  let R (v : Fin n → ℝ) : ℝ := ∑ k, (v k - f (c k) t₀) ^ 2
  let h (v : Fin n → ℝ) : ℝ := Real.smoothTransition (1 - 2 * R v / η)
  let F (t : ℝ) (k : Fin n) : ℝ := f (c k) t
  have hR : ContDiff ℝ ∞ R := by fun_prop
  have hh : ContDiff ℝ ∞ h := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul hR).div_const _))
  have hh0 (v : Fin n → ℝ) (hv : η / 2 < R v) : h v = 0 :=
    Real.smoothTransition.zero_of_nonpos (by
      rw [sub_nonpos, le_div_iff₀ hη]
      linarith)
  have hfar (t : ℝ) (ht : t ∉ Ioo (t₀ - ρ) (t₀ + ρ)) : h =ᶠ[𝓝 (F t)] 0 := by
    filter_upwards [hR.continuous.continuousAt.eventually_const_lt
      ((half_lt_self hη).trans_le (hc _ (.inl ⟨t, ht, rfl⟩)))] with v hv using hh0 v hv
  have hF (t : ℝ) : HasDerivAt (fun t => h (F t)) (fderiv ℝ h (F t) fun k => V (c k) t) t :=
    (hh.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.2 fun k => hf (c k) t)
  have h1 := h0 n c h hh
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (t₀ - ρ) (t₀ + ρ)) fun t ht => by
    rw [(hfar t fun h => ht (Ioo_subset_Ioc_self h)).fderiv_eq]
    simp, ← intervalIntegral.integral_of_le hle] at h1
  have h2 : ∫ t in (t₀ - ρ)..(t₀ + ρ), r t * fderiv ℝ h (F t) (fun k => V (c k) t) = 0 := by
    refine (intervalIntegral.integral_congr fun t ht => ?_).trans h1
    rw [uIcc_of_le hle] at ht
    have h3 : (fun k => D (c k) t) = r t • fun k => V (c k) t :=
      funext fun k => (hρs ht).1.1 (c k)
    rw [h3, map_smul]
    rfl
  have hrc : ContinuousOn (deriv r) (Icc (t₀ - ρ) (t₀ + ρ)) := fun t ht =>
    (((hρs ht).1.2.continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (u' := deriv r) (fun t ht => ?_)
    (fun t _ => hF t) (by rw [← uIcc_of_le hle] at hrc; exact hrc.intervalIntegrable)
    (Continuous.intervalIntegrable ?_ _ _), (hfar _ right_notMem_Ioo).eq_of_nhds,
    (hfar _ left_notMem_Ioo).eq_of_nhds] at h2
  · have h3 : 0 < ∫ t in (t₀ - ρ)..(t₀ + ρ), deriv r t₀ * (deriv r t * h (F t)) := by
      refine intervalIntegral.integral_pos (ht₀.1.trans ht₀.2) ?_ (fun t ht => ?_)
        ⟨t₀, Ioo_subset_Icc_self ht₀, ?_⟩
      · exact continuousOn_const.mul (hrc.mul (hh.continuous.comp
          (continuous_pi fun k => hfc (c k))).continuousOn)
      · rw [← mul_assoc]
        exact mul_nonneg (hρs (Ioc_subset_Icc_self ht)).2.le (Real.smoothTransition.nonneg _)
      · have h3 : h (F t₀) = 1 := by simp [h, R, F]
        rw [h3, mul_one]
        exact mul_self_pos.2 hne'
    rw [intervalIntegral.integral_const_mul] at h3
    have h4 : ∫ t in (t₀ - ρ)..(t₀ + ρ), deriv r t * h (F t) = 0 := by simpa using h2
    rw [h4, mul_zero] at h3
    exact h3.ne rfl
  · exact ((hh.continuous_fderiv (by simp)).comp (continuous_pi fun k => hfc (c k))).clm_apply
      (continuous_pi fun k => hV (c k))
  · rw [uIcc_of_le hle] at ht
    exact ((hρs ht).1.2.differentiableAt one_ne_zero).hasDerivAt

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- **Multiples of the velocity** which no function of twin traces sees have a factor which is
constant to first order. -/
theorem deriv_eq_zero_of_twin {A w : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) {α β : Form M} (hα : IsConnection α) (hβ : IsConnection β)
    (hlα : ∀ i, TendstoUniformly (fun t => A t i) (α i) atBot)
    (hlβ : ∀ i, TendstoUniformly (fun t => A t i) (β i) atTop) {t₀ : ℝ} {R : Set M} {x : M}
    (hne : ∀ t ≠ t₀, ¬IsTwin e R x 1 (A t₀) (A t)) (hnα : ¬IsTwin e R x 1 (A t₀) α)
    (hnβ : ¬IsTwin e R x 1 (A t₀) β)
    (h0 : ∀ (l : ℕ) (c : Fin l → Fin 2 → ℝ → M) (f : (Fin l → ℝ) → ℝ),
      (∀ k j, IsFlatPath x x (c k j)) → (∀ k, range (c k 1) ⊆ R) → ContDiff ℝ ∞ f →
        ∫ t, fderiv ℝ f (fun k => twin fun j => curveTransport e (A t) (c k j) 1)
          (fun k => loopVariation e twin (c k) (A t) (w t)) = 0) {r : ℝ → ℝ}
    (hr : ContDiffAt ℝ 1 r t₀) (hw : ∀ᶠ t in 𝓝 t₀, w t = r t • formVelocity A t) :
    deriv r t₀ = 0 := by
  let ι := {c : Fin 2 → ℝ → M // (∀ j, IsFlatPath x x (c j)) ∧ range (c 1) ⊆ R}
  have hc (c : ι) (j : Fin 2) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c.1 j) := (c.2.1 j).1
  have hv := isConnection_formVelocity hA hA'
  have hsep {B : Form M} (h : ¬IsTwin e R x 1 (A t₀) B) :
      ∃ c : ι, twin (fun j => curveTransport e B (c.1 j) 1) ≠
        twin fun j => curveTransport e (A t₀) (c.1 j) 1 := by
    simpa only [Pi.one_apply, one_mul] using exists_twin_ne e h
  refine deriv_eq_zero_of_integral_eq_zero (ι := ι)
    (f := fun c t => twin fun j => curveTransport e (A t) (c.1 j) 1)
    (V := fun c t => loopVariation e twin c.1 (A t) (formVelocity A t))
    (D := fun c t => loopVariation e twin c.1 (A t) (w t))
    (fun c t => InstantonKnot.hasDerivAt_loop_time e (hc c) contDiff_twin hA hA' t)
    (fun c => (InstantonKnot.contDiff_loopVariation_time e (hc c) contDiff_twin hA hA'
      (isSmoothPath_formVelocity hA)).continuous)
    (fun c => tendsto_twin e hA' hα hlα (hc c)) (fun c => tendsto_twin e hA' hβ hlβ (hc c))
    (fun t ht => hsep (hne t ht)) (hsep hnα) (hsep hnβ)
    (fun l c f hf => h0 l (fun k => (c k).1) f (fun k => (c k).2.1) (fun k => (c k).2.2) hf) hr
    (hw.mono fun t ht c => ?_)
  have h1 := InstantonKnot.loopVariation_smul_sub_smul e (h := twin) (hc c) (hA' t) (hv t) (hv t)
    (r t) 0
  rw [zero_smul, sub_zero, zero_mul, sub_zero] at h1
  rw [ht, h1]

end FurtherProofs.Orbifold
