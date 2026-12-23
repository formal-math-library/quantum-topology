/-
One-forms along a path of connections which no cylinder function sees during some time.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.TimeFactor
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Trajectories
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Simple times in a window

One-forms along a path of connections are annihilated, in the mean over an interval of times, by all
cylinder functions of twin traces.  At a time whose twin traces come at no other time they are a
multiple of the velocity, and the factor is constant to first order.  A change of the time carries
the interval to the whole line.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.IsUnseen`: such one-forms.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.IsUnseen.exists_eq_smul_velocity`: the
  factor.
* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.IsUnseen.deriv_eq_zero`: it is constant.
* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.isOpen_isIrreducibleOver`: times of
  irreducible connections are open.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory TopologicalSpace
open InstantonFloer.Closed (OrientedFrame Form)
open FurtherProofs.InstantonKnot (pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold

/-- A change of the time from the line to an interval. -/
private theorem exists_time {α β : ℝ} (h : α < β) : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧
    (∀ s, 0 < deriv σ s) ∧ range σ = Ioo α β ∧ Tendsto σ atBot (𝓝 α) ∧ Tendsto σ atTop (𝓝 β) ∧
      ∀ s, deriv σ s ≤ (β - α) * Real.exp (-1 * |s|) := by
  have h0 : 0 < β - α := sub_pos.2 h
  have hd (s : ℝ) : HasDerivAt (fun s => α + (β - α) * Real.sigmoid s)
      ((β - α) * (Real.sigmoid s * Real.sigmoid (-s))) s := by
    rw [Real.sigmoid_neg]
    exact ((Real.hasDerivAt_sigmoid s).const_mul _).const_add _
  have hexp (s : ℝ) : Real.sigmoid s ≤ Real.exp s := by
    rw [← inv_inv (Real.exp s), ← Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) (by linarith)
  refine ⟨fun s => α + (β - α) * Real.sigmoid s, ?_, fun s => ?_, ?_, ?_, ?_, fun s => ?_⟩
  · exact contDiff_const.add (contDiff_const.mul (contDiff_sigmoid.of_le le_top))
  · rw [(hd s).deriv]
    exact mul_pos h0 (mul_pos (Real.sigmoid_pos _) (Real.sigmoid_pos _))
  · have h1 : (fun s => α + (β - α) * Real.sigmoid s) =
        (fun s => α + (β - α) * s) ∘ Real.sigmoid := rfl
    rw [h1, range_comp, Real.range_sigmoid]
    refine (image_subset_iff.2 fun r hr => ?_).antisymm fun t ht =>
      ⟨(t - α) / (β - α), ⟨div_pos (sub_pos.2 ht.1) h0, (div_lt_one h0).2 (by linarith [ht.2])⟩, ?_⟩
    · exact ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
    · beta_reduce
      rw [mul_div_cancel₀ _ h0.ne', add_sub_cancel]
  · simpa using (Real.tendsto_sigmoid_atBot.const_mul (β - α)).const_add α
  · simpa using (Real.tendsto_sigmoid_atTop.const_mul (β - α)).const_add α
  · rw [(hd s).deriv]
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs, neg_one_mul]
      exact (mul_le_of_le_one_left (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _)).trans (hexp _)
    · rw [abs_of_nonpos hs, neg_one_mul, neg_neg]
      exact (mul_le_of_le_one_right (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _)).trans (hexp _)

namespace QuaternionBundle

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {F : QuaternionBundle T} {a w : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {σ : ℝ → ℝ}

/-- Changes of the time. -/
theorem IsConnectionPath.comp (ha : F.IsConnectionPath a) (hσ : ContDiff ℝ ∞ σ) :
    F.IsConnectionPath fun t => a (σ t) where
  isSmooth k := (ha.isSmooth k).comp ((hσ.comp_contMDiff contMDiff_fst).prodMk
    contMDiff_snd).contMDiffOn fun _ hp => hp
  re_eq_zero t := ha.re_eq_zero (σ t)

/-- Products with functions of the time. -/
private theorem IsConnectionPath.smul (ha : F.IsConnectionPath a) (hσ : ContDiff ℝ ∞ σ) :
    F.IsConnectionPath fun t => σ t • a t where
  isSmooth := ha.isSmooth.smul (φ := fun p : ℝ × X => σ p.1) (hσ.comp_contMDiff contMDiff_fst)
  re_eq_zero t x i := by simp [ha.re_eq_zero]

/-- The velocity after a change of the time. -/
theorem IsConnectionPath.velocity_comp (ha : F.IsConnectionPath a) (hσ : ContDiff ℝ ∞ σ)
    (t : ℝ) : pathVelocity (fun t => a (σ t)) t = deriv σ t • pathVelocity a (σ t) :=
  funext fun x => ((MetricBundle.hasDerivAt_cylinder
    (ha.isSmooth.isDiffAt (σ t, x))).differentiableAt.hasDerivAt.scomp t
      (hσ.differentiable (by simp) t).hasDerivAt).deriv

end QuaternionBundle

namespace QuaternionBundle.Trivialization

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {F : QuaternionBundle T} {V : F.Trivialization e} {R : Set X} {χ : (ℝ → U) → ℝ} {α β : ℝ}
  {a w : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

variable (V R χ α β a w) in
/-- Between the times `α` and `β` no cylinder function of twin traces sees the one-forms `w t` at
the connections `a t`. -/
def IsUnseen : Prop :=
  ∀ D : TwinData {y : U | y.1.1 ∈ R},
    ∫ t in α..β, deriv (fun s : ℝ => D.eval e χ (V.connection (a t + s • w t))) 0 = 0

variable [CompactSpace X]

/-- **Times of irreducible connections** are open. -/
theorem isOpen_isIrreducibleOver (V : F.Trivialization e) (hU : IsFull U) (hR : IsOpen R)
    (hR' : IsPreconnected R) (ha : F.IsConnectionPath a) :
    IsOpen {t | F.IsIrreducibleOver R (a t)} := by
  rcases R.eq_empty_or_nonempty with rfl | hR0
  · simp [IsIrreducibleOver]
  obtain ⟨_, hx, x, rfl⟩ := hU.dense.inter_open_nonempty R hR hR0
  refine isOpen_iff_mem_nhds.2 fun t ht => ?_
  obtain ⟨Λ, -, hΛ, r, hr, h1⟩ := V.exists_finite_span_eq_top (ha.isConnection t)
    (V.span_loopTransports_eq_top hU hR hR' (ha.isConnection t) ht hx)
  filter_upwards [ha.isSmooth.eventually_norm_sub_le t hr] with s hs
  refine V.isIrreducibleOver_of_span hU hR hR' (ha.isConnection s) hx
    (top_le_iff.1 ((h1 _ (ha.isConnection s) hs).ge.trans (Submodule.span_mono ?_)))
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨c, (hΛ c hc).1, (hΛ c hc).2, rfl⟩

/-- Connections near a time. -/
private theorem tendstoUniformly_connection (V : F.Trivialization e) (ha : F.IsConnectionPath a)
    {σ : ℝ → ℝ} {l : Filter ℝ} {t : ℝ} (hσ : Tendsto σ l (𝓝 t)) (i : Fin 3) :
    TendstoUniformly (fun s => V.connection (a (σ s)) i) (V.connection (a t) i) l := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  have h1 : ∀ᶠ s in l, ∀ y, ‖a (σ s) y - a t y‖ ≤ ε / 2 :=
    hσ.eventually (ha.isSmooth.eventually_norm_sub_le t (half_pos hε))
  filter_upwards [h1] with s hs y
  rw [dist_comm, dist_eq_norm, ← Pi.sub_apply, ← Pi.sub_apply, connection_sub]
  exact ((V.norm_form_le (a := a (σ s) - a t) i y).trans (hs y.1.1)).trans_lt (half_lt_self hε)

namespace IsUnseen

open FarTopology.InstantonClosed (IsFlatPath curveTransport formVelocity loopVariation)

variable (h : V.IsUnseen R χ α β a w) (hU : IsFull U) (hR : IsOpen R) (hR' : IsPreconnected R)
  {x : U} (hx : x.1.1 ∈ R) (hχ : IsSign {y : U | y.1.1 ∈ R} χ) (ha : F.IsConnectionPath a)
  (hw : F.IsConnectionPath w) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo α β) (hirr : F.IsIrreducibleOver R (a t₀))
  (hne : ∀ t ∈ Icc α β, t ≠ t₀ →
    ¬IsTwin e {y : U | y.1.1 ∈ R} x 1 (V.connection (a t₀)) (V.connection (a t)))
  (h1 : pathVelocity a t₀ ≠ 0) (h2 : F.covDivergence (a t₀) (pathVelocity a t₀) = 0)
include h hR hχ ha hw

variable [T2Space X]

/-- **The whole line.**  After a change of the time no function of twin traces sees the one-forms
on the whole line, and they decay. -/
private theorem exists_line (hαβ : α < β) : ∃ (σ : ℝ → ℝ) (C : ℝ), ContDiff ℝ ∞ σ ∧
    (∀ s, 0 < deriv σ s) ∧ range σ = Ioo α β ∧ Tendsto σ atBot (𝓝 α) ∧ Tendsto σ atTop (𝓝 β) ∧
      (∀ s x, ‖deriv σ s • w (σ s) x‖ ≤ C * Real.exp (-1 * |s|)) ∧
      ∀ (x : U) (l : ℕ) (c : Fin l → Fin 2 → ℝ → U) (f : (Fin l → ℝ) → ℝ),
        (∀ k j, IsFlatPath x x (c k j)) → (∀ k, range (c k 1) ⊆ {y : U | y.1.1 ∈ R}) →
          ContDiff ℝ ∞ f → ∫ s, fderiv ℝ f
            (fun k => twin fun j => curveTransport e (V.connection (a (σ s))) (c k j) 1)
            (fun k => loopVariation e twin (c k) (V.connection (a (σ s)))
              (V.form (deriv σ s • w (σ s)))) = 0 := by
  obtain ⟨σ, hσ, hσ0, hσr, hσα, hσβ, hσe⟩ := exists_time hαβ
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := α) (b := β)).prod (isCompact_univ (X := X))
    |>.exists_bound_of_continuousOn hw.isSmooth.continuous_norm.continuousOn
  have hC (s : ℝ) (x : X) :
      ‖deriv σ s • w (σ s) x‖ ≤ (β - α) * K * Real.exp (-1 * |s|) := by
    have h1 : σ s ∈ Icc α β := Ioo_subset_Icc_self (hσr ▸ mem_range_self s)
    have h2 := hK (σ s, x) ⟨h1, mem_univ x⟩
    rw [norm_norm] at h2
    rw [norm_smul, Real.norm_of_nonneg (hσ0 s).le, mul_right_comm]
    exact mul_le_mul (hσe s) h2 (norm_nonneg _)
      (mul_nonneg (sub_pos.2 hαβ).le (Real.exp_pos _).le)
  refine ⟨σ, _, hσ, hσ0, hσr, hσα, hσβ, hC, fun x l c f hc hcR hf => ?_⟩
  refine V.integral_fderiv_eq_zero hR hχ (ha.comp hσ) ((hw.comp hσ).smul
    (contDiff_infty_iff_deriv.1 hσ).2) one_pos hC finite_empty (fun _ h => h.elim) (fun D _ => ?_)
      hc hcR hf fun _ h => h.elim
  have h1 := integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
    (fun s _ => (hσ.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt)
    ((strictMono_of_deriv_pos hσ0).monotone.monotoneOn univ)
    fun t => deriv (fun s : ℝ => D.eval e χ (V.connection (a t + s • w t))) 0
  rw [image_univ, hσr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hαβ.le,
    h D, setIntegral_univ] at h1
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun s => ?_)) h1.symm
  have h2 := deriv_comp_mul_left (deriv σ s)
    (fun r : ℝ => D.eval e χ (V.connection (a (σ s) + r • w (σ s)))) 0
  rw [mul_zero] at h2
  rw [← h2]
  simp only [smul_smul, mul_comm]

include ht₀ hne

/-- **The factor is constant** to first order. -/
theorem deriv_eq_zero {r : ℝ → ℝ} (hr : ContDiffAt ℝ 1 r t₀)
    (h4 : ∀ᶠ t in 𝓝 t₀, w t = r t • pathVelocity a t) : deriv r t₀ = 0 := by
  have hαβ := ht₀.1.trans ht₀.2
  obtain ⟨σ, C, hσ, hσ0, hσr, hσα, hσβ, hC, h0⟩ := h.exists_line hR hχ ha hw hαβ
  obtain ⟨s₀, rfl⟩ : t₀ ∈ range σ := hσr ▸ ht₀
  have hσi := (strictMono_of_deriv_pos hσ0).injective
  have hσs (s : ℝ) : σ s ∈ Icc α β := Ioo_subset_Icc_self (hσr ▸ mem_range_self s)
  have hσc : ContinuousAt σ s₀ := hσ.continuous.continuousAt
  have hA (s : ℝ) := V.isConnection_connection (ha.isConnection (σ s))
  have h1 := deriv_eq_zero_of_twin e (A := fun s => V.connection (a (σ s)))
    (w := fun s => V.form (deriv σ s • w (σ s))) (r := r ∘ σ) (t₀ := s₀)
    (V.isSmoothPath_connection (ha.comp hσ)) hA (V.isConnection_connection (ha.isConnection α))
    (V.isConnection_connection (ha.isConnection β)) (V.tendstoUniformly_connection ha hσα)
    (V.tendstoUniformly_connection ha hσβ) (fun s hs => hne _ (hσs s) (hσi.ne hs))
    (hne α (left_mem_Icc.2 hαβ.le) ht₀.1.ne) (hne β (right_mem_Icc.2 hαβ.le) ht₀.2.ne') (h0 x)
    (hr.comp s₀ (hσ.of_le (by simp)).contDiffAt) ?_
  · rw [deriv_comp s₀ (hr.differentiableAt one_ne_zero) (hσ.differentiable (by simp) s₀)] at h1
    exact (mul_eq_zero.1 h1).resolve_right (hσ0 s₀).ne'
  · filter_upwards [hσc.eventually h4] with s hs
    rw [V.formVelocity_connection (ha.comp hσ), ha.velocity_comp hσ, hs]
    funext i y
    simp [form, smul_smul, mul_comm]

include hU hR' hx hirr h1 h2

/-- **The forms at a simple time** are multiples of the velocity. -/
theorem exists_eq_smul_velocity [ConnectedSpace X] (h3 : F.covDivergence (a t₀) (w t₀) = 0) :
    ∃ r : ℝ, w t₀ = r • pathVelocity a t₀ := by
  have : PreconnectedSpace U := ⟨by simpa using hU.isPreconnected isOpen_univ isPreconnected_univ⟩
  have hαβ := ht₀.1.trans ht₀.2
  obtain ⟨σ, C, hσ, hσ0, hσr, hσα, hσβ, hC, h0⟩ := h.exists_line hR hχ ha hw hαβ
  obtain ⟨s₀, rfl⟩ : t₀ ∈ range σ := hσr ▸ ht₀
  have hσi := (strictMono_of_deriv_pos hσ0).injective
  have hσs (s : ℝ) : σ s ∈ Icc α β := Ioo_subset_Icc_self (hσr ▸ mem_range_self s)
  have hσ' := (contDiff_infty_iff_deriv.1 hσ).2
  have ha' := ha.comp hσ
  have hw' := (hw.comp hσ).smul hσ'
  have hA (s : ℝ) := V.isConnection_connection (ha.isConnection (σ s))
  have hd {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : F.IsConnection b)
      (h : F.covDivergence (a (σ s₀)) b = 0) :
      F.covDivergence (a (σ s₀)) (deriv σ s₀ • b) = 0 := funext fun y => by
    rw [covDivergence_smul (hb.1.isDiffAt y), h, Pi.zero_apply, smul_zero]
  have hv := ha.velocity_comp hσ s₀
  have hdv := hd (ha.velocity.isConnection _) h2
  rw [← hv] at hdv
  have hv0 (ξ : U → ℍ[ℝ]) (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ) (_ : ∀ y, (ξ y).re = 0) :
      InstantonFloer.Closed.covDeriv e (V.connection (a (σ s₀))) ξ ≠
        formVelocity (fun s => V.connection (a (σ s))) s₀ := fun h => by
    rw [V.formVelocity_connection ha'] at h
    have h4 := V.eq_zero_of_covDeriv hU (ha.isConnection _) (ha'.velocity.isConnection s₀) hdv hξ h
    rw [hv] at h4
    exact h1 ((smul_eq_zero.1 h4).resolve_left (hσ0 s₀).ne')
  obtain ⟨r, ξ, hξ, -, hξw⟩ := exists_eq_smul_add_covDeriv e
    (A := fun s => V.connection (a (σ s))) (w := fun s => V.form (deriv σ s • w (σ s)))
    (t₀ := s₀) (S := ∅) (V.isSmoothPath_connection ha') hA (V.isSmoothPath_form hw')
    (fun s => V.isConnection_form (hw'.isConnection s)) one_pos
    (fun s i y => (V.norm_form_le i y).trans (hC s y.1.1))
    (V.isConnection_connection (ha.isConnection α)) (V.isConnection_connection (ha.isConnection β))
    (V.tendstoUniformly_connection ha hσα) (V.tendstoUniformly_connection ha hσβ)
    (V.span_loopTransports_eq_top hU hR hR' (ha.isConnection _) hirr hx) hv0
    (fun s hs => hne _ (hσs s) (hσi.ne hs)) (hne α (left_mem_Icc.2 hαβ.le) ht₀.1.ne)
    (hne β (right_mem_Icc.2 hαβ.le) ht₀.2.ne') finite_empty (fun _ h => h.elim)
    fun l c f hc hcR hf _ => h0 x l c f hc hcR hf
  rw [V.formVelocity_connection ha'] at hξw
  have h4 := V.eq_smul_of_form_eq hU (ha.isConnection _) (ha'.velocity.isConnection s₀)
    (hw'.isConnection s₀) hdv (hd (hw.isConnection _) h3) hξ hξw
  refine ⟨r, smul_right_injective _ (hσ0 s₀).ne' (h4.trans ?_)⟩
  rw [hv]
  exact smul_comm _ _ _

end IsUnseen

end QuaternionBundle.Trivialization

end FurtherProofs.Orbifold
