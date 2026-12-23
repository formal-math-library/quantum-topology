/-
Cylinder functions over a trivialised part of an orbifold detect solutions along trajectories.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.NonnegativeFunctions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.TimeEval
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.UniformLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Velocity
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Wide
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.HessianBound
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Velocity
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.FlowLines

/-!
# Detection along trajectories

Let a bundle over a closed orbifold be trivialised over a large part of the regular part.  A
solution of the adjoint of the linearised equation along a trajectory, which decays exponentially,
is seen by a cylinder function over the part.  The function can be chosen such that it vanishes
near finitely many given critical connections.

## Main result

* `QuaternionBundle.Trivialization.IsWide.exists_integral_deriv_eval_ne_zero`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory TopologicalSpace
open InstantonFloer.Closed (CylinderData OrientedFrame Form)
open FarTopology.InstantonClosed (IsFlatPath curveTransport formVelocity loopVariation)
open FurtherProofs.InstantonKnot (IsTestFunction covDeriv_of_integral_loopVariation_near
  integrable_exp_neg_mul_abs measurable_deriv_eval pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

namespace QuaternionBundle.Trivialization

section Path

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {F : QuaternionBundle T} {a w : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (V : F.Trivialization e)
include V

/-- If the derivatives of all non-negative cylinder functions which vanish near given connections
have integral zero along a path, then so have those of the functions of transports which do. -/
private theorem integral_loopVariation_eq_zero [T2Space X] (ha : F.IsConnectionPath a)
    (hw : F.IsConnectionPath w) {C δ : ℝ} (hδ : 0 < δ)
    (hC : ∀ t x, ‖w t x‖ ≤ C * Real.exp (-δ * |t|)) {Γ : Set (X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])}
    (hΓ : Γ.Finite) (hΓ' : ∀ γ ∈ Γ, F.IsConnection γ)
    (h0 : ∀ D : CylinderData U, (∀ b, F.IsConnection b → 0 ≤ D.eval e (V.connection b)) →
      (∀ γ ∈ Γ, ∃ ε > 0, ∀ b, F.IsConnection b → (∀ x, ‖b x - γ x‖ ≤ ε) →
        D.eval e (V.connection b) = 0) →
          ∫ t, deriv (fun s : ℝ => D.eval e (V.connection (a t) + s • V.form (w t))) 0 = 0)
    {S : Set (Form U)} {l : ℕ} {x₀ : U} {c : Fin l → ℝ → U} {f : (Fin l → ℍ[ℝ]) → ℝ}
    (hf : IsTestFunction e S (x₀ := x₀) c f) (hf0 : ∀ v, (∀ j, ‖v j‖ = 1) → 0 ≤ f v)
    (hS : ∀ γ ∈ Γ, V.connection γ ∈ S) :
    ∫ t, loopVariation e f c (V.connection (a t)) (V.form (w t)) = 0 := by
  have : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional (𝓡 3)
  obtain ⟨D, hD0, hD, ⟨K, hK⟩, hvan⟩ := hf.exists_seq_cylinderData hf0
  have hw' (t : ℝ) := V.isConnection_form (hw.isConnection t)
  have h1 : ∀ᶠ n in atTop, ∀ γ ∈ Γ, ∃ ε > 0, ∀ b, F.IsConnection b → (∀ x, ‖b x - γ x‖ ≤ ε) →
      (D n).eval e (V.connection b) = 0 := by
    refine (eventually_all_finite hΓ).2 fun γ hγ => ?_
    obtain ⟨ε, hε, hz⟩ := hvan _ (hS γ hγ) (V.isConnection_connection (hΓ' γ hγ))
    exact hz.mono fun n hn => ⟨ε, hε, fun b hb hbγ => hn _ (V.isConnection_connection hb)
      (V.norm_connection_sub_le hbγ)⟩
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence
    (fun t => K * (C * Real.exp (-δ * |t|))) (fun n => (measurable_deriv_eval e (D n)
      (V.isSmoothPath_connection ha) (fun t => V.isConnection_connection (ha.isConnection t))
        (V.isSmoothPath_form hw) hw').aestronglyMeasurable)
    (((integrable_exp_neg_mul_abs hδ).const_mul C).const_mul K)
    (fun n => ae_of_all _ fun t => hK n _ _ _ (V.isConnection_connection (ha.isConnection t))
      (hw' t) ((norm_nonneg _).trans (hC t x₀.1.1)) fun i x =>
        (V.norm_form_le i x).trans (hC t x.1.1))
    (ae_of_all _ fun t => hD _ _ (V.isConnection_connection (ha.isConnection t)) (hw' t)))
    (tendsto_const_nhds.congr' (h1.mono fun n hn => (h0 (D n) (fun b hb => hD0 n _
      (V.isConnection_connection hb)) hn).symm))

end Path

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [CompactSpace X]
  [T2Space X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {F : QuaternionBundle T} {V : F.Trivialization e} {S : SliceTerm F}
  {a w : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {α β : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **Detection along trajectories**, by non-negative cylinder functions which vanish near given
critical connections. -/
theorem IsWide.exists_integral_deriv_eval_ne_zero (h : V.IsWide)
    (ha : S.IsFlowLine univ a) (hne : ∃ t, a t ≠ a 0) (hα : S.IsCritical α) (hβ : S.IsCritical β)
    (hlα : ∀ x, Tendsto (fun t => a t x) atBot (𝓝 (α x)))
    (hlβ : ∀ x, Tendsto (fun t => a t x) atTop (𝓝 (β x))) {C δ : ℝ} (hδ : 0 < δ)
    (hv : ∀ t x, ‖pathVelocity a t x‖ ≤ C * Real.exp (-δ * |t|))
    (hirr : ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.covForm α f = 0 → f = 0)
    (hw : F.IsConnectionPath w) (hC : ∀ t x, ‖w t x‖ ≤ C * Real.exp (-δ * |t|))
    (hd : ∀ t, F.covDivergence (a t) (w t) = 0)
    (heq : ∀ t x, HasDerivAt (fun s => w s x) (WithLp.toLp 2 fun i =>
      F.covExtDeriv (a t) (w t) (i + 1) (i + 2) x + S.deriv (a t) (w t) x i) t) (hw0 : w ≠ 0)
    {Γ : Set (X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])} (hΓ : Γ.Finite) (hΓ' : ∀ γ ∈ Γ, S.IsCritical γ) :
    ∃ D : CylinderData U, (∀ b, F.IsConnection b → 0 ≤ D.eval e (V.connection b)) ∧
      (∫ t, deriv (fun s : ℝ => D.eval e (V.connection (a t) + s • V.form (w t))) 0) ≠ 0 ∧
        ∀ γ ∈ Γ, ∃ ε > 0, ∀ b, F.IsConnection b → (∀ x, ‖b x - γ x‖ ≤ ε) →
          D.eval e (V.connection b) = 0 := by
  by_contra hcon
  have : PreconnectedSpace U := h.preconnectedSpace
  have hac := ha.isConnectionPath
  have hac' := hac.isConnection
  have hvc := hac.velocity.isConnection
  have hwc := hw.isConnection
  have hC0 : 0 ≤ C := by
    obtain ⟨x⟩ : Nonempty X := inferInstance
    simpa using (norm_nonneg _).trans (hv 0 x)
  have hexp (t : ℝ) : Real.exp (-δ * |t|) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
  -- the path does not meet the classes of critical connections
  have hcr (t : ℝ) : ¬ S.IsCritical (a t) := fun hc => by
    obtain ⟨s, hs⟩ := hne
    exact hs ((ha.eq_const hc s).trans (ha.eq_const hc 0).symm)
  have hcg (t : ℝ) {γ : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hγ : S.IsCritical γ) :
      ¬ F.IsGaugeEquivalent (a t) γ := fun hu => by
    obtain ⟨u, hu, hu'⟩ := hu.symm
    exact hcr t (hu' ▸ hγ.gaugeTransform hu)
  -- there are no parallel sections
  have hpar (t : ℝ) (f : X → ℍ[ℝ]) (hf : F.IsSmooth f) (hf' : ∀ x, (f x).re = 0)
      (hf0 : F.covForm (a t) f = 0) : f = 0 := by
    obtain ⟨ψ, h1, h2, h3, h4⟩ := ha.exists_covForm_eq_zero hf hf' hf0
    have h5 : F.covForm α ψ = 0 := funext fun x => PiLp.ext fun i => by
      refine tendsto_nhds_unique (f := fun s => F.covForm (a s) ψ x i) (l := atBot) ?_
        (by simp [h4])
      simp only [QuaternionBundle.covForm_apply, Ring.lie_def]
      have h6 := ((PiLp.continuous_apply 2 _ i).tendsto _).comp (hlα x)
      exact ((h6.mul_const _).sub (h6.const_mul _)).const_add _
    have h6 := hirr ψ h1 h2 h5
    exact funext fun x => norm_eq_zero.1 (by rw [← h3, h6, Pi.zero_apply, norm_zero])
  have hdv (t : ℝ) : F.covDivergence (a t) (pathVelocity a t) = 0 := funext fun x => by
    exact ha.divergence_velocity (mem_univ t) x
  refine hw0 (ha.eq_zero_of_eventually_eq_smul_velocity (C := C) (fun x => ?_) hw (fun t x => ?_)
    heq (.of_forall fun t₀ => ?_))
  · refine squeeze_zero_norm (hv · x) ?_
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_abs_atBot_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul C
  · exact (hC t x).trans (mul_le_of_le_one_right hC0 (hexp t))
  have hn (t : ℝ) (i : Fin 3) (x : U) :
      ‖V.form (pathVelocity a t) i x‖ ≤ C * Real.exp (-δ * |t|) :=
    (V.norm_form_le i x).trans (hv t x.1.1)
  have h1 (ξ : U → ℍ[ℝ]) (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ) (_ : ∀ x, (ξ x).re = 0) :
      InstantonFloer.Closed.covDeriv e (V.connection (a t₀)) ξ ≠
        formVelocity (fun t => V.connection (a t)) t₀ := fun h2 => by
    rw [V.formVelocity_connection hac] at h2
    have h3 := h.eq_zero_of_covDeriv (hac' t₀) (hvc t₀) (hdv t₀) hξ h2
    refine hcr t₀ (S.isCritical_iff.2 ⟨hac' t₀, fun x => neg_eq_zero.1 ?_⟩)
    rw [← ha.velocity_eq (mem_univ t₀), h3, Pi.zero_apply]
  have h2 (t : ℝ) (ht : t ≠ t₀) (g : U → ℍ[ℝ]) (hg : g ∈ InstantonFloer.Closed.gaugeGroup U) :
      InstantonFloer.Closed.gaugeTransform e g (V.connection (a t₀)) ≠ V.connection (a t) :=
    fun h3 => by
    obtain ⟨u, hu, hu'⟩ := h.isGaugeEquivalent (hac' t₀) (hac' t) hg h3
    obtain ⟨s, hs⟩ := hne
    have h4 := ha.eq_of_gaugeTransform_eq (hac.integrable_sliceEnergy hδ hv) hu ht.symm hu'
    exact hs ((h4 s).trans (h4 0).symm)
  obtain ⟨x₀, n, c₁, hc₁, η, hη, hsep⟩ := h.exists_separating (hac' t₀) (hpar t₀) hΓ
    fun γ hγ => ⟨(hΓ' γ hγ).1, hcg t₀ (hΓ' γ hγ)⟩
  obtain ⟨r, ξ, hξ, hre, hξw⟩ := covDeriv_of_integral_loopVariation_near e
    (A := fun t => V.connection (a t)) (w := fun t => V.form (w t)) (C := C) (δ := δ)
    (α := V.connection α) (β := V.connection β) (t₀ := t₀)
    (S := {γ | InstantonFloer.Closed.IsConnection γ ∧ η / 2 ≤ ∑ j, ((curveTransport e γ (c₁ j) 1).re
      - (curveTransport e (V.connection (a t₀)) (c₁ j) 1).re) ^ 2})
    (V.isSmoothPath_connection hac) (fun t => V.isConnection_connection (hac' t))
    (V.isSmoothPath_form hw) (fun t => V.isConnection_form (hwc t)) hδ
    (fun t i x => (V.norm_form_le i x).trans (hC t x.1.1))
    (fun t i x => V.formVelocity_connection hac t ▸
      (hn t i x).trans (mul_le_of_le_one_right hC0 (hexp t)))
    (V.isConnection_connection hα.1) (V.isConnection_connection hβ.1)
    (fun i => tendstoUniformly_atBot hδ (V.hasDerivAt_connection hac · i) (hn · i)
      fun x => V.tendsto_connection (hlα x.1.1) i)
    (fun i => tendstoUniformly_atTop hδ (V.hasDerivAt_connection hac · i) (hn · i)
      fun x => V.tendsto_connection (hlβ x.1.1) i)
    (h.isIrreducible (hac' t₀) (hpar t₀)) h1 h2
    (fun g hg heq => hcg t₀ hα (h.isGaugeEquivalent (hac' t₀) hα.1 hg heq))
    (fun g hg heq => hcg t₀ hβ (h.isGaugeEquivalent (hac' t₀) hβ.1 hg heq))
    (fun γ hγ => hγ.1) hc₁ (half_pos hη) (fun γ hγ => hγ.2)
    (fun l x₁ c f hc hf hinv hnear => IsTestFunction.integral_loopVariation_eq_zero
      (V.isSmoothPath_connection hac) (fun t => V.isConnection_connection (hac' t))
      (V.isSmoothPath_form hw) (fun t => V.isConnection_form (hwc t)) hδ
      (fun t i x => (V.norm_form_le i x).trans (hC t x.1.1)) hc₁ hη
      (fun l x₀ c f hf hf0 => V.integral_loopVariation_eq_zero hac hw hδ hC hΓ
        (fun γ hγ => (hΓ' γ hγ).1)
        (fun D hD0 hD => by_contra fun hne => hcon ⟨D, hD0, hne, hD⟩) hf hf0
        fun γ hγ => ⟨V.isConnection_connection (hΓ' γ hγ).1, hsep γ hγ⟩)
      ⟨hc, hf, hinv, hnear⟩)
  have h3 := (hvc t₀).1.const_smul r
  refine ⟨r, sub_eq_zero.1 (h.eq_zero_of_covDeriv (hac' t₀) (b := w t₀ - r • pathVelocity a t₀)
    ⟨(hwc t₀).1.sub h3, fun x i => ?_⟩ (funext fun x => ?_) hξ ?_)⟩
  · simp [(hwc t₀).2 x i, (hvc t₀).2 x i]
  · refine (QuaternionBundle.covDivergence_sub ((hwc t₀).1.isDiffAt x) (h3.isDiffAt x)).trans ?_
    have h4 := QuaternionBundle.covDivergence_smul (A := a t₀) ((hvc t₀).1.isDiffAt x) r
    rw [hdv, Pi.zero_apply, smul_zero] at h4
    rw [hd, Pi.zero_apply, zero_sub, neg_eq_zero]
    exact h4
  · rw [V.formVelocity_connection hac] at hξw
    rw [eq_sub_of_add_eq' hξw.symm]
    funext i x
    simp [form]

end QuaternionBundle.Trivialization

end FurtherProofs.Orbifold
