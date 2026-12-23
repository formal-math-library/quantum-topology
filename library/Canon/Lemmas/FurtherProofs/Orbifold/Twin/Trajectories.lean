/-
Cylinder functions of twin traces detect solutions along trajectories.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.TimeEval
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.UniformLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Velocity
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Full
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.ThinTori
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.TimeTwin

/-!
# Detection along trajectories by twin traces

Let a bundle over a closed orbifold be trivial over a full part.  A solution of the adjoint of the
linearised equation along a trajectory, which decays exponentially, is seen by a cylinder function
of twin traces if the trajectory starts at a connection which is irreducible over the region of the
second loops.  The function can be chosen such that it vanishes near finitely many given
connections.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.integral_fderiv_eq_zero`: from cylinder
  functions to functions of twin traces.
* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.eq_smul_of_form_eq`: coclosed forms.
* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.exists_integral_deriv_eval_ne_zero`:
  **detection along trajectories**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory TopologicalSpace
open InstantonFloer.Closed (OrientedFrame Form)
open FarTopology.InstantonClosed (IsFlatPath curveTransport formVelocity loopVariation
  tendsto_curveTransport_uniform)
open FurtherProofs.InstantonKnot (integrable_exp_neg_mul_abs measurable_deriv_eval pathForm
  pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

/-- Finitely many vectors which span the space still do so after a small change. -/
private theorem eventually_span_eq_top {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {l : Filter ι} {s : ι → Set V} {s₀ : Set V}
    (h : Submodule.span ℝ s₀ = ⊤)
    (hs : ∀ v ∈ s₀, ∃ f : ι → V, (∀ i, f i ∈ s i) ∧ Tendsto f l (𝓝 v)) :
    ∀ᶠ i in l, Submodule.span ℝ (s i) = ⊤ := by
  let b := Module.Basis.ofSpan h.ge
  have := FiniteDimensional.fintypeBasisIndex b
  choose f hf hf' using fun j => hs (b j) (Module.Basis.ofSpan_subset h.ge (mem_range_self j))
  filter_upwards [(tendsto_pi_nhds.2 hf').eventually
    (isOpen_setOfPred_linearIndependent.mem_nhds b.linearIndependent)] with i hi
  refine top_unique ((hi.span_eq_top_of_card_eq_finrank'
    (Module.finrank_eq_card_basis b).symm).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨j, rfl⟩
  exact hf j i

namespace QuaternionBundle.Trivialization

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [T2Space X]
  {T : MetricFrame (𝓡 3) X 3} {U : Opens (RegularPart (𝓡 3) X)}
  {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o} {F : QuaternionBundle T}
  (V : F.Trivialization e) {a w : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- If the derivatives of all cylinder functions which vanish near given connections have integral
zero along a path, then so have those of the functions of twin traces which do. -/
theorem integral_fderiv_eq_zero {R : Set X} (hR : IsOpen R) {χ : (ℝ → U) → ℝ}
    (hχ : IsSign {y : U | y.1.1 ∈ R} χ) (ha : F.IsConnectionPath a) (hw : F.IsConnectionPath w)
    {C δ : ℝ} (hδ : 0 < δ) (hC : ∀ t x, ‖w t x‖ ≤ C * Real.exp (-δ * |t|))
    {Γ : Set (((ℝ → U) → ℝ) × Form U)} (hΓ : Γ.Finite)
    (hΓ' : ∀ γ ∈ Γ, IsSign {y : U | y.1.1 ∈ R} γ.1 ∧ InstantonFloer.Closed.IsConnection γ.2)
    (h0 : ∀ D : TwinData {y : U | y.1.1 ∈ R}, (∀ γ ∈ Γ, ∃ ε > 0, ∀ B,
      InstantonFloer.Closed.IsConnection B → (∀ i y, ‖(B - γ.2) i y‖ ≤ ε) → D.eval e γ.1 B = 0) →
        ∫ t, deriv (fun s : ℝ => D.eval e χ (V.connection (a t + s • w t))) 0 = 0)
    {l : ℕ} {x : U} {c : Fin l → Fin 2 → ℝ → U} (hc : ∀ k j, IsFlatPath x x (c k j))
    (hcR : ∀ k, range (c k 1) ⊆ {y : U | y.1.1 ∈ R}) {f : (Fin l → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hnear : ∀ γ ∈ Γ, ∀ᶠ v in 𝓝 fun k => (χ * γ.1) (c k 1) *
      twin fun j => curveTransport e γ.2 (c k j) 1, f v = 0) :
    ∫ t, fderiv ℝ f (fun k => twin fun j => curveTransport e (V.connection (a t)) (c k j) 1)
      (fun k => loopVariation e twin (c k) (V.connection (a t)) (V.form (w t))) = 0 := by
  have : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional (𝓡 3)
  have hχ1 (k : Fin l) : χ (c k 1) * χ (c k 1) = 1 := by
    rcases hχ.eq_one_or (c k 1) with h | h <;> simp [h]
  let L : (Fin l → ℝ) →L[ℝ] Fin l → ℝ :=
    ContinuousLinearMap.pi fun k => χ (c k 1) • ContinuousLinearMap.proj k
  have hL (v : Fin l → ℝ) : L (fun k => χ (c k 1) * v k) = v := funext fun k => by
    show χ (c k 1) * (χ (c k 1) * v k) = v k
    rw [← mul_assoc, hχ1, one_mul]
  obtain ⟨D, hD⟩ := exists_seq_twinData e (hR.preimage (isOpenEmbedding_val.continuous.comp
    continuous_subtype_val)) hc hcR (hf.comp L.contDiff)
  obtain ⟨hDl, ⟨K, hK⟩, -⟩ := hD χ hχ
  have hac (t : ℝ) := V.isConnection_connection (ha.isConnection t)
  have hwc (t : ℝ) := V.isConnection_form (hw.isConnection t)
  have h1 : ∀ᶠ n in atTop, ∀ γ ∈ Γ, ∃ ε > 0, ∀ B, InstantonFloer.Closed.IsConnection B →
      (∀ i y, ‖(B - γ.2) i y‖ ≤ ε) → (D n).eval e γ.1 B = 0 := by
    refine (eventually_all_finite hΓ).2 fun γ hγ => ?_
    have h2 : L (fun k => γ.1 (c k 1) * twin fun j => curveTransport e γ.2 (c k j) 1) =
        fun k => (χ * γ.1) (c k 1) * twin fun j => curveTransport e γ.2 (c k j) 1 :=
      funext fun k => (mul_assoc _ _ _).symm
    obtain ⟨ε, hε, hz⟩ := (hD γ.1 (hΓ' γ hγ).1).2.2 γ.2 (hΓ' γ hγ).2
      ((L.continuous.tendsto' _ _ h2).eventually (hnear γ hγ))
    exact hz.mono fun n hn => ⟨ε, hε, hn⟩
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence
    (fun t => K * (C * Real.exp (-δ * |t|))) (fun n => (measurable_deriv_eval e _
      (V.isSmoothPath_connection ha) hac (V.isSmoothPath_form hw) hwc).aestronglyMeasurable)
    (((integrable_exp_neg_mul_abs hδ).const_mul C).const_mul K)
    (fun n => ae_of_all _ fun t => hK n _ _ _ (hac t) (hwc t) ((norm_nonneg _).trans (hC t x.1.1))
      fun i y => (V.norm_form_le i y).trans (hC t y.1.1))
    (ae_of_all _ fun t => ?_))
    (tendsto_const_nhds.congr' (h1.mono fun n hn => ?_))
  · have h2 := hDl _ _ (hac t) (hwc t)
    rwa [fderiv_comp _ (hf.differentiable (by simp)).differentiableAt L.differentiableAt, L.fderiv,
      ContinuousLinearMap.comp_apply, hL, hL] at h2
  · have h2 := h0 (D n) hn
    simp only [connection_add_smul] at h2
    exact h2.symm

variable [CompactSpace X]

/-- **Coclosed forms which are equal up to the gauge orbit** over a full part are equal: if `w` is a
multiple of `v` plus a tangent to the orbit there, then it is this multiple. -/
theorem eq_smul_of_form_eq (hU : IsFull U) {a v w : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.IsConnection a) (hv : F.IsConnection v) (hw : F.IsConnection w)
    (hdv : F.covDivergence a v = 0) (hdw : F.covDivergence a w = 0) {r : ℝ} {ξ : U → ℍ[ℝ]}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ)
    (h : V.form w = r • V.form v + InstantonFloer.Closed.covDeriv e (V.connection a) ξ) :
    w = r • v := by
  have h3 := hv.1.const_smul r
  refine sub_eq_zero.1 (V.eq_zero_of_covDeriv hU ha (b := w - r • v) ⟨hw.1.sub h3, fun x i => ?_⟩
    (funext fun x => ?_) hξ ?_)
  · simp [hw.2 x i, hv.2 x i]
  · refine (QuaternionBundle.covDivergence_sub (hw.1.isDiffAt x) (h3.isDiffAt x)).trans ?_
    have h4 := QuaternionBundle.covDivergence_smul (A := a) (hv.1.isDiffAt x) r
    rw [hdv, Pi.zero_apply, smul_zero] at h4
    rw [hdw, Pi.zero_apply, zero_sub, neg_eq_zero]
    exact h4
  · rw [eq_sub_of_add_eq' h.symm]
    funext i y
    simp [form]

variable [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {S : SliceTerm F}
  {α β : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **Detection along trajectories**, by cylinder functions of twin traces which vanish near given
connections.  Connections on the bundle with the same twin traces differ by a map `G` which keeps
gradient lines and their energy, and those with the twin traces of a given connection are
critical. -/
theorem exists_integral_deriv_eval_ne_zero (hU : IsFull U) {R : Set X} (hR : IsOpen R)
    (hR' : IsPreconnected R) {x : U} (hx : x.1.1 ∈ R) {χ : (ℝ → U) → ℝ}
    (hχ : IsSign {y : U | y.1.1 ∈ R} χ) (ha : S.IsFlowLine univ a) (hne : ∃ t, a t ≠ a 0)
    (hα : S.IsCritical α) (hβ : S.IsCritical β)
    (hlα : ∀ x, Tendsto (fun t => a t x) atBot (𝓝 (α x)))
    (hlβ : ∀ x, Tendsto (fun t => a t x) atTop (𝓝 (β x))) {C δ : ℝ} (hδ : 0 < δ)
    (hv : ∀ t x, ‖pathVelocity a t x‖ ≤ C * Real.exp (-δ * |t|)) (hirr : F.IsIrreducibleOver R α)
    (hsym : ∀ b b', F.IsConnection b → F.IsConnection b' → Submodule.span ℝ
      (loopTransports e (V.connection b) {y : U | y.1.1 ∈ R} x) = ⊤ →
        IsTwin e {y : U | y.1.1 ∈ R} x 1 (V.connection b) (V.connection b') →
          ∃ G : (X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ],
            G b = b' ∧ ∀ a, S.IsFlowLine univ a → S.IsFlowLine univ (fun t => G (a t)) ∧
              ∀ t, F.sliceEnergy (pathForm fun t => G (a t)) t = F.sliceEnergy (pathForm a) t)
    (hw : F.IsConnectionPath w) (hC : ∀ t x, ‖w t x‖ ≤ C * Real.exp (-δ * |t|))
    (hd : ∀ t, F.covDivergence (a t) (w t) = 0)
    (heq : ∀ t x, HasDerivAt (fun s => w s x) (WithLp.toLp 2 fun i =>
      F.covExtDeriv (a t) (w t) (i + 1) (i + 2) x + S.deriv (a t) (w t) x i) t) (hw0 : w ≠ 0)
    {Γ : Set (((ℝ → U) → ℝ) × Form U)} (hΓ : Γ.Finite)
    (hΓ' : ∀ γ ∈ Γ, IsSign {y : U | y.1.1 ∈ R} γ.1 ∧ InstantonFloer.Closed.IsConnection γ.2 ∧
      ∀ b, F.IsConnection b → Submodule.span ℝ
        (loopTransports e (V.connection b) {y : U | y.1.1 ∈ R} x) = ⊤ →
          IsTwin e {y : U | y.1.1 ∈ R} x (χ * γ.1) (V.connection b) γ.2 → S.IsCritical b) :
    ∃ D : TwinData {y : U | y.1.1 ∈ R},
      (∫ t, deriv (fun s : ℝ => D.eval e χ (V.connection (a t + s • w t))) 0) ≠ 0 ∧
        ∀ γ ∈ Γ, ∃ ε > 0, ∀ B, InstantonFloer.Closed.IsConnection B →
          (∀ i y, ‖(B - γ.2) i y‖ ≤ ε) → D.eval e γ.1 B = 0 := by
  by_contra hcon
  have : PreconnectedSpace U := ⟨by
    simpa using hU.isPreconnected isOpen_univ isPreconnected_univ⟩
  have hac := ha.isConnectionPath
  have hac' := hac.isConnection
  have hvc := hac.velocity.isConnection
  have hwc := hw.isConnection
  have hC0 : 0 ≤ C := by
    obtain ⟨x⟩ : Nonempty X := inferInstance
    simpa using (norm_nonneg _).trans (hv 0 x)
  have hexp (t : ℝ) : Real.exp (-δ * |t|) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
  have hcr (t : ℝ) : ¬ S.IsCritical (a t) := fun hc => by
    obtain ⟨s, hs⟩ := hne
    exact hs ((ha.eq_const hc s).trans (ha.eq_const hc 0).symm)
  have hdv (t : ℝ) : F.covDivergence (a t) (pathVelocity a t) = 0 := funext fun x => by
    exact ha.divergence_velocity (mem_univ t) x
  have hn (t : ℝ) (i : Fin 3) (x : U) :
      ‖V.form (pathVelocity a t) i x‖ ≤ C * Real.exp (-δ * |t|) :=
    (V.norm_form_le i x).trans (hv t x.1.1)
  have huα (i : Fin 3) :
      TendstoUniformly (fun t => V.connection (a t) i) (V.connection α i) atBot :=
    tendstoUniformly_atBot hδ (V.hasDerivAt_connection hac · i) (hn · i)
      fun x => V.tendsto_connection (hlα x.1.1) i
  have huβ (i : Fin 3) :
      TendstoUniformly (fun t => V.connection (a t) i) (V.connection β i) atTop :=
    tendstoUniformly_atTop hδ (V.hasDerivAt_connection hac · i) (hn · i)
      fun x => V.tendsto_connection (hlβ x.1.1) i
  -- at early times the transports span all quaternions
  have hspan : ∀ᶠ t in atBot, Submodule.span ℝ
      (loopTransports e (V.connection (a t)) {y : U | y.1.1 ∈ R} x) = ⊤ := by
    refine eventually_span_eq_top (V.span_loopTransports_eq_top hU hR hR' hα.1 hirr hx) ?_
    rintro _ ⟨y, hy, hyR, rfl⟩
    exact ⟨_, fun t => ⟨y, hy, hyR, rfl⟩, tendsto_curveTransport_uniform e hy.1
      (fun t => V.isConnection_connection (hac' t)) (V.isConnection_connection hα.1) huα⟩
  refine hw0 (ha.eq_zero_of_eventually_eq_smul_velocity (C := C) (fun x => ?_) hw (fun t x => ?_)
    heq (hspan.mono fun t₀ ht₀ => ?_))
  · refine squeeze_zero_norm (hv · x) ?_
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_abs_atBot_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul C
  · exact (hC t x).trans (mul_le_of_le_one_right hC0 (hexp t))
  have hcrit {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : S.IsCritical b) :
      ¬IsTwin e {y : U | y.1.1 ∈ R} x 1 (V.connection (a t₀)) (V.connection b) := fun h => by
    obtain ⟨G, hG, hG'⟩ := hsym _ _ (hac' t₀) hb.1 ht₀ h
    refine hcr t₀ (ha.isCritical_of_sliceEnergy_eq_zero ?_)
    rw [← (hG' a ha).2, (hG' a ha).1.sliceEnergy_eq, hG]
    simp [(S.isCritical_iff.1 hb).2]
  have htimes (t : ℝ) (ht : t ≠ t₀) :
      ¬IsTwin e {y : U | y.1.1 ∈ R} x 1 (V.connection (a t₀)) (V.connection (a t)) := fun h => by
    obtain ⟨G, hG, hG'⟩ := hsym _ _ (hac' t₀) (hac' t) ht₀ h
    have h1 := (hG' a ha).1.eq_of_eq (ha.comp_add (t - t₀)) (t₀ := t₀) (by simp [hG])
    obtain ⟨s, hs⟩ := hne
    refine hs (ha.eq_of_periodic (hac.integrable_sliceEnergy hδ hv) (sub_ne_zero.2 ht)
      (fun s => ?_) s 0)
    rw [← (hG' a ha).2 s, (hG' a ha).1.sliceEnergy_eq, ha.sliceEnergy_eq]
    simp only [congrFun h1 s]
  have hvel (ξ : U → ℍ[ℝ]) (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ) (_ : ∀ x, (ξ x).re = 0) :
      InstantonFloer.Closed.covDeriv e (V.connection (a t₀)) ξ ≠
        formVelocity (fun t => V.connection (a t)) t₀ := fun h1 => by
    rw [V.formVelocity_connection hac t₀] at h1
    have h2 := V.eq_zero_of_covDeriv hU (hac' t₀) (hvc t₀) (hdv t₀) hξ h1
    refine hcr t₀ (S.isCritical_iff.2 ⟨hac' t₀, fun x => neg_eq_zero.1 ?_⟩)
    rw [← ha.velocity_eq (mem_univ t₀), h2, Pi.zero_apply]
  obtain ⟨r, ξ, hξ, hre, hξw⟩ := exists_eq_smul_add_covDeriv e
    (A := fun t => V.connection (a t)) (w := fun t => V.form (w t)) (C := C) (δ := δ)
    (α := V.connection α) (β := V.connection β) (t₀ := t₀) (R := {y : U | y.1.1 ∈ R}) (x := x)
    (S := (fun γ => (χ * γ.1, γ.2)) '' Γ)
    (V.isSmoothPath_connection hac) (fun t => V.isConnection_connection (hac' t))
    (V.isSmoothPath_form hw) (fun t => V.isConnection_form (hwc t)) hδ
    (fun t i y => (V.norm_form_le i y).trans (hC t y.1.1)) (V.isConnection_connection hα.1)
    (V.isConnection_connection hβ.1) huα huβ ht₀ hvel htimes (hcrit hα) (hcrit hβ)
    (hΓ.image _) (forall_mem_image.2 fun γ hγ h1 => hcr t₀ ((hΓ' γ hγ).2.2 _ (hac' t₀) ht₀ h1))
    (fun l c f hc hcR hf hnear => V.integral_fderiv_eq_zero hR hχ hac hw hδ hC hΓ
      (fun γ hγ => ⟨(hΓ' γ hγ).1, (hΓ' γ hγ).2.1⟩)
      (fun D hD => by_contra fun hne => hcon ⟨D, hne, hD⟩) hc hcR hf
        fun γ hγ => hnear _ (mem_image_of_mem _ hγ))
  rw [V.formVelocity_connection hac t₀] at hξw
  exact ⟨r, V.eq_smul_of_form_eq hU (hac' t₀) (hvc t₀) (hwc t₀) (hdv t₀) (hd t₀) hξ hξw⟩

end QuaternionBundle.Trivialization

end FurtherProofs.Orbifold
