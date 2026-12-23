/-
Cylinder functions over a part of an orbifold detect solutions along trajectories.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.TimeEval
import Canon.Lemmas.FurtherProofs.InstantonKnot.Tori.Noncompact
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Gauge
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.UniformLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Velocity
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.HessianBound
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Velocity
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.FlowLines

/-!
# Detection along trajectories

Let the regular part of a closed orbifold contain an open set over which the bundle is trivial.  A
solution of the adjoint of the linearised equation along a trajectory, which decays exponentially,
is seen by a cylinder function over the open set.  The function can be chosen such that it vanishes
near finitely many given critical connections.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.exists_integral_deriv_eval_ne_zero`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory TopologicalSpace
open InstantonFloer.Closed (CylinderData OrientedFrame Form)
open FarTopology.InstantonClosed (IsFlatPath IsSmoothPath curveTransport formVelocity loopVariation)
open FurtherProofs.InstantonKnot (covDeriv_of_integral_loopVariation_near exists_seq_cylinderData
  integrable_exp_neg_mul_abs measurable_deriv_eval pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

namespace QuaternionBundle.IsPart

section Path

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {F : QuaternionBundle T} {A₀ : Form U} {a w : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (h : F.IsPart e A₀)
include h

/-- Connections over the part. -/
private theorem isConnection_add {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : F.IsConnection b) :
    InstantonFloer.Closed.IsConnection (A₀ + onPart U b) :=
  h.isConnection.add (h.isConnection_onPart hb)

/-- Paths of connections over the part. -/
private theorem isSmoothPath_add (ha : F.IsConnectionPath a) :
    IsSmoothPath fun t => A₀ + onPart U (a t) := fun i =>
  ((h.isConnection i).1.comp contMDiff_snd).add (h.isSmoothPath_onPart ha i)

/-- If the derivatives of all cylinder functions which vanish near given connections have integral
zero along a path, then so have those of the functions of transports which do. -/
private theorem integral_loopVariation_eq_zero [T2Space X] (ha : F.IsConnectionPath a)
    (hw : F.IsConnectionPath w) {C δ : ℝ} (hδ : 0 < δ)
    (hC : ∀ t x, ‖w t x‖ ≤ C * Real.exp (-δ * |t|)) {Γ : Set (X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])}
    (hΓ : Γ.Finite) (hΓ' : ∀ γ ∈ Γ, F.IsConnection γ)
    (h0 : ∀ D : CylinderData U, (∀ γ ∈ Γ, ∃ ε > 0, ∀ b, F.IsConnection b →
      (∀ x, ‖b x - γ x‖ ≤ ε) → D.eval e (A₀ + onPart U b) = 0) →
        ∫ t, deriv (fun s : ℝ => D.eval e (A₀ + onPart U (a t) + s • onPart U (w t))) 0 = 0)
    {l : ℕ} {x₀ : U} {c : Fin l → ℝ → U} (hc : ∀ j, IsFlatPath x₀ x₀ (c j))
    {f : (Fin l → ℍ[ℝ]) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hinv : ∀ (q : ℍ[ℝ]) (v : Fin l → ℍ[ℝ]), ‖q‖ = 1 → f (fun j => q * v j * star q) = f v)
    (hnear : ∀ γ ∈ Γ, ∀ᶠ q in 𝓝 fun j => curveTransport e (A₀ + onPart U γ) (c j) 1, f q = 0) :
    ∫ t, loopVariation e f c (A₀ + onPart U (a t)) (onPart U (w t)) = 0 := by
  have : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional (𝓡 3)
  obtain ⟨D, hD, ⟨K, hK⟩, hvan⟩ := exists_seq_cylinderData e hc hf hinv
  have hw' (t : ℝ) := h.isConnection_onPart (hw.isConnection t)
  have h1 : ∀ᶠ n in atTop, ∀ γ ∈ Γ, ∃ ε > 0, ∀ b, F.IsConnection b → (∀ x, ‖b x - γ x‖ ≤ ε) →
      (D n).eval e (A₀ + onPart U b) = 0 := by
    refine (eventually_all_finite hΓ).2 fun γ hγ => ?_
    obtain ⟨ε, hε, hz⟩ := hvan _ (h.isConnection_add (hΓ' γ hγ)) (hnear γ hγ)
    refine hz.mono fun n hn => ⟨ε, hε, fun b hb hbγ => hn _ (h.isConnection_add hb) fun i x => ?_⟩
    rw [add_sub_add_left_eq_sub]
    exact (PiLp.norm_apply_le (b x.1.1 - γ x.1.1) i).trans (hbγ _)
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence
    (fun t => K * (C * Real.exp (-δ * |t|))) (fun n => (measurable_deriv_eval e (D n)
      (h.isSmoothPath_add ha) (fun t => h.isConnection_add (ha.isConnection t))
        (h.isSmoothPath_onPart hw) hw').aestronglyMeasurable)
    (((integrable_exp_neg_mul_abs hδ).const_mul C).const_mul K)
    (fun n => ae_of_all _ fun t => hK n _ _ _ (h.isConnection_add (ha.isConnection t)) (hw' t)
      ((norm_nonneg _).trans (hC t x₀.1.1)) fun i x => (PiLp.norm_apply_le _ i).trans (hC t x.1.1))
    (ae_of_all _ fun t => hD _ _ (h.isConnection_add (ha.isConnection t)) (hw' t)))
    (tendsto_const_nhds.congr' (h1.mono fun n hn => (h0 (D n) hn).symm))

end Path

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [CompactSpace X]
  [T2Space X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {F : QuaternionBundle T} {A₀ : Form U} {S : SliceTerm F}
  {a w : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {α β : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **Detection along trajectories**, by cylinder functions which vanish near given critical
connections. -/
theorem exists_integral_deriv_eval_ne_zero (h : F.IsPart e A₀)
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
    ∃ D : CylinderData U,
      (∫ t, deriv (fun s : ℝ => D.eval e (A₀ + onPart U (a t) + s • onPart U (w t))) 0) ≠ 0 ∧
        ∀ γ ∈ Γ, ∃ ε > 0, ∀ b, F.IsConnection b → (∀ x, ‖b x - γ x‖ ≤ ε) →
          D.eval e (A₀ + onPart U b) = 0 := by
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
  -- gauge transformations over the part come from the orbifold
  have hgauge (t : ℝ) {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : F.IsConnection b) {g : U → ℍ[ℝ]}
      (hg : g ∈ InstantonFloer.Closed.gaugeGroup U) (h1 : InstantonFloer.Closed.gaugeTransform e g
        (A₀ + onPart U (a t)) = A₀ + onPart U b) : F.IsGaugeEquivalent (a t) b := by
    obtain ⟨u, hu, -, hu'⟩ := h.exists_mem_gaugeGroup (hac' t) hb hg h1
    exact ⟨u, hu, hu'⟩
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
  -- coclosed forms which are exact over the part
  have hcov (t : ℝ) {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : F.IsConnection b)
      (hb0 : F.covDivergence (a t) b = 0) {ξ : U → ℍ[ℝ]} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ)
      (h1 : InstantonFloer.Closed.covDeriv e (A₀ + onPart U (a t)) ξ = onPart U b) : b = 0 :=
    h.eq_zero_of_covDeriv (hac' t) hb hb0 hξ h1
  have hdv (t : ℝ) : F.covDivergence (a t) (pathVelocity a t) = 0 := funext fun x => by
    exact ha.divergence_velocity (mem_univ t) x
  have hderiv (i : Fin 3) (t : ℝ) (x : U) : HasDerivAt (fun s => (A₀ + onPart U (a s)) i x)
      (onPart U (pathVelocity a t) i x) t :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℍ[ℝ]) i).hasFDerivAt.comp_hasDerivAt t
      (MetricBundle.hasDerivAt_cylinder
        (hac.isSmooth.isDiffAt (t, x.1.1))).differentiableAt.hasDerivAt).const_add (A₀ i x)
  have hvel (t : ℝ) :
      formVelocity (fun t => A₀ + onPart U (a t)) t = onPart U (pathVelocity a t) :=
    funext fun i => funext fun x => (hderiv i t x).deriv
  refine hw0 (ha.eq_zero_of_eventually_eq_smul_velocity (C := C) (fun x => ?_) hw (fun t x => ?_)
    heq (.of_forall fun t₀ => ?_))
  · refine squeeze_zero_norm (hv · x) ?_
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_abs_atBot_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul C
  · exact (hC t x).trans (mul_le_of_le_one_right hC0 (hexp t))
  have hn (t : ℝ) (i : Fin 3) (x : U) :
      ‖onPart U (pathVelocity a t) i x‖ ≤ C * Real.exp (-δ * |t|) :=
    (PiLp.norm_apply_le _ i).trans (hv t x.1.1)
  have hlim {γ : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {l : Filter ℝ}
      (hl : ∀ x, Tendsto (fun t => a t x) l (𝓝 (γ x))) (i : Fin 3) (x : U) :
      Tendsto (fun t => (A₀ + onPart U (a t)) i x) l (𝓝 ((A₀ + onPart U γ) i x)) :=
    (((PiLp.continuous_apply 2 _ i).tendsto _).comp (hl x.1.1)).const_add _
  have h1 (ξ : U → ℍ[ℝ]) (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ) (_ : ∀ x, (ξ x).re = 0) :
      InstantonFloer.Closed.covDeriv e (A₀ + onPart U (a t₀)) ξ ≠
        formVelocity (fun t => A₀ + onPart U (a t)) t₀ := fun h2 => by
    rw [hvel t₀] at h2
    have h3 := hcov t₀ (hvc t₀) (hdv t₀) hξ h2
    refine hcr t₀ (S.isCritical_iff.2 ⟨hac' t₀, fun x => neg_eq_zero.1 ?_⟩)
    rw [← ha.velocity_eq (mem_univ t₀), h3, Pi.zero_apply]
  have h2 (t : ℝ) (ht : t ≠ t₀) (g : U → ℍ[ℝ]) (hg : g ∈ InstantonFloer.Closed.gaugeGroup U) :
      InstantonFloer.Closed.gaugeTransform e g (A₀ + onPart U (a t₀)) ≠ A₀ + onPart U (a t) :=
    fun h3 => by
    obtain ⟨u, hu, hu'⟩ := hgauge t₀ (hac' t) hg h3
    obtain ⟨s, hs⟩ := hne
    have h4 := ha.eq_of_gaugeTransform_eq (hac.integrable_sliceEnergy hδ hv) hu ht.symm hu'
    exact hs ((h4 s).trans (h4 0).symm)
  obtain ⟨x₀, n, c₁, hc₁, η, hη, hsep⟩ := h.exists_separating (hac' t₀) (hpar t₀) hΓ
    fun γ hγ => ⟨(hΓ' γ hγ).1, hcg t₀ (hΓ' γ hγ)⟩
  obtain ⟨r, ξ, hξ, hre, hξw⟩ := covDeriv_of_integral_loopVariation_near e
    (A := fun t => A₀ + onPart U (a t)) (w := fun t => onPart U (w t)) (C := C) (δ := δ)
    (α := A₀ + onPart U α) (β := A₀ + onPart U β) (t₀ := t₀) (S := (fun γ => A₀ + onPart U γ) '' Γ)
    (h.isSmoothPath_add hac) (fun t => h.isConnection_add (hac' t)) (h.isSmoothPath_onPart hw)
    (fun t => h.isConnection_onPart (hwc t)) hδ
    (fun t i x => (PiLp.norm_apply_le _ i).trans (hC t x.1.1))
    (fun t i x => hvel t ▸ (hn t i x).trans (mul_le_of_le_one_right hC0 (hexp t)))
    (h.isConnection_add hα.1) (h.isConnection_add hβ.1)
    (fun i => tendstoUniformly_atBot hδ (hderiv i) (fun t => hn t i) (hlim hlα i))
    (fun i => tendstoUniformly_atTop hδ (hderiv i) (fun t => hn t i) (hlim hlβ i))
    (h.isIrreducible (hac' t₀) (hpar t₀)) h1 h2
    (fun g hg heq => hcg t₀ hα (hgauge t₀ hα.1 hg heq))
    (fun g hg heq => hcg t₀ hβ (hgauge t₀ hβ.1 hg heq))
    (forall_mem_image.2 fun γ hγ => h.isConnection_add (hΓ' γ hγ).1) hc₁ hη
    (forall_mem_image.2 hsep)
    (fun l x₁ c f hc hf hinv hnear => h.integral_loopVariation_eq_zero hac hw hδ hC hΓ
      (fun γ hγ => (hΓ' γ hγ).1) (fun D hD => by_contra fun hne => hcon ⟨D, hne, hD⟩) hc hf hinv
        fun γ hγ => hnear _ (mem_image_of_mem _ hγ))
  have h3 := (hvc t₀).1.const_smul r
  refine ⟨r, sub_eq_zero.1 (hcov t₀ (b := w t₀ - r • pathVelocity a t₀) ⟨(hwc t₀).1.sub h3,
    fun x i => ?_⟩ (funext fun x => ?_) hξ ?_)⟩
  · simp [(hwc t₀).2 x i, (hvc t₀).2 x i]
  · refine (QuaternionBundle.covDivergence_sub ((hwc t₀).1.isDiffAt x) (h3.isDiffAt x)).trans ?_
    have h4 := QuaternionBundle.covDivergence_smul (A := a t₀) ((hvc t₀).1.isDiffAt x) r
    rw [hdv, Pi.zero_apply, smul_zero] at h4
    rw [hd, Pi.zero_apply, zero_sub, neg_eq_zero]
    exact h4
  · rw [hvel t₀] at hξw
    rw [eq_sub_of_add_eq' hξw.symm]
    rfl

end QuaternionBundle.IsPart

end FurtherProofs.Orbifold
