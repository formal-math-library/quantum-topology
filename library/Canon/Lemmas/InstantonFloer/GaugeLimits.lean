/-
The limits of gauge transformations on the ends of a cobordism.
-/
import Canon.Lemmas.InstantonFloer.CobordismEnds
import Canon.Lemmas.InstantonFloer.GaugePullback
import Canon.Lemmas.FurtherNotions.MovingGauge.Ends

/-!
# Limits of gauge transformations on the ends of a cobordism

Let a gauge transformation over a cobordism carry a connection to another one, where both converge
exponentially fast on an end of the cobordism.  Then it has a limit on this end, a gauge
transformation which carries the limit of the first connection to that of the second.

## Main results

* `Supplements.CobordismGauge.exists_limit`: the limit on one end.
-/

open scoped ContDiff Quaternion Topology
open Filter SingularInstanton
open Metric (sphere)
open GaugeAnalysis.InstantonChain (extendOne extendOne_of_mem)
open FurtherNotions.MovingGauge (IsGaugePath isGaugePath_extendOne)

noncomputable section

namespace Supplements.CobordismGauge

variable {W : ℝ → Set ℍ[ℝ]} {G : Gram4} {A₀ Aₒ Aₒ' A A' : PairPath} {g : ℝ → ℍ[ℝ] → ℍ[ℝ]}

/-- **The limit of a gauge transformation** on an end of a cobordism, which carries the limits of
the connections to each other.  The end consists of the times `t` with `T ≤ σ t`, where `σ` is `1`
for the outgoing and `-1` for the incoming end. -/
theorem exists_limit {U V : Set ℍ[ℝ]} (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {G₀ : Gram}
    (hG₀ : ∀ x ∈ V, (G₀ x).PosDef) (hG₀' : ∀ a, ContinuousOn (fun x => G₀ x a a) V) {σ T : ℝ}
    (hσ : |σ| = 1) (hW : ∀ t, T ≤ σ * t → W t = V)
    (hG : ∀ t, T ≤ σ * t → ∀ x ∈ V, G t x = productGram (G₀ x)) {β β' : Form}
    (hβ : ∀ a, SmoothOn (β a) V) (hβ' : ∀ a, SmoothOn (β' a) V)
    (hₒ : ∀ t, T ≤ σ * t → ∀ x ∈ V, (Aₒ t).1 x = 0 ∧ ∀ a, (Aₒ t).2 a x = β a x)
    (hₒ' : ∀ t, T ≤ σ * t → ∀ x ∈ V, (Aₒ' t).1 x = 0 ∧ ∀ a, (Aₒ' t).2 a x = β' a x)
    (hA : IsDecaying W (formNorm G) (A - Aₒ)) (hA' : IsDecaying W (formNorm G) (A' - Aₒ'))
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => g p.1 (‖p.2‖⁻¹ • p.2)) {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1})
    (h1 : ∀ t, ∀ x ∈ W t, ‖g t x‖ = 1)
    (e : ∀ t, restrict (W t) (A' t) = restrict (W t) (gaugePullback g A t)) :
    ∃ l ∈ gaugeGroup V, (∀ x ∈ V, Tendsto (fun t => g (σ * t) x) atTop (𝓝 (l x))) ∧
      ∀ a, ∀ x ∈ V, β' a x = gaugeTransform l β a x := by
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  let φ : ℝ → ℝ := fun t => σ * (T + Real.smoothTransition (t - T) * (t - T))
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.mul (contDiff_const.add
    ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
      (contDiff_id.sub contDiff_const)))
  have hφT (t : ℝ) : T ≤ σ * φ t := by
    rw [← mul_assoc, hσ2, one_mul]
    rcases le_total t T with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]
    · exact le_add_of_nonneg_right
        (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.2 h))
  have hφt {t : ℝ} (ht : T + 1 ≤ t) : φ t = σ * t := by
    simp only [φ]
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul, add_sub_cancel]
  have hk : IsGaugePath (fun _ => V) fun t => extendOne V (g (φ t)) :=
    isGaugePath_extendOne (hg.comp ((hφ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun p hp => (hW _ (hφT p.1)).ge hp) fun t x hx => h1 _ _ ((hW _ (hφT t)).ge hx)
  obtain ⟨δ, hδ, C, hC⟩ := exists_forall_le_exp hA hA'
  -- the bounds of the two connections on the end
  have hb {B Bₒ : PairPath} {γ : Form} {s : ℝ} (hs : T ≤ σ * s) {x : ℍ[ℝ]} (hx : x ∈ V)
      (hγ : (Bₒ s).1 x = 0 ∧ ∀ a, (Bₒ s).2 a x = γ a x)
      (hB : formNorm G (B - Bₒ) s x ≤ C * Real.exp (-δ * |s|)) :
      ‖(B s).1 x‖ ≤ C * Real.exp (-δ * |s|) ∧
        ∀ a, ‖(B s).2 a x - γ a x‖ ≤ √(G₀ x a a) * C * Real.exp (-δ * |s|) := by
    obtain ⟨h3, h4⟩ := FurtherNotions.MovingGauge.norm_le_formNorm (hG₀ x hx) (B - Bₒ) s
    have h2 : formNorm (fun _ x => productGram (G₀ x)) (B - Bₒ) s x ≤ C * Real.exp (-δ * |s|) := by
      refine Eq.trans_le ?_ hB
      simp only [formNorm, hG s hs x hx]
    have h5 := h3.trans h2
    have h6 (a : Fin 3) := (h4 a).trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
    simp only [Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, hγ.1, hγ.2, sub_zero, ← mul_assoc] at h5 h6
    exact ⟨h5, h6⟩
  have hm (a : Fin 3) : ContinuousOn (fun x => √(G₀ x a a) * C + √(G₀ x a a) * C) V :=
    ((hG₀' a).sqrt.mul continuousOn_const).add ((hG₀' a).sqrt.mul continuousOn_const)
  -- the transforms at the late times of the end
  have key {t : ℝ} (ht : max (T + 2) 0 ≤ t) {x : ℍ[ℝ]} (hx : x ∈ V) :
      ‖deriv (fun s => extendOne V (g (φ s)) x) t‖ ≤ (C + C) * Real.exp (-δ * t) ∧ ∀ a,
        ‖gaugeTransform (extendOne V (g (φ t))) β a x - β' a x‖ ≤
          (√(G₀ x a a) * C + √(G₀ x a a) * C) * Real.exp (-δ * t) := by
    have ht1 : T + 2 ≤ t := (le_max_left _ _).trans ht
    have hs : T ≤ σ * (σ * t) := by
      rw [← mul_assoc, hσ2, one_mul]
      linarith
    have hx' := (hW _ hs).ge hx
    obtain ⟨h2, h3⟩ := hb hs hx (hₒ _ hs x hx) (hC _ x hx').1
    obtain ⟨h4, h5⟩ := hb hs hx (hₒ' _ hs x hx) (hC _ x hx').2
    obtain ⟨e1, e2⟩ := restrict_eq_gaugePullback_iff.1 (e (σ * t)) x hx'
    have hn := h1 _ x hx'
    rw [abs_mul, hσ, one_mul, abs_of_nonneg ((le_max_right _ _).trans ht)] at h2 h3 h4 h5
    refine ⟨?_, fun a => ?_⟩
    · have h6 : (fun s => extendOne V (g (φ s)) x) =ᶠ[𝓝 t] fun s => g (σ * s) x := by
        filter_upwards [lt_mem_nhds (show T + 1 < t by linarith)] with s hs
        rw [extendOne_of_mem hx, hφt hs.le]
      rw [h6.deriv_eq, deriv_comp_mul_left σ (fun s => g s x), norm_smul, Real.norm_eq_abs, hσ,
        one_mul]
      have h7 : ‖deriv (fun s => g s x) (σ * t)‖ =
          ‖(A' (σ * t)).1 x - (g (σ * t) x)⁻¹ * (A (σ * t)).1 x * g (σ * t) x‖ := by
        rw [e1, add_sub_cancel_left, norm_mul, norm_inv, hn, inv_one, one_mul]
      rw [h7, add_mul]
      refine (norm_sub_le _ _).trans (add_le_add h4 ?_)
      rwa [norm_mul, norm_mul, norm_inv, hn, inv_one, one_mul, mul_one]
    · have h6 : gaugeTransform (extendOne V (g (φ t))) β a x =
          gaugeTransform (g (σ * t)) β a x := by
        rw [gaugeTransform, gaugeTransform, extendOne_of_mem hx, hφt (by linarith),
          frameDeriv_congr_of_eqOn hU hV a (fun y hy => extendOne_of_mem hy) hx]
      have h7 : gaugeTransform (g (σ * t)) β a x - β' a x = ((A' (σ * t)).2 a x - β' a x) -
          (g (σ * t) x)⁻¹ * ((A (σ * t)).2 a x - β a x) * g (σ * t) x := by
        rw [e2, gaugeTransform, gaugeTransform]
        noncomm_ring
      rw [h6, h7, add_mul]
      refine (norm_sub_le _ _).trans (add_le_add (h5 a) ?_)
      rw [norm_mul, norm_mul, norm_inv, hn, inv_one, one_mul, mul_one]
      exact h3 a
  obtain ⟨l, hl, hlim, hβl⟩ := hk.exists_limit hU hV hβ hβ' hm hδ
    (fun t ht x hx => (key ht hx).1) fun t ht x hx => (key ht hx).2
  refine ⟨l, hl.mem_gaugeGroup 0, fun x hx => (hlim x).congr' ?_, hβl⟩
  filter_upwards [eventually_ge_atTop (T + 1)] with t ht
  rw [extendOne_of_mem hx, hφt ht]

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ β₁ β₀ β₁' β₀' : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {ρ ρ' : Form → Form → PairPath}

/-- A cobordism whose slices and metric are those of the auxiliary data `a₁` for early and `a₀` for
late times, with connections `ρ β₁ β₀` that are equal to `β₁` for early and to `β₀` for late
times. -/
def HasEnds (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (a₁ : AuxData Γ₁ M₁) (a₀ : AuxData Γ₀ M₀)
    (ρ : Form → Form → PairPath) : Prop :=
  ∃ T, (∀ t ≤ -T, W t = Γ₁.complement ∧ ∀ x ∈ Γ₁.complement, G t x = productGram (a₁.metric x) ∧
      ∀ β₁ β₀, (ρ β₁ β₀ t).1 x = 0 ∧ ∀ k, (ρ β₁ β₀ t).2 k x = β₁ k x) ∧
    ∀ t ≥ T, W t = Γ₀.complement ∧ ∀ x ∈ Γ₀.complement, G t x = productGram (a₀.metric x) ∧
      ∀ β₁ β₀, (ρ β₁ β₀ t).1 x = 0 ∧ ∀ k, (ρ β₁ β₀ t).2 k x = β₀ k x

/-- The cobordisms of the maps on instanton homology have such ends. -/
theorem _root_.SingularInstanton.CobordismData.hasEnds {S : Set (ℝ × ℍ[ℝ])}
    (c : CobordismData S a₁ a₀) :
    HasEnds c.complement c.metric a₁ a₀ (reference c.model M₁ M₀) := by
  refine ⟨2, fun t ht => ⟨c.complement_of_nonpos (by linarith), fun x hx =>
    ⟨c.metric_of_nonpos (by linarith) hx, fun β₁ β₀ => ?_⟩⟩, fun t ht =>
      ⟨c.complement_of_one_le (by linarith), fun x hx =>
        ⟨c.metric_of_one_le (by linarith) hx, fun β₁ β₀ => ?_⟩⟩⟩
  · obtain ⟨h1, h2⟩ := c.model_ends.1 t (by linarith) x hx
    simp only [reference, Real.smoothTransition.one_of_one_le (show 1 ≤ -t by linarith),
      Real.smoothTransition.zero_of_nonpos (show t - 1 ≤ 0 by linarith)]
    simp [h1, h2]
  · obtain ⟨h1, h2⟩ := c.model_ends.2 t (by linarith) x hx
    simp only [reference, Real.smoothTransition.one_of_one_le (show 1 ≤ t - 1 by linarith),
      Real.smoothTransition.zero_of_nonpos (show -t ≤ 0 by linarith)]
    simp [h1, h2]

private theorem continuousOn_metric {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form} (a : AuxData Γ M)
    (k : Fin 3) : ContinuousOn (fun x => a.metric x k k) Γ.complement :=
  SmoothOn.continuousOn (GaugeAnalysis.InstantonChain.smoothOn_metric a k k)
    (Γ.complement_eq_inter ▸ Set.inter_subset_right)

/-- **The limits of gauge transformations** over a cobordism on its two ends: they are gauge
transformations that carry the limits of the connections to each other. -/
theorem HasEnds.exists_limits (h : HasEnds W G a₁ a₀ ρ) (h' : HasEnds W G a₁ a₀ ρ')
    (hβ₁ : β₁ ∈ configurationSpace Γ₁.complement a₁.metric M₁)
    (hβ₀ : β₀ ∈ configurationSpace Γ₀.complement a₀.metric M₀)
    (hβ₁' : β₁' ∈ configurationSpace Γ₁.complement a₁.metric M₁)
    (hβ₀' : β₀' ∈ configurationSpace Γ₀.complement a₀.metric M₀)
    (hA : IsDecaying W (formNorm G) (A - ρ β₁ β₀))
    (hA' : IsDecaying W (formNorm G) (A' - ρ' β₁' β₀'))
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => g p.1 (‖p.2‖⁻¹ • p.2)) {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1})
    (h1 : ∀ t, ∀ x ∈ W t, ‖g t x‖ = 1)
    (e : ∀ t, restrict (W t) (A' t) = restrict (W t) (gaugePullback g A t)) :
    (∃ l ∈ gaugeGroup Γ₁.complement,
        (∀ x ∈ Γ₁.complement, Tendsto (fun t => g t x) atBot (𝓝 (l x))) ∧
          ∀ k, ∀ x ∈ Γ₁.complement, β₁' k x = gaugeTransform l β₁ k x) ∧
      ∃ l ∈ gaugeGroup Γ₀.complement,
        (∀ x ∈ Γ₀.complement, Tendsto (fun t => g t x) atTop (𝓝 (l x))) ∧
          ∀ k, ∀ x ∈ Γ₀.complement, β₀' k x = gaugeTransform l β₀ k x := by
  obtain ⟨T, h₁, h₀⟩ := h
  obtain ⟨T', h₁', h₀'⟩ := h'
  constructor
  · obtain ⟨l, hl, h2, h3⟩ := exists_limit (σ := -1) (T := max T T')
      Γ₁.isClosed_singularSet.isOpen_compl Γ₁.complement_eq_inter
      (fun _ => GaugeAnalysis.InstantonChain.posDef_metric a₁) (continuousOn_metric a₁) (by simp)
      (fun t ht => (h₁ t (by linarith [le_max_left T T'])).1)
      (fun t ht x hx => ((h₁ t (by linarith [le_max_left T T'])).2 x hx).1)
      (a₁.smoothOn_of_mem hβ₁) (a₁.smoothOn_of_mem hβ₁')
      (fun t ht x hx => ((h₁ t (by linarith [le_max_left T T'])).2 x hx).2 β₁ β₀)
      (fun t ht x hx => ((h₁' t (by linarith [le_max_right T T'])).2 x hx).2 β₁' β₀') hA hA' hg h1 e
    refine ⟨l, hl, fun x hx => ?_, h3⟩
    simpa [Function.comp_def] using (h2 x hx).comp tendsto_neg_atBot_atTop
  · obtain ⟨l, hl, h2, h3⟩ := exists_limit (σ := 1) (T := max T T')
      Γ₀.isClosed_singularSet.isOpen_compl Γ₀.complement_eq_inter
      (fun _ => GaugeAnalysis.InstantonChain.posDef_metric a₀) (continuousOn_metric a₀) (by simp)
      (fun t ht => (h₀ t (by linarith [le_max_left T T'])).1)
      (fun t ht x hx => ((h₀ t (by linarith [le_max_left T T'])).2 x hx).1)
      (a₀.smoothOn_of_mem hβ₀) (a₀.smoothOn_of_mem hβ₀')
      (fun t ht x hx => ((h₀ t (by linarith [le_max_left T T'])).2 x hx).2 β₁ β₀)
      (fun t ht x hx => ((h₀' t (by linarith [le_max_right T T'])).2 x hx).2 β₁' β₀') hA hA' hg h1 e
    exact ⟨l, hl, fun x hx => by simpa using h2 x hx, h3⟩

/-- **The orbit of a connection determines its limits** up to gauge transformations: connections in
one orbit have limits in the same gauge classes. -/
theorem HasEnds.mem_gaugeClass (h : HasEnds W G a₁ a₀ ρ)
    (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (hβ₁' : β₁' ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (hβ₀' : β₀' ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (hA : IsDecaying W (formNorm G) (A - ρ β₁ β₀))
    (hA' : IsDecaying W (formNorm G) (A' - ρ β₁' β₀')) (hAA' : A' ∈ cobordismGaugeOrbit W A) :
    β₁' ∈ a₁.gaugeClass β₁ ∧ β₀' ∈ a₀.gaugeClass β₀ := by
  obtain ⟨g, hg, h1, e⟩ := hAA'
  obtain ⟨⟨l₁, hl₁, -, e₁⟩, l₀, hl₀, -, e₀⟩ := h.exists_limits h hβ₁.1 hβ₀.1 hβ₁'.1 hβ₀'.1 hA hA' hg
    h1 fun t => restrict_eq_gaugePullback_iff.2 (e t)
  exact ⟨⟨hβ₁, hβ₁', l₁, hl₁, e₁⟩, hβ₀, hβ₀', l₀, hl₀, e₀⟩

end Supplements.CobordismGauge
