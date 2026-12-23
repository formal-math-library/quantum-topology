/-
The limits of a gauge transformation between a constant path and an instanton.
-/
import Canon.Lemmas.InstantonFloer.ProductCobordism
import Canon.Lemmas.FurtherNotions.MovingGauge.Limits

/-!
# Instantons which are gauge equivalent to a constant path

An instanton of the product cobordism of a link with an arc converges exponentially fast to its
limits.  So a gauge transformation over the cylinder which carries a constant path to it has limits,
which carry the connection of the constant path to those of the instanton.

## Main results

* `FurtherNotions.MovingGauge.exists_isTransform`: the gauge transformation.
* `FurtherNotions.MovingGauge.exists_limits`: **its limits**.
-/

open scoped Quaternion Topology ContDiff
open Filter Metric SingularInstanton

noncomputable section

namespace FurtherNotions.MovingGauge

variable {U V : Set ℍ[ℝ]} {G : Gram} {β : Form} {A : PairPath}

/-- The norms of the components of a form over a cylinder. -/
theorem norm_le_formNorm {x : ℍ[ℝ]} (hG : (G x).PosDef) (u : PairPath) (t : ℝ) :
    ‖(u t).1 x‖ ≤ formNorm (fun _ x => productGram (G x)) u t x ∧
      ∀ a, ‖(u t).2 a x‖ ≤ √(G x a a) * formNorm (fun _ x => productGram (G x)) u t x := by
  have h1 : formNorm (fun _ x => productGram (G x)) u t x = pairNorm G (u t) x := by
    simp only [formNorm, pairNorm, (EndFraming.inv_det_symbol_productGram hG.det_pos.ne'.isUnit).1]
    simp [productGram]
  rw [h1]
  refine ⟨Real.le_sqrt_of_sq_le ?_, norm_snd_le_pairNorm hG (u t)⟩
  have h2 := valueForm_nonneg hG (0, fun a => (u t).2 a x)
  simp only [valueForm, norm_zero] at h2
  linarith

/-- A connection over a cylinder which is gauge equivalent to a constant path. -/
theorem exists_isTransform (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
    (hA : A ∈ cobordismGaugeOrbit (fun _ => V) fun _ => (0, β)) :
    ∃ h, IsGaugePath (fun _ => V) h ∧ IsTransform V h β A := by
  obtain ⟨g, h1, h2, h3⟩ := hA
  refine ⟨_, isGaugePath_extendOne h1 h2, fun t x hx => ⟨?_, fun a => ?_⟩⟩
  · simp only [(h3 t x hx).1, GaugeAnalysis.InstantonChain.extendOne_of_mem hx, Pi.zero_apply, mul_zero,
      zero_mul, zero_add]
  · rw [(h3 t x hx).2]
    change gaugeTransform (g t) β a x =
      gaugeTransform (GaugeAnalysis.InstantonChain.extendOne V (g t)) β a x
    rw [gaugeTransform, gaugeTransform, GaugeAnalysis.InstantonChain.extendOne_of_mem hx,
      frameDeriv_congr_of_eqOn hU hV a
        (fun y hy => GaugeAnalysis.InstantonChain.extendOne_of_mem hy) hx]

section Limits

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M β₁ β₀ : Form}
  {h : ℝ → ℍ[ℝ] → ℍ[ℝ]} (a : AuxData Γ M)

/-- **The limits** of a gauge transformation over the cylinder which carries a constant path to an
instanton of the product cobordism. -/
theorem exists_limits (hβ : ∀ a, SmoothOn (β a) Γ.complement)
    (hβ₁ : ∀ a, SmoothOn (β₁ a) Γ.complement) (hβ₀ : ∀ a, SmoothOn (β₀ a) Γ.complement)
    (hA : a.productCobordism.IsInstanton β₁ β₀ A) (hh : IsGaugePath (fun _ => Γ.complement) h)
    (ht : IsTransform Γ.complement h β A) :
    ∃ l₁ l₀, (IsGaugePath (fun _ => Γ.complement) (fun _ => l₁) ∧
      (∀ x, Tendsto (fun t => h t x) atBot (𝓝 (l₁ x))) ∧
        ∀ a, ∀ x ∈ Γ.complement, β₁ a x = gaugeTransform l₁ β a x) ∧
      IsGaugePath (fun _ => Γ.complement) (fun _ => l₀) ∧
        (∀ x, Tendsto (fun t => h t x) atTop (𝓝 (l₀ x))) ∧
          ∀ a, ∀ x ∈ Γ.complement, β₀ a x = gaugeTransform l₀ β a x := by
  have hU := Γ.isClosed_singularSet.isOpen_compl
  have hV := Γ.complement_eq_inter
  have hG {x : ℍ[ℝ]} (hx : x ∈ Γ.complement) : (a.metric x).PosDef :=
    GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric a.isAdmissible.2.2.1 hx
  have hd := hA.2.1.2.1
  rw [a.complement_productCobordism] at hd
  obtain ⟨δ, hδ, C, hC⟩ := hd
  have key {γ : Form} {t : ℝ} (hγ : reference a.productCobordism.model M M β₁ β₀ t = (0, γ))
      {x : ℍ[ℝ]} (hx : x ∈ Γ.complement) : ‖deriv (fun s => h s x) t‖ ≤ C * Real.exp (-δ * |t|) ∧
        ∀ b, ‖gaugeTransform (h t) β b x - γ b x‖ ≤
          √(a.metric x b b) * C * Real.exp (-δ * |t|) := by
    have h1 := hC t x hx
    obtain ⟨h2, h3⟩ := norm_le_formNorm (hG hx) (fun t => restrict Γ.complement
      (A t - reference a.productCobordism.model M M β₁ β₀ t)) t
    simp only [restrict, hγ, Set.indicator_of_mem hx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
      sub_zero] at h2 h3
    refine ⟨?_, fun b => ?_⟩
    · have h4 := h2.trans h1
      rwa [(ht t x hx).1, norm_mul, norm_inv, hh.norm_eq_one, inv_one, one_mul] at h4
    · rw [← (ht t x hx).2, mul_assoc]
      exact (h3 b).trans (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))
  have hm (b : Fin 3) : ContinuousOn (fun x => √(a.metric x b b) * C) Γ.complement :=
    (SmoothOn.continuousOn (GaugeAnalysis.InstantonChain.smoothOn_of_isOrbifoldMetric
      a.isAdmissible.2.2.1 b b) (hV ▸ Set.inter_subset_right)).sqrt.mul continuousOn_const
  have e₁ {t : ℝ} (ht : t ≤ -1) :
      reference a.productCobordism.model M M β₁ β₀ t = (0, β₁) := by
    rw [reference, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp [AuxData.productCobordism]
  have e₀ {t : ℝ} (ht : 2 ≤ t) :
      reference a.productCobordism.model M M β₁ β₀ t = (0, β₀) := by
    rw [reference, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)]
    simp [AuxData.productCobordism]
  obtain ⟨l₁, h1, h2, h3⟩ := (hh.comp contDiff_neg).exists_limit hU hV hβ hβ₁ hm (C := C) (T := 1)
    hδ (fun t ht x hx => by
      have h4 := (key (e₁ (neg_le_neg ht)) hx).1
      rw [abs_neg, abs_of_nonneg (by linarith)] at h4
      rwa [deriv_comp_neg (fun s => h s x), norm_neg]) fun t ht x hx b => by
        have h4 := (key (e₁ (neg_le_neg ht)) hx).2 b
        rwa [abs_neg, abs_of_nonneg (by linarith)] at h4
  obtain ⟨l₀, h4, h5, h6⟩ := hh.exists_limit hU hV hβ hβ₀ hm (C := C) (T := 2)
    hδ (fun t ht x hx => by
      have h4 := (key (e₀ ht) hx).1
      rwa [abs_of_nonneg (by linarith)] at h4) fun t ht x hx b => by
        have h4 := (key (e₀ ht) hx).2 b
        rwa [abs_of_nonneg (by linarith)] at h4
  refine ⟨l₁, l₀, ⟨h1, fun x => ?_, h3⟩, h4, h5, h6⟩
  simpa [Function.comp_def] using (h2 x).comp tendsto_neg_atBot_atTop

end Limits

end FurtherNotions.MovingGauge
