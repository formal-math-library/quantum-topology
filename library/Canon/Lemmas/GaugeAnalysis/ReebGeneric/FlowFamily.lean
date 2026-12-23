/-
Continuous dependence of flows and of their derivatives on a parameter.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.GaugeAnalysis.ReebGeneric.JetFamily
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Flows of families of fields with continuous jets

For a family of smooth fields with supports in one compact set, whose derivatives up to order `n`
are continuous in the parameter and the point, the time-one maps have the same property.  As in
`Canon.Lemmas.Analysis.SmoothFlow` the derivative is read off the flow of the prolongation.

## Main result

* `GaugeAnalysis.ReebGeneric.hasJets_flow_one`.
-/

open Set Filter Function Topology LipschitzFlow SmoothFlow
open scoped ContDiff NNReal

namespace GaugeAnalysis.ReebGeneric

variable {P E : Type} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuity of jets is local in the parameter. -/
theorem HasJets.of_locally : ∀ {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P → E → F}, (∀ p₀, ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧ HasJets n fun p : U => f p) →
    HasJets n f := by
  intro n
  induction n with
  | zero =>
    intro F _ _ f h
    refine continuous_iff_continuousAt.2 fun ⟨p₀, x₀⟩ => ?_
    obtain ⟨U, hU, hp, hc⟩ := h p₀
    have hc' : ContinuousOn (uncurry f) (U ×ˢ univ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (HasJets.continuous hc).comp
        (((continuous_fst.comp continuous_subtype_val).subtype_mk fun q => q.2.1).prodMk
          (continuous_snd.comp continuous_subtype_val))
    exact hc'.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)
  | succ n ih =>
    intro F _ _ f h
    refine ⟨?_, fun p => ?_, ih fun p₀ => ?_⟩
    · refine continuous_iff_continuousAt.2 fun ⟨p₀, x₀⟩ => ?_
      obtain ⟨U, hU, hp, hc⟩ := h p₀
      have hc' : ContinuousOn (uncurry f) (U ×ˢ univ) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact hc.continuous.comp
          (((continuous_fst.comp continuous_subtype_val).subtype_mk fun q => q.2.1).prodMk
            (continuous_snd.comp continuous_subtype_val))
      exact hc'.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)
    · obtain ⟨U, -, hp, hc⟩ := h p
      exact hc.differentiable ⟨p, hp⟩
    · obtain ⟨U, hU, hp, hc⟩ := h p₀
      exact ⟨U, hU, hp, hc.fderiv⟩

/-- The Grönwall bound at time one is at most linear in both errors. -/
theorem gronwallBound_one_le {δ K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound δ K ε 1 ≤ δ * Real.exp K + ε * Real.exp K := by
  have h := gronwallBound_zero_one_le hK hε
  rcases eq_or_lt_of_le hK with rfl | hK'
  · simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK'.ne'] at h ⊢
    simp only [zero_mul, zero_add, mul_one] at h ⊢
    linarith

variable [FiniteDimensional ℝ E] {v : P → E → E} {K₀ : Set E} {Θ : P → ℝ → E → E}

omit [FiniteDimensional ℝ E] in
/-- The time-one maps of a continuous family of fields depend continuously on the parameter and
the point. -/
theorem continuous_flow_one (hv : ∀ p, ContDiff ℝ ∞ (v p)) (hc : Continuous (uncurry v))
    (hK₀ : IsCompact K₀) (hsupp : ∀ p, ∀ x ∉ K₀, v p x = 0) (h0 : ∀ p x, Θ p 0 x = x)
    (hΘ : ∀ p x, IsSol (fun _ => v p) fun t => Θ p t x) :
    Continuous fun q : P × E => Θ q.1 1 q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨p₀, x₀⟩ => ?_
  obtain ⟨K, C, hK, -⟩ := exists_lipschitzWith_bound ((hv p₀).of_le (by simp))
    (HasCompactSupport.intro hK₀ (hsupp p₀))
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro η hη
  set e := Real.exp (K : ℝ)
  set ε : ℝ := η / (4 * e) with hε
  have hεpos : 0 < ε := div_pos hη (mul_pos four_pos (Real.exp_pos _))
  have hnear : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K₀, dist (v p x) (v p₀ x) < ε := by
    refine hK₀.eventually_forall_of_forall_eventually fun x _ => ?_
    refine (Continuous.continuousAt ?_).eventually_lt continuousAt_const (by simp [hεpos])
    exact hc.dist ((hv p₀).continuous.comp continuous_snd)
  filter_upwards [(continuousAt_fst.eventually hnear).and
    (continuousAt_snd.eventually (Metric.ball_mem_nhds x₀ hεpos))] with ⟨p, x⟩ ⟨hp, hx⟩
  have hall : ∀ y, dist (v p y) (v p₀ y) ≤ ε := fun y => by
    by_cases hy : y ∈ K₀
    · exact (hp y hy).le
    · simp [hsupp _ y hy, hεpos.le]
  have hd : ∀ t, HasDerivAt (fun t => Θ p t x - Θ p₀ t x₀)
      (v p (Θ p t x) - v p₀ (Θ p₀ t x₀)) t := fun t => (hΘ p x t).sub (hΘ p₀ x₀ t)
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖v p (Θ p t x) - v p₀ (Θ p₀ t x₀)‖ ≤
      K * ‖Θ p t x - Θ p₀ t x₀‖ + ε := fun t _ => by
    rw [← dist_eq_norm, ← dist_eq_norm]
    refine (dist_triangle _ (v p₀ (Θ p t x)) _).trans ?_
    rw [add_comm]
    exact add_le_add (hK.dist_le_mul _ _) (hall _)
  have hcont : Continuous fun t => Θ p t x - Θ p₀ t x₀ :=
    continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hcont.continuousOn
    (fun t _ => (hd t).hasDerivWithinAt) (δ := ε) ?_ hbound 1 (right_mem_Icc.2 zero_le_one)
  · rw [sub_zero] at h
    have h' := h.trans (gronwallBound_one_le K.coe_nonneg hεpos.le)
    rw [dist_eq_norm]
    refine h'.trans_lt ?_
    have : ε * (4 * e) = η := div_mul_cancel₀ _ (mul_pos four_pos (Real.exp_pos _)).ne'
    nlinarith
  · simp only [h0]
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.1 hx).le

/-- **Continuous dependence of the derivatives of a flow.**  If the fields `v p` are smooth, have
supports in one compact set and continuous jets up to order `n`, so do the time-one maps. -/
theorem hasJets_flow_one : ∀ (n : ℕ) {P E : Type} [TopologicalSpace P] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {v : P → E → E} {K₀ : Set E} {Θ : P → ℝ → E → E},
    (∀ p, ContDiff ℝ ∞ (v p)) → HasJets n v → IsCompact K₀ → (∀ p, ∀ x ∉ K₀, v p x = 0) →
    (∀ p x, Θ p 0 x = x) → (∀ p x, IsSol (fun _ => v p) fun t => Θ p t x) →
    HasJets n fun p => Θ p 1 := by
  intro n
  induction n with
  | zero =>
    intro P E _ _ _ _ v K₀ Θ hv hj hK₀ hsupp h0 hΘ
    exact continuous_flow_one hv hj hK₀ hsupp h0 hΘ
  | succ n ih =>
    intro P E _ _ _ _ v K₀ Θ hv hj hK₀ hsupp h0 hΘ
    refine ⟨continuous_flow_one hv hj.continuous hK₀ hsupp h0 hΘ,
      fun p => (contDiff_flow_one (hv p) (HasCompactSupport.intro hK₀ (hsupp p))
        (h0 p) (hΘ p)).differentiable (by simp), HasJets.of_locally fun p₀ => ?_⟩
    -- a Lipschitz constant near the parameter
    have hcD : Continuous (uncurry fun p => fderiv ℝ (v p)) := hj.fderiv.continuous
    obtain ⟨C, hC⟩ := hK₀.exists_bound_of_continuousOn
      (f := fun x => fderiv ℝ (v p₀) x) (hcD.comp (Continuous.prodMk_right p₀)).continuousOn
    have hnear : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K₀, ‖fderiv ℝ (v p) x‖ < max C 0 + 1 := by
      refine hK₀.eventually_forall_of_forall_eventually fun x hx => ?_
      refine hcD.norm.continuousAt.eventually_lt continuousAt_const ?_
      have := hC x hx
      have := le_max_left C 0
      show ‖fderiv ℝ (v p₀) x‖ < _
      linarith
    obtain ⟨U, hUsub, hU, hp₀⟩ := mem_nhds_iff.1 hnear
    let K : ℝ≥0 := ⟨max C 0 + 1, by positivity⟩
    have hlip : ∀ p : U, LipschitzWith K (v p) := fun p => by
      refine lipschitzWith_of_nnnorm_fderiv_le ((hv p).differentiable (by simp)) fun x => ?_
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      by_cases hx : x ∈ K₀
      · exact (hUsub p.2 x hx).le
      · have h : v p =ᶠ[𝓝 x] fun _ => (0 : E) :=
          eventually_of_mem (hK₀.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hsupp p y hy
        rw [h.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero]
        exact K.2
    -- the prolongation
    let χ : ContDiffBump (0 : E →L[ℝ] E) :=
      ⟨Real.exp K, Real.exp K + 1, Real.exp_pos _, lt_add_one _⟩
    have hχ : ∀ B, |χ B| ≤ 1 := fun B => by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
    have hχ1 : ∀ B : E →L[ℝ] E, ‖B‖ ≤ Real.exp K → χ B = 1 := fun B hB =>
      χ.one_of_mem_closedBall (by simpa using hB)
    let w : U → E × (E →L[ℝ] E) → E × (E →L[ℝ] E) := fun p => prolongation (v p) χ
    have hw : ∀ p, ContDiff ℝ ∞ (w p) := fun p => contDiff_prolongation (hv p) χ.contDiff
    have hwj : HasJets n w := by
      have hj' := hj.reparam (continuous_subtype_val (p := (· ∈ U)))
      have h1 := hj'.of_succ.innerCLM (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))
      have h2 := hj'.fderiv.innerCLM (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))
      have h3 : HasJets (P := U) n fun _ => fun q : E × (E →L[ℝ] E) => q.2 :=
        HasJets.of_const contDiff_snd
      refine ((h1.prodMk h2).prodMk h3).smoothComp
        (g := fun z : (E × (E →L[ℝ] E)) × (E →L[ℝ] E) => χ z.2 • (z.1.1, z.1.2.comp z.2)) ?_
      exact (χ.contDiff.comp contDiff_snd).smul ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).clm_comp contDiff_snd))
    let K₁ : Set (E × (E →L[ℝ] E)) := K₀ ×ˢ tsupport χ
    have hK₁ : IsCompact K₁ := hK₀.prod χ.hasCompactSupport
    have hws : ∀ p, ∀ q ∉ K₁, w p q = 0 := fun p q hq => by
      rw [mem_prod, not_and_or] at hq
      rcases hq with h | h
      · have h' : v p =ᶠ[𝓝 q.1] fun _ => (0 : E) :=
          eventually_of_mem (hK₀.isClosed.isOpen_compl.mem_nhds h) fun y hy => hsupp p y hy
        simp [w, prolongation, hsupp p q.1 h, h'.fderiv_eq]
      · simp [w, prolongation, image_eq_zero_of_notMem_tsupport h]
    have hflow : ∀ p : U, ∃ Ψ : ℝ → E × (E →L[ℝ] E) → E × (E →L[ℝ] E), (∀ x, Ψ 0 x = x) ∧
        ∀ x, IsSol (fun _ => w p) fun t => Ψ t x := fun p => by
      obtain ⟨K₂, C₂, hK₂, hC₂⟩ := exists_lipschitzWith_bound ((hw p).of_le (by simp))
        (HasCompactSupport.intro hK₁ (hws p))
      have : CompleteSpace (E × (E →L[ℝ] E)) := FiniteDimensional.complete ℝ _
      exact exists_flow hK₂ hC₂
    choose Ψ hΨ0 hΨ using hflow
    have hΨj : HasJets n fun p => Ψ p 1 := ih hw hwj hK₁ hws hΨ0 hΨ
    have hfd : ∀ (p : U) x, fderiv ℝ (Θ p 1) x =
        (Ψ p 1 (x, ContinuousLinearMap.id ℝ E)).2 := fun p x =>
      (hasFDerivAt_flow_one ((hv p).of_le (by simp)) (HasCompactSupport.intro hK₀ (hsupp p))
        (hlip p) (h0 p) (hΘ p) hχ hχ1 (hΨ p _) (hΨ0 p _)).fderiv
    refine ⟨U, hU, hp₀, ?_⟩
    have e : (fun p : U => fderiv ℝ (Θ p 1)) = fun p x =>
        ContinuousLinearMap.snd ℝ E (E →L[ℝ] E) (Ψ p 1 (ContinuousLinearMap.inl ℝ E (E →L[ℝ] E) x
          + (0, ContinuousLinearMap.id ℝ E))) := by
      funext p x
      simp [hfd p x]
    rw [e]
    exact (hΨj.shift _).innerCLM _ |>.outerCLM _

end GaugeAnalysis.ReebGeneric
