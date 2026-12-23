/-
Holomorphic curves in the common zeros of holomorphic functions.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherNotions.VanishingCycles.Lojasiewicz.Elimination
import Canon.Lemmas.FurtherNotions.VanishingCycles.Lojasiewicz.PlaneCurve
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic

/-!
# Curves in an analytic set

If the last coordinate is not zero on all common zeros of some holomorphic functions near the
origin, there is a holomorphic curve of common zeros through the origin on which this coordinate is
a power of the parameter.  The other coordinates are eliminated one after the other, and the curve
is lifted back by plane curves.  It follows that a holomorphic function is small against its
differential near a critical zero.

## Main results

* `FurtherNotions.VanishingCycles.exists_curve`
* `FurtherNotions.VanishingCycles.isLittleO_fderiv`
-/

open Set Filter Topology Metric FurtherTheory StableMappingClass.Moduli

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace FurtherNotions.VanishingCycles

/-- If each of some holomorphic functions vanishes on a curve near a point, they vanish there
together. -/
theorem eventually_forall_eq_zero {G ι : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [FiniteDimensional ℂ G] {F : ι → G → ℂ} {U : Set G} (hU : IsOpen U)
    (hF : ∀ i, DifferentiableOn ℂ (F i) U) {c : ℂ → G}
    (hc : AnalyticAt ℂ c 0) (hc0 : c 0 ∈ U) (h : ∀ i, ∀ᶠ s in 𝓝 0, F i (c s) = 0) :
    ∀ᶠ s in 𝓝 0, ∀ i, F i (c s) = 0 := by
  have := FiniteDimensional.complete ℂ G
  obtain ⟨δ, hδ, hδc⟩ := nhds_basis_ball.eventually_iff.1
    (hc.eventually_analyticAt.and (hc.continuousAt.eventually_mem (hU.mem_nhds hc0)))
  filter_upwards [ball_mem_nhds 0 hδ] with s hs i
  have ha : AnalyticOnNhd ℂ (F i ∘ c) (ball 0 δ) :=
    ((hF i).comp (fun s hs => (hδc hs).1.differentiableAt.differentiableWithinAt)
      fun s hs => (hδc hs).2).analyticOnNhd isOpen_ball
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
    (mem_ball_self hδ) (h i) hs

/-- **Curve selection.** If the common zeros of holomorphic functions near `0` do not all lie where
the last coordinate is zero, there is a holomorphic curve of common zeros through `0` on which the
last coordinate is a power of the parameter. -/
theorem exists_curve (n : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E],
      Module.finrank ℂ E = n → ∀ {ι : Type} {F : ι → E × ℂ → ℂ} {U : Set (E × ℂ)}, IsOpen U →
        (0 : E × ℂ) ∈ U → (∀ i, DifferentiableOn ℂ (F i) U) →
        (∃ᶠ p in 𝓝 (0 : E × ℂ), p.2 ≠ 0 ∧ ∀ i, F i p = 0) →
          ∃ (N : ℕ) (γ : ℂ → E), N ≠ 0 ∧ AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧
            ∀ᶠ s in 𝓝 0, ∀ i, F i (γ s, s ^ N) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E _ _ _ hE ι F U hU h0U hF hfr
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hU 0 h0U
  have hB0 : ∀ p ∈ ball (0 : E × ℂ) ρ, (p.1, (0 : ℂ)) ∈ ball (0 : E × ℂ) ρ := fun p hp => by
    rw [mem_ball_zero_iff, Prod.norm_mk, norm_zero] at *
    exact max_lt ((norm_fst_le p).trans_lt hp) hρ
  by_cases hall : ∀ i, ∀ p ∈ ball (0 : E × ℂ) ρ, F i p = 0
  · refine ⟨1, fun _ => 0, one_ne_zero, analyticAt_const, rfl, ?_⟩
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with s hs i
    refine hall i _ ?_
    rw [mem_ball_zero_iff, Prod.norm_mk, norm_zero, pow_one]
    exact max_lt hρ (mem_ball_zero_iff.1 hs)
  push Not at hall
  obtain ⟨i₀, p₁, hp₁, hp₁0⟩ := hall
  -- a power of the last coordinate splits off
  have hslice : ∀ s ∈ ball (0 : ℂ) ρ, (p₁.1, s) ∈ ball (0 : E × ℂ) ρ := fun s hs => by
    rw [mem_ball_zero_iff, Prod.norm_mk]
    exact max_lt ((norm_fst_le p₁).trans_lt (mem_ball_zero_iff.1 hp₁)) (mem_ball_zero_iff.1 hs)
  have hp₁s : p₁.2 ∈ ball (0 : ℂ) ρ :=
    mem_ball_zero_iff.2 ((norm_snd_le p₁).trans_lt (mem_ball_zero_iff.1 hp₁))
  have hord : analyticOrderAt (fun s => F i₀ (p₁.1, s)) 0 ≠ ⊤ := fun htop => by
    have ha : AnalyticOnNhd ℂ (fun s => F i₀ (p₁.1, s)) (ball 0 ρ) :=
      (((hF i₀).mono hρU).comp (f := fun s : ℂ => (p₁.1, s)) (by fun_prop) hslice).analyticOnNhd
        isOpen_ball
    exact hp₁0 (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
      (mem_ball_self hρ) (analyticOrderAt_eq_top.1 htop) hp₁s)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hord
  obtain ⟨k, q, hq, ⟨x₁, hx₁, hqx₁⟩, hqk⟩ := exists_eq_pow_snd_mul isOpen_ball hB0 (hB0 p₁ hp₁) m
    ((hF i₀).mono hρU) hm.symm
  -- eliminate a direction
  let G : Option ι → E × ℂ → ℂ := fun o => o.elim q F
  have hG : ∀ o, DifferentiableOn ℂ (G o) (ball 0 ρ) := fun o => by
    cases o
    exacts [hq, (hF _).mono hρU]
  have hGfr : ∃ᶠ p in 𝓝 (0 : E × ℂ), p.2 ≠ 0 ∧ ∀ o, G o p = 0 := by
    refine (hfr.and_eventually (ball_mem_nhds 0 hρ)).mono fun p ⟨⟨hp, hpF⟩, hpρ⟩ =>
      ⟨hp, fun o => ?_⟩
    cases o
    · exact (mul_eq_zero.1 ((hqk p hpρ).symm.trans (hpF i₀))).resolve_left (pow_ne_zero k hp)
    · exact hpF _
  have hG0 : G none 0 = 0 := by
    by_contra h
    obtain ⟨p, ⟨-, hp⟩, hp'⟩ := (hGfr.and_eventually
      (((hG none).differentiableAt (ball_mem_nhds 0 hρ)).continuousAt.eventually_ne h)).exists
    exact hp' (hp none)
  obtain ⟨K, S, W, Φ, hK, hW, h0W, hΦ, hup, hdown⟩ := exists_elimination hG hG0 hx₁ hqx₁
  obtain ⟨N, γ, hN, hγ, hγ0, hγΦ⟩ := ih _ (hE ▸ hK) rfl hW h0W hΦ
    (((by fun_prop : Continuous fun p : E × ℂ => (S p.1, p.2)).tendsto' 0 0
      (by simp)).frequently ((hGfr.and_eventually hup).mono fun p hp => ⟨hp.1.1, hp.2 hp.1.2⟩))
  -- a plane curve over the curve for the remaining coordinates
  let c : ℂ × ℂ → E × ℂ := fun p => (K.subtypeL (γ p.2) + p.1 • x₁, p.2 ^ N)
  have hc0 : c 0 = 0 := by simp [c, hγ0, hN]
  have hc : AnalyticAt ℂ c 0 :=
    (((K.subtypeL.analyticAt _).comp (hγ.comp_of_eq analyticAt_snd rfl)).add
      (analyticAt_fst.smul analyticAt_const)).prod (analyticAt_snd.pow N)
  obtain ⟨N', β, hN', hβ, hβ0, hβG⟩ := exists_planeCurve (F := fun o p => G o (c p)) (fun o =>
    (analyticOnNhd_of_differentiableOn isOpen_ball (hG o) 0 (mem_ball_self hρ)).comp_of_eq hc hc0)
    (by
      rw [nhds_basis_ball.frequently_iff]
      intro ε hε
      have h1 : Tendsto (fun s => (γ s, s ^ N)) (𝓝 0) (𝓝 (0 : K × ℂ)) := by
        have h2 := (hγ.continuousAt.prodMk (continuous_pow N).continuousAt).tendsto
        rwa [hγ0, zero_pow hN] at h2
      obtain ⟨s, ⟨⟨h2, h3⟩, hs⟩, hs0⟩ := (((((h1.eventually (hdown ε hε)).and hγΦ).and
        (ball_mem_nhds 0 hε)).filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := {0}ᶜ))).exists
      obtain ⟨w, hw, hwG⟩ := h2 h3
      refine ⟨(w, s), ?_, hs0, hwG⟩
      rw [mem_ball_zero_iff, Prod.norm_mk]
      exact max_lt (mem_ball_zero_iff.1 hw) (mem_ball_zero_iff.1 hs))
  have hγ' : AnalyticAt ℂ (fun s => K.subtypeL (γ (s ^ N')) + β s • x₁) 0 :=
    ((K.subtypeL.analyticAt _).comp (hγ.comp_of_eq (analyticAt_id.pow N') (by simp [hN']))).add
      (hβ.smul analyticAt_const)
  refine ⟨N' * N, _, mul_ne_zero hN' hN, hγ', by simp [hN', hγ0, hβ0], ?_⟩
  refine eventually_forall_eq_zero (F := F) (U := U)
    (c := fun s => (K.subtypeL (γ (s ^ N')) + β s • x₁, s ^ (N' * N))) hU hF
    (hγ'.prod (analyticAt_id.pow _)) ?_ fun i => ?_
  · have h2 : ((0 : E), (0 : ℂ)) ∈ U := h0U
    simpa [hN', hN, hγ0, hβ0] using h2
  · filter_upwards [hβG (some i)] with s hs
    rw [pow_mul]
    exact hs

/-- A holomorphic function is small against its differential near a zero. -/
theorem isLittleO_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {f : E → ℂ} {z : E} (hf : AnalyticAt ℂ f z) (h0 : f z = 0) :
    f =o[𝓝 z] fderiv ℂ f := by
  have := FiniteDimensional.complete ℂ E
  have := FiniteDimensional.proper ℂ (E →L[ℂ] ℂ)
  rw [Asymptotics.isLittleO_iff]
  by_contra! hcon
  obtain ⟨c, hc, hfr⟩ := hcon
  -- logarithmic derivatives at these points accumulate
  obtain ⟨x, hx, hxc⟩ := exists_seq_forall_of_frequently hfr
  have hfx : ∀ k, f (x k) ≠ 0 := fun k h => by
    have h1 := hxc k
    rw [h, norm_zero] at h1
    exact h1.not_ge (by positivity)
  obtain ⟨L₀, -, φ, hφ, hL⟩ := (isCompact_closedBall (0 : E →L[ℂ] ℂ) c⁻¹).tendsto_subseq
    (x := fun k => (f (x k))⁻¹ • fderiv ℂ f (x k)) fun k => by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 (hfx k)),
        ← div_eq_mul_inv, le_div_iff₀ hc, mul_comm]
      exact (hxc k).le
  let F : Option E → (E × (E →L[ℂ] ℂ)) × ℂ → ℂ := fun o p => o.elim (f (z + p.1.1) - p.2)
    fun e => fderiv ℂ f (z + p.1.1) e - p.2 * (L₀ + p.1.2) e
  let U : Set ((E × (E →L[ℂ] ℂ)) × ℂ) := {p | AnalyticAt ℂ f (z + p.1.1)}
  have hF : ∀ o, DifferentiableOn ℂ (F o) U := fun o p hp => by
    have h2 : DifferentiableAt ℂ (fun p : (E × (E →L[ℂ] ℂ)) × ℂ => f (z + p.1.1)) p :=
      (show AnalyticAt ℂ f _ from hp).differentiableAt.comp p (by fun_prop)
    have h3 : DifferentiableAt ℂ (fun p : (E × (E →L[ℂ] ℂ)) × ℂ => fderiv ℂ f (z + p.1.1)) p :=
      (show AnalyticAt ℂ f _ from hp).fderiv.differentiableAt.comp p
        (f := fun p : (E × (E →L[ℂ] ℂ)) × ℂ => z + p.1.1) (by fun_prop)
    refine DifferentiableAt.differentiableWithinAt ?_
    cases o
    · exact h2.fun_sub (by fun_prop)
    · exact (h3.clm_apply (by fun_prop)).fun_sub (by fun_prop)
  have hP : Tendsto (fun k => ((x (φ k) - z, (f (x (φ k)))⁻¹ • fderiv ℂ f (x (φ k)) - L₀),
      f (x (φ k)))) atTop (𝓝 (0 : (E × (E →L[ℂ] ℂ)) × ℂ)) := by
    refine (Tendsto.prodMk_nhds ?_ ?_).prodMk_nhds ?_
    · simpa using (hx.comp hφ.tendsto_atTop).sub_const z
    · simpa using hL.sub_const L₀
    · simpa [h0, Function.comp_def] using hf.continuousAt.tendsto.comp (hx.comp hφ.tendsto_atTop)
  obtain ⟨N, γ, hN, hγ, hγ0, hγF⟩ := exists_curve _ rfl
    ((isOpen_analyticAt ℂ f).preimage (by fun_prop)) (by simpa [U] using hf) hF
    (hP.frequently (Frequently.of_forall fun k => ⟨hfx _, fun o => by
      cases o
      · simp [F]
      · simp [F, hfx]⟩))
  -- on a curve of such points `f` is a power of the parameter
  have hx1 : AnalyticAt ℂ (fun s => z + (γ s).1) 0 :=
    analyticAt_const.add ((ContinuousLinearMap.fst ℂ E (E →L[ℂ] ℂ)).analyticAt _ |>.comp hγ)
  have hpow : (fun s => f (z + (γ s).1)) =ᶠ[𝓝 0] fun s => s ^ N :=
    hγF.mono fun s hs => sub_eq_zero.1 (hs none)
  have hev : ∀ᶠ s in 𝓝 (0 : ℂ), s ≠ 0 →
      s * (L₀ + (γ s).2) (deriv (fun s => z + (γ s).1) s) = N := by
    have hf0 : AnalyticAt ℂ f (z + (γ 0).1) := by simpa [hγ0] using hf
    filter_upwards [hγF, hpow.eventuallyEq_nhds, hx1.eventually_analyticAt,
      hx1.continuousAt.eventually hf0.eventually_analyticAt] with s hs hsp hsx hsf hs0
    have h1 := (hsf.differentiableAt.hasFDerivAt.comp_hasDerivAt s
      hsx.differentiableAt.hasDerivAt).congr_of_eventuallyEq hsp.symm
    have h2 := h1.unique (hasDerivAt_pow N s)
    have h3 : fderiv ℂ f (z + (γ s).1) _ = s ^ N * (L₀ + (γ s).2) _ :=
      sub_eq_zero.1 (hs (some (deriv (fun s => z + (γ s).1) s)))
    refine mul_left_cancel₀ (pow_ne_zero (N - 1) hs0) ?_
    rw [← mul_assoc, pow_sub_one_mul hN, ← h3, h2, mul_comm]
  have hlim : Tendsto (fun s => s * (L₀ + (γ s).2) (deriv (fun s => z + (γ s).1) s))
      (𝓝 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun s => L₀ + (γ s).2) 0 := continuousAt_const.add hγ.continuousAt.snd
    have h2 := (continuousAt_id.fun_mul (h1.clm_apply hx1.deriv.continuousAt)).tendsto
    rwa [id, zero_mul] at h2
  refine hN (Nat.cast_injective (R := ℂ) (Eq.trans ?_ Nat.cast_zero.symm))
  refine tendsto_nhds_unique ((tendsto_const_nhds (f := 𝓝[≠] (0 : ℂ))).congr' ?_)
    (hlim.mono_left nhdsWithin_le_nhds)
  exact eventually_nhdsWithin_iff.2 (hev.mono fun s hs hs0 => (hs hs0).symm)

end FurtherNotions.VanishingCycles
