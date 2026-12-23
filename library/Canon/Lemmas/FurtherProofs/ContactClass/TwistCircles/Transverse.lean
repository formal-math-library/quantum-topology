/-
Transversality of graphs in bands is stable.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Transversal

/-!
# Transversality of graphs is stable

In a band let the graphs of a continuous family of functions be given, with continuous derivatives.
If the graph of one parameter is transverse to a closed curve, so are those of the parameters near
it, and the crossings move little.

## Main results

* `FurtherProofs.ContactClass.eventually_transverse_graph`
* `FurtherProofs.ContactClass.eventually_graph_mem`
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] {P : Type*}
  [TopologicalSpace P]

/-- **Transversality of graphs is stable.** -/
theorem eventually_transverse_graph {G : ℝ × ℝ → S} (hG : IsBand G) {α : ℝ → S}
    (hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ α) (hαp : Periodic α (2 * π)) {g : P → ℝ → ℝ}
    (hg : Continuous fun p : P × ℝ => g p.1 p.2)
    (hg' : Continuous fun p : P × ℝ => deriv (g p.1) p.2) (hgs : ∀ u, ContDiff ℝ ∞ (g u))
    (hgp : ∀ u, Periodic (g u) (2 * π)) {u₀ : P} (h1 : ∀ t, |g u₀ t| < 1)
    (h : ∀ σ θ, α σ = G (θ, g u₀ θ) →
      signedArea (curveVelocity α σ) (curveVelocity (fun t => G (t, g u₀ t)) θ) ≠ 0) :
    ∀ᶠ u in 𝓝 u₀, ∀ σ θ, α σ = G (θ, g u θ) →
      signedArea (curveVelocity α σ) (curveVelocity (fun t => G (t, g u t)) θ) ≠ 0 := by
  have hd : ∀ u t, HasDerivAt (g u) (deriv (g u) t) t := fun u t =>
    ((hgs u).differentiable (by simp) t).hasDerivAt
  have key : ∀ᶠ u in 𝓝 u₀, ∀ p ∈ Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π),
      α p.1 = G (p.2, g u p.2) →
        signedArea (curveVelocity α p.1) (curveVelocity (fun t => G (t, g u t)) p.2) ≠ 0 := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (P := fun u (p : ℝ × ℝ) => α p.1 = G (p.2, g u p.2) →
        signedArea (curveVelocity α p.1) (curveVelocity (fun t => G (t, g u t)) p.2) ≠ 0)
      fun ⟨σ₀, θ₀⟩ _ => ?_
    have hw : Continuous fun p : P × ℝ × ℝ => g p.1 p.2.2 :=
      hg.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    by_cases he : α σ₀ = G (θ₀, g u₀ θ₀)
    · obtain ⟨Q, hQ, hQσ, hev, -⟩ := hG.exists_lift (g := fun _ => (0 : ℝ)) (fun _ => rfl) hα
        (q := (θ₀, g u₀ θ₀)) (h1 θ₀) he.symm
      have hv : (deriv Q σ₀).1 * deriv (g u₀) θ₀ - (deriv Q σ₀).2 * 1 ≠ 0 := fun hv0 => h σ₀ θ₀ he
        (by rw [hG.curveVelocity_eq (hQ.differentiableAt (by simp)).hasDerivAt hev,
          hG.curveVelocity_eq (γ := fun t => G (t, g u₀ t)) (q := fun t => (t, g u₀ t))
            ((hasDerivAt_id θ₀).prodMk (hd u₀ θ₀)) EventuallyEq.rfl, hQσ, signedArea_map, hv0,
          zero_mul])
      have hev1 : ∀ᶠ σ in 𝓝 σ₀, α σ = G (Q σ) ∧ α =ᶠ[𝓝 σ] G ∘ Q ∧ DifferentiableAt ℝ Q σ := by
        filter_upwards [hev, hev.eventuallyEq_nhds,
          (hQ.of_le (show ((1 : ℕ) : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)).eventually
            (by simp)] with σ h1 h2 h3
        exact ⟨h1, h2, h3.differentiableAt (by simp)⟩
      have hdQ : ContinuousAt (deriv Q) σ₀ :=
        (hQ.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
          (continuousAt_const (y := (1 : ℝ)))
      have hc0 : ContinuousAt (fun p : P × ℝ × ℝ => p.2.1) (u₀, (σ₀, θ₀)) :=
        (continuous_fst.comp continuous_snd).continuousAt
      have hc1 : ContinuousAt (fun p : P × ℝ × ℝ => Q p.2.1) (u₀, (σ₀, θ₀)) :=
        ContinuousAt.comp (g := Q) (f := fun p : P × ℝ × ℝ => p.2.1) hQ.continuousAt hc0
      have hc2 : ContinuousAt (fun p : P × ℝ × ℝ => deriv Q p.2.1) (u₀, (σ₀, θ₀)) :=
        ContinuousAt.comp (g := deriv Q) (f := fun p : P × ℝ × ℝ => p.2.1) hdQ hc0
      have hrot : Continuous fun p : P × ℝ × ℝ => deriv (g p.1) p.2.2 :=
        hg'.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      have e1 : ∀ᶠ p : P × ℝ × ℝ in 𝓝 (u₀, (σ₀, θ₀)), |(Q p.2.1).2| < 1 :=
        (continuous_abs.continuousAt.comp (continuous_snd.continuousAt.comp hc1)).eventually_lt
          continuousAt_const (by simpa [hQσ] using h1 θ₀)
      have e2 : ∀ᶠ p : P × ℝ × ℝ in 𝓝 (u₀, (σ₀, θ₀)), |g p.1 p.2.2| < 1 :=
        (continuous_abs.comp hw).continuousAt.eventually_lt continuousAt_const (h1 θ₀)
      have e3 : ∀ᶠ p : P × ℝ × ℝ in 𝓝 (u₀, (σ₀, θ₀)), |(Q p.2.1).1 - p.2.2| < 2 * π :=
        (continuous_abs.continuousAt.comp ((continuous_fst.continuousAt.comp hc1).sub
          (continuous_snd.comp continuous_snd).continuousAt)).eventually_lt continuousAt_const
          (by simp [hQσ, Real.pi_pos])
      have e4 : ∀ᶠ p : P × ℝ × ℝ in 𝓝 (u₀, (σ₀, θ₀)),
          (deriv Q p.2.1).1 * deriv (g p.1) p.2.2 - (deriv Q p.2.1).2 * 1 ≠ 0 :=
        (((continuous_fst.continuousAt.comp hc2).mul hrot.continuousAt).sub
          ((continuous_snd.continuousAt.comp hc2).mul continuousAt_const)).eventually_ne hv
      filter_upwards [e1, e2, e3, e4, hc0.eventually hev1] with ⟨u, σ, θ⟩ h1 h2 h3 h4 h5 hmeet
      obtain ⟨h5a, h5b, h5c⟩ := h5
      exact hG.signedArea_curveVelocity_ne_zero h5c.hasDerivAt
        ((hasDerivAt_id θ).prodMk (hd u θ)) h5b EventuallyEq.rfl
        (hG.eq_of_abs_lt h1 h2 (h5a.symm.trans hmeet) h3) h1 h4
    · have hne : ∀ᶠ p : P × ℝ × ℝ in 𝓝 (u₀, (σ₀, θ₀)), α p.2.1 ≠ G (p.2.2, g p.1 p.2.2) :=
        (isOpen_ne_fun (hα.continuous.comp (continuous_fst.comp continuous_snd))
          (hG.contMDiff.continuous.comp ((continuous_snd.comp continuous_snd).prodMk hw))).mem_nhds
          he
      filter_upwards [hne] with p hp hmeet
      exact absurd hmeet hp
  filter_upwards [key] with u hu σ θ hmeet
  set γ : ℝ → S := fun t => G (t, g u t) with hγ
  have hγs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ :=
    hG.contMDiff.comp (contDiff_id.prodMk (hgs u)).contMDiff
  have hγp : Periodic γ (2 * π) := fun t => by simp only [hγ, hgp u t, hG.periodic]
  obtain ⟨σ', hσ', eσ⟩ := (show Periodic (fun t => (α t, curveVelocity α t)) (2 * π) from
    fun t => by simp only [hαp t, periodic_curveVelocity hα hαp t]).exists_mem_Ico₀
      Real.two_pi_pos σ
  obtain ⟨θ', hθ', eθ⟩ := (show Periodic (fun t => (γ t, curveVelocity γ t)) (2 * π) from
    fun t => by simp only [hγp t, periodic_curveVelocity hγs hγp t]).exists_mem_Ico₀
      Real.two_pi_pos θ
  simp only [Prod.mk.injEq] at eσ eθ
  rw [eσ.2, eθ.2]
  exact hu (σ', θ') ⟨Ico_subset_Icc_self hσ', Ico_subset_Icc_self hθ'⟩
    (eσ.1.symm.trans (hmeet.trans eθ.1))

/-- **The crossings move little.**  If the graph of one parameter meets a closed curve only in the
set `U`, which is open, so do those of the parameters near it. -/
theorem eventually_graph_mem {G : ℝ × ℝ → S} (hG : IsBand G) {α : ℝ → S} (hα : Continuous α)
    (hαp : Periodic α (2 * π)) {g : P → ℝ → ℝ} (hg : Continuous fun p : P × ℝ => g p.1 p.2)
    (hgp : ∀ u, Periodic (g u) (2 * π)) {u₀ : P} {U : Set S} (hU : IsOpen U)
    (h : ∀ σ θ, α σ = G (θ, g u₀ θ) → α σ ∈ U) :
    ∀ᶠ u in 𝓝 u₀, ∀ σ θ, α σ = G (θ, g u θ) → α σ ∈ U := by
  have key : ∀ᶠ u in 𝓝 u₀, ∀ p ∈ Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π),
      α p.1 = G (p.2, g u p.2) → α p.1 ∈ U := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (P := fun u (p : ℝ × ℝ) => α p.1 = G (p.2, g u p.2) → α p.1 ∈ U) fun ⟨σ₀, θ₀⟩ _ => ?_
    have hc : Continuous fun p : P × ℝ × ℝ => α p.2.1 :=
      hα.comp (continuous_fst.comp continuous_snd)
    by_cases he : α σ₀ = G (θ₀, g u₀ θ₀)
    · filter_upwards [hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (h σ₀ θ₀ he))] with p hp _
        using hp
    · have hw : Continuous fun p : P × ℝ × ℝ => g p.1 p.2.2 :=
        hg.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      filter_upwards [(isOpen_ne_fun hc (hG.contMDiff.continuous.comp
        ((continuous_snd.comp continuous_snd).prodMk hw))).mem_nhds he] with p hp hmeet
      exact absurd hmeet hp
  filter_upwards [key] with u hu σ θ hmeet
  obtain ⟨σ', hσ', eσ⟩ := hαp.exists_mem_Ico₀ Real.two_pi_pos σ
  obtain ⟨θ', hθ', eθ⟩ := (show Periodic (fun t => G (t, g u t)) (2 * π) from
    fun t => by simp only [hgp u t, hG.periodic]).exists_mem_Ico₀ Real.two_pi_pos θ
  rw [eσ]
  exact hu (σ', θ') ⟨Ico_subset_Icc_self hσ', Ico_subset_Icc_self hθ'⟩
    (eσ.symm.trans (hmeet.trans eθ))

end FurtherProofs.ContactClass
