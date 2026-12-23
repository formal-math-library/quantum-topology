/-
Convergence in the total space of the Hodge bundle.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Open
import Canon.Lemmas.GromovWitten.Hodge.Bundle
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Unstable

/-!
# Convergence in the total space of the Hodge bundle

When stable curves converge by maps and regular differentials on them converge, their points of the
total space of the Hodge bundle converge.

## Main results

* `GromovWitten.IsNearLimit.tendsto_total_mk`.
-/

open Filter Set Topology StableMappingClass.Moduli RiemannSurface

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
  {h : ∀ k, C.carrier → (D k).carrier}

/-- Near the centre of a chart of curves converging curves are isomorphic to converging curves of
the chart, along a subsequence. -/
theorem CurveChart.exists_subseq_of_tendsto {d : ℕ}
    {c : OrbifoldChart d (StableNodalCurve.Moduli g n)} (X : CurveChart c) {u : Fin d → ℂ}
    (hu : u ∈ c.source)
    (hD : Tendsto (fun k => StableNodalCurve.Moduli.mk (D k)) atTop (𝓝 (c.toFun u))) :
    ∃ (φ : ℕ → ℕ) (q : ℕ → Fin d → ℂ)
      (e : ∀ k, Biholomorph (D (φ k)).carrier (X.curve (q k)).carrier),
      StrictMono φ ∧ Tendsto q atTop (𝓝 u) ∧ (∀ k, q k ∈ c.source) ∧ ∀ k, IsNodalIso _ _ (e k) := by
  have hev : ∀ i : ℕ, ∀ᶠ k in atTop, ∃ v ∈ Metric.ball u (1 / ((i : ℝ) + 1)) ∩ c.source,
      c.toFun v = StableNodalCurve.Moduli.mk (D k) := fun i => by
    have hO := c.isOpen_image _ inter_subset_right
      (Metric.isOpen_ball (x := u) (ε := 1 / ((i : ℝ) + 1)).inter c.isOpen_source)
    filter_upwards [hD.eventually (hO.mem_nhds
      ⟨u, ⟨Metric.mem_ball_self (by positivity), hu⟩, rfl⟩)] with k hk
    exact hk
  obtain ⟨φ, hφ, hφ'⟩ := extraction_forall_of_eventually' fun i => eventually_atTop.1 (hev i)
  choose q hq hqφ using hφ'
  choose e he using fun k => mk_eq_mk_iff.1 ((hqφ k).symm.trans (X.apply_eq _ (hq k).2))
  exact ⟨φ, q, e, hφ, tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero
    (fun _ => dist_nonneg) (fun k => (Metric.mem_ball.1 (hq k).1).le)
      tendsto_one_div_add_atTop_nhds_zero_nat, fun k => (hq k).2, he⟩

/-- Vectors over converging curves of a chart, with converging coordinates, converge. -/
theorem CurveBundle.tendsto_total_mk {ι : Type} {w : ι → ℕ} (V : CurveBundle g n w) {d : ℕ}
    {c : OrbifoldChart d (StableNodalCurve.Moduli g n)} (X : CurveChart c) {u : Fin d → ℂ}
    (hu : u ∈ V.chartBase X) {q : ℕ → Fin d → ℂ} (hq : Tendsto q atTop (𝓝 u))
    {e : ∀ k, Biholomorph (D k).carrier (X.curve (q k)).carrier} (he : ∀ k, IsNodalIso _ _ (e k))
    {γ : Biholomorph C.carrier (X.curve u).carrier} (hγ : IsNodalIso _ _ γ)
    {x : ∀ k, V.fibre (D k)} {x₀ : V.fibre C}
    (hx : Tendsto (fun k => V.frame X.discs X.normalises (X.param (q k)) (V.map (e k) (he k) (x k)))
      atTop (𝓝 (V.frame X.discs X.normalises (X.param u) (V.map γ hγ x₀)))) :
    Tendsto (fun k => (Total.mk (x k) : V.Total)) atTop (𝓝 (Total.mk x₀)) := by
  have hmk : ∀ {E : StableNodalCurve g n} {v : Fin d → ℂ} {f : Biholomorph E.carrier
      (X.curve v).carrier} (hf : IsNodalIso _ _ f) (y : V.fibre E), V.ofChart X
        (v, V.frame X.discs X.normalises (X.param v) (V.map f hf y)) = Total.mk y := fun hf y => by
    refine (Total.mk_eq_mk_iff.2 ⟨_, hf, ?_⟩).symm
    exact ((V.frame X.discs X.normalises _).symm_apply_apply _).symm
  have h := ((V.continuousOn_ofChart X).continuousAt (((V.isOpen_chartBase X).prod
    isOpen_univ).mem_nhds ⟨hu, mem_univ _⟩)).tendsto.comp (hq.prodMk_nhds hx)
  rw [hmk hγ] at h
  exact h.congr fun k => hmk (he k) (x k)

/-- **Converging differentials on converging curves** give converging points of the total space of
the Hodge bundle. -/
theorem IsNearLimit.tendsto_total_mk (H : IsNearLimit C D h) {θ : ∀ k, regularOneForms (D k).node}
    {θ₀ : regularOneForms C.node} (hθ : TendsToForm atTop h (range (specialPoint C))
      (fun k => (θ k : atlas ℂ (D k).carrier → ℂ → ℂ)) θ₀) :
    Tendsto (fun k => CurveBundle.Total.mk (V := hodgeBundle g n) (C := D k) (θ k)) atTop
      (𝓝 (CurveBundle.Total.mk (V := hodgeBundle g n) (C := C) θ₀)) := by
  have hg : 2 < 2 * g + n := by
    by_contra hg
    exact (isEmpty_moduli_of_le_two (not_lt.1 hg)).false (StableNodalCurve.Moduli.mk C)
  obtain ⟨c, hc, -, -, -, ⟨X⟩⟩ := exists_curveChart hg C
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ψ, hψ, hnψ⟩ := strictMono_subseq_of_tendsto_atTop hns
  have H₁ := H.comp hnψ
  obtain ⟨φ, q, e, hφ, hq, hqc, he⟩ := X.exists_subseq_of_tendsto c.zero_mem (hc ▸ H₁.tendsto_mk)
  obtain ⟨h', H'⟩ := X.exists_isModelLimit c.zero_mem hq
  obtain ⟨φ₁, hφ₁, γ, hγ, hl⟩ := (H₁.comp hφ).exists_subseq H'.isNearLimit e he
  obtain ⟨φ₂, hφ₂, hl'⟩ := ((H₁.comp hφ).comp hφ₁).exists_subseq_symm (H'.comp hφ₁).isNearLimit
    (fun k => he _) hγ hl
  have hm : StrictMono fun k => φ₁ (φ₂ k) := hφ₁.comp hφ₂
  have hσ : StrictMono fun k => ns (ψ (φ (φ₁ (φ₂ k)))) := hnψ.comp (hφ.comp hm)
  have h1 := (H'.comp hm).isNearLimit.tendsToForm_regularMap (fun k => he _) hγ
    (hl.comp_strictMono hφ₂) hl' (hθ.comp_tendsto H.isCurveLimit hσ.tendsto_atTop)
  have ha : X.param 0 ∈ frameDomain X.discs X.normalises := by
    rw [X.param_zero]
    exact zero_mem_frameDomain
  have h2 := tendsto_hodgeFrame (H'.comp hm) ha h1
  exact ⟨fun k => ψ (φ (φ₁ (φ₂ k))), (hodgeBundle g n).tendsto_total_mk X ⟨c.zero_mem, ha⟩
    (hq.comp hm.tendsto_atTop) (fun k => he (φ₁ (φ₂ k))) hγ h2⟩

end GromovWitten
