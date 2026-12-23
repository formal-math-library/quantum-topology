/-
The frames of a curve bundle over a chart of curves give open maps.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Cocycle

/-!
# Charts of the total space are open

Over a chart of curves the frames of a curve bundle give an open continuous map of a product into
the total space: isomorphisms from nearby curves of another family into the chart can be chosen
near a given one.

## Main definitions

* `GromovWitten.CurveBundle.ofChart`: the point of the total space with given coordinates.

## Main results

* `GromovWitten.CurveBundle.exists_near`: isomorphisms near a given one into a chart.
* `GromovWitten.CurveBundle.isOpen_image_ofChart`, `GromovWitten.CurveBundle.continuousOn_ofChart`.
-/

open Set Filter Topology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

variable {g n d : ℕ} {c : OrbifoldChart d (StableNodalCurve.Moduli g n)}

/-- **Isomorphisms near a given one** exist, along a subsequence, from converging curves of a model
family into a chart of curves. -/
theorem CurveChart.exists_near (X : CurveChart c) {C : StableNodalCurve g n} {F : CoverDiscs C}
    {hN : ∃ f P r, F.Normalises f P r} {a : Fin F.paramDim → ℂ} (ha : ‖F.paramEquiv a‖ < 1 / 8)
    {p : ℕ → Fin F.paramDim → ℂ} (hp : Tendsto p atTop (𝓝 a)) {u : Fin d → ℂ} (hu : u ∈ c.source)
    {e : RiemannSurface.Biholomorph (F.curveFamily hN a).carrier (X.curve u).carrier}
    (he : IsNodalIso _ _ e) :
    ∃ (φ : ℕ → ℕ) (q : ℕ → Fin d → ℂ) (e' : ∀ k, RiemannSurface.Biholomorph
        (F.curveFamily hN (p (φ k))).carrier (X.curve (q k)).carrier),
      StrictMono φ ∧ Tendsto q atTop (𝓝 u) ∧ (∀ k, q k ∈ c.source) ∧ (∀ k, IsNodalIso _ _ (e' k)) ∧
      ∃ h h', IsModelLimit F hN a (fun k => p (φ k)) h ∧
        IsModelLimit X.discs X.normalises (X.param u) (fun k => X.param (q k)) h' ∧
        TendsToIsoBy h h' (fun k => ⇑(e' k).toEquiv) ⇑e.toEquiv := by
  -- points of the chart with the same curves
  have hmk : Tendsto (fun k => StableNodalCurve.Moduli.mk (F.curveFamily hN (p k))) atTop
      (𝓝 (c.toFun u)) := by
    have h := ((F.continuousOn_mk_curveFamily hN).continuousAt
      ((isOpen_lt F.paramEquiv.continuous.norm continuous_const).mem_nhds ha)).tendsto.comp hp
    rwa [mk_eq_mk_iff.2 ⟨e, he⟩, ← X.apply_eq u hu] at h
  have hev : ∀ i : ℕ, ∀ᶠ k in atTop, ∃ v ∈ Metric.ball u (1 / ((i : ℝ) + 1)) ∩ c.source,
      c.toFun v = StableNodalCurve.Moduli.mk (F.curveFamily hN (p k)) := fun i => by
    have hO := c.isOpen_image _ inter_subset_right
      (Metric.isOpen_ball (x := u) (ε := 1 / ((i : ℝ) + 1)).inter c.isOpen_source)
    filter_upwards [hmk.eventually (hO.mem_nhds
      ⟨u, ⟨Metric.mem_ball_self (by positivity), hu⟩, rfl⟩)] with k hk
    exact hk
  obtain ⟨φ, hφ, hφ'⟩ := extraction_forall_of_eventually' fun i => eventually_atTop.1 (hev i)
  choose q hq hqφ using hφ'
  have hqs := fun k => (hq k).2
  have hqu : Tendsto q atTop (𝓝 u) := tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero
    (fun _ => dist_nonneg) (fun k => (Metric.mem_ball.1 (hq k).1).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  choose e₁ he₁ using fun k => mk_eq_mk_iff.1 ((hqφ k).symm.trans (X.apply_eq _ (hqs k)))
  -- their limit differs from the given one by an automorphism
  obtain ⟨h, H⟩ := _root_.GromovWitten.exists_isModelLimit hN ha (hp.comp hφ.tendsto_atTop)
  obtain ⟨h', H'⟩ := X.exists_isModelLimit hu hqu
  obtain ⟨ψ, hψ, ε, hε, hl⟩ := H.exists_subseq H' e₁ he₁
  have hα := hε.symm.trans he
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = X.cls u u (biholTrans (biholSymm ε) e) := ⟨_, rfl⟩
  have hγu : c.act γ u = u := hγ ▸ X.act_cls u hu u hu _ hα
  have hq' : Tendsto (fun k => c.act γ (q (ψ k))) atTop (𝓝 u) := by
    have := ((c.act γ).continuous.tendsto u).comp (hqu.comp hψ.tendsto_atTop)
    rwa [hγu] at this
  have hqs' := fun k => c.act_mem γ _ (hqs (ψ k))
  choose e₂ he₂ hce₂ using fun k => X.exists_iso γ _ (hqs (ψ k))
  obtain ⟨h'', H''⟩ := X.exists_isModelLimit hu hq'
  obtain ⟨θ, hθ, hl'⟩ := X.exists_subseq hu hu (fun k => hqs (ψ k)) hqs' (H'.comp hψ) H'' e₂ he₂ hα
    fun k => (hce₂ k).trans hγ
  refine ⟨fun k => φ (ψ (θ k)), fun k => c.act γ (q (ψ (θ k))),
    fun k => biholTrans (e₁ (ψ (θ k))) (e₂ (θ k)), hφ.comp (hψ.comp hθ), hq'.comp hθ.tendsto_atTop,
    fun k => hqs' _, fun k => (he₁ _).trans (he₂ _), _, _, (H.comp hψ).comp hθ, H''.comp hθ, ?_⟩
  have := (hl.comp_strictMono hθ).trans hε hl'
  refine (congrArg (TendsToIsoBy _ _ _) (funext fun x => ?_)).mp this
  simp [biholTrans, biholSymm]

/-- Linear maps that converge at every vector converge jointly with the vector. -/
theorem tendsto_apply {ι : Type} [Fintype ι] {M : ℕ → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)}
    {M₀ : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)} (h : ∀ y, Tendsto (fun k => M k y) atTop (𝓝 (M₀ y)))
    {z : ℕ → ι → ℂ} {z₀ : ι → ℂ} (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun k => M k (z k)) atTop (𝓝 (M₀ z₀)) := by
  classical
  rw [M₀.pi_apply_eq_sum_univ z₀]
  simp only [fun k => (M k).pi_apply_eq_sum_univ (z k)]
  exact tendsto_finsetSum _ fun i _ => ((tendsto_pi_nhds.1 hz) i).smul (h _)

namespace CurveBundle

variable {ι : Type} {w : ι → ℕ} (V : CurveBundle g n w) (X : CurveChart c)

/-- The point of the total space over a point of a chart with given coordinates. -/
def ofChart (q : (Fin d → ℂ) × (ι → ℂ)) : V.Total :=
  Total.ofFrame V X.discs X.normalises (X.param q.1, q.2)

/-- The points of a chart over which the frame is continuous. -/
def chartBase : Set (Fin d → ℂ) :=
  {v ∈ c.source | X.param v ∈ V.domain X.discs X.normalises}

theorem isOpen_chartBase : IsOpen (V.chartBase X) :=
  X.continuousOn_param.isOpen_inter_preimage c.isOpen_source (V.isOpen_domain _ _)

theorem continuousOn_ofChart : ContinuousOn (V.ofChart X) (V.chartBase X ×ˢ univ) := by
  have h := Total.continuous_iff.1 (continuous_id (X := V.Total)) X.centre X.discs X.normalises
  refine h.comp (f := fun q : (Fin d → ℂ) × (ι → ℂ) => (X.param q.1, q.2)) ?_ ?_
  · exact (X.continuousOn_param.comp continuousOn_fst fun q hq => hq.1.1).prodMk continuousOn_snd
  · exact fun q hq => ⟨⟨hq.1.2, X.norm_param_lt _ hq.1.1⟩, trivial⟩

variable [Fintype ι]

/-- Two points of a chart with coordinates give one point of the total space when an isomorphism
carries the vectors to each other. -/
theorem ofChart_eq_ofChart_iff {u u' : Fin d → ℂ} (hu : u ∈ c.source) (hu' : u' ∈ c.source)
    {y y' : ι → ℂ} : V.ofChart X (u, y) = V.ofChart X (u', y') ↔
      ∃ γ, c.act γ u = u' ∧ V.cocycle X γ u y = y' := by
  refine Total.mk_eq_mk_iff.trans ⟨fun ⟨e, he, h⟩ => ?_, fun ⟨γ, hγ, h⟩ => ?_⟩
  · refine ⟨_, X.act_cls u hu u' hu' e he, ?_⟩
    rw [← V.transition_eq_cocycle X hu hu' he, transition_apply, ← LinearEquiv.eq_symm_apply]
    exact h
  · subst hγ
    obtain ⟨e, he, hce⟩ := X.exists_iso γ u hu
    refine ⟨e, he, ?_⟩
    have h₁ := V.transition_eq_cocycle X hu hu' he
    rw [hce] at h₁
    rw [← h₁, transition_apply] at h
    exact (LinearEquiv.eq_symm_apply _).2 h

/-- **Charts of the total space are open.** -/
theorem isOpen_image_ofChart {O : Set ((Fin d → ℂ) × (ι → ℂ))} (hO : IsOpen O)
    (hOs : O ⊆ V.chartBase X ×ˢ univ) : IsOpen (V.ofChart X '' O) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]
  intro C F hN
  refine isOpen_iff_mem_nhds.2 ?_
  rintro ⟨⟨a, z⟩, ⟨haD, ha⟩, haz⟩ ⟨⟨u, y⟩, huO, huq⟩
  by_contra hne
  obtain ⟨s, hs, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hne)
  have hu := (hOs huO).1
  obtain ⟨e, he, hey⟩ := Total.mk_eq_mk_iff.1 huq.symm
  have hs' := (continuous_subtype_val.tendsto _).comp hs
  have hsa : Tendsto (fun k => (s k).1.1) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hs'
  have hsz : Tendsto (fun k => (s k).1.2) atTop (𝓝 z) := (continuous_snd.tendsto _).comp hs'
  obtain ⟨φ, p, e', hφ, hp, hpc, he', h, h', H, H', hl⟩ := X.exists_near ha hsa hu.1 he
  have key := tendsto_apply (fun y => V.tendsto_frame _ _ _ _ _ haD _ hu.2 _ _ _ _ H H' e' he' e he
    hl y) (M := fun k => ((V.frame F hN _).symm.trans ((V.map (e' k) (he' k)).trans
      (V.frame X.discs X.normalises _))).toLinearMap)
    (M₀ := ((V.frame F hN a).symm.trans ((V.map e he).trans
      (V.frame X.discs X.normalises _))).toLinearMap) (hsz.comp hφ.tendsto_atTop)
  have hyz : V.frame X.discs X.normalises (X.param u) (V.map e he ((V.frame F hN a).symm z)) = y :=
    (LinearEquiv.eq_symm_apply _).1 hey
  obtain ⟨k, hk⟩ := ((hp.prodMk_nhds key).eventually (hO.mem_nhds (by
    change (u, V.frame X.discs X.normalises (X.param u) (V.map e he ((V.frame F hN a).symm z))) ∈ O
    rwa [hyz]))).exists
  refine hbad (φ k) ⟨_, hk, Total.mk_eq_mk_iff.2 ⟨_, (he' k).symm, ?_⟩⟩
  change V.map _ (he' k).symm ((V.frame X.discs X.normalises _).symm
    (V.frame X.discs X.normalises _ (V.map (e' k) (he' k) _))) = _
  rw [LinearEquiv.symm_apply_apply, V.map_symm_map]
  rfl

end CurveBundle

end GromovWitten
