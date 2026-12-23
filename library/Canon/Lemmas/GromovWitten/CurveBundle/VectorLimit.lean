/-
Converging vectors of curve bundles.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Operations
import Canon.Lemmas.GromovWitten.Hodge.TotalLimit

/-!
# Converging vectors of curve bundles

Let stable curves converge by maps.  Vectors of a curve bundle over them converge when their
coordinates in the model families do so, after isomorphisms that converge.  The converging sequences
of the total space are those of converging vectors.  Linear forms converge when their values at
converging vectors do so.

## Main definitions

* `GromovWitten.CurveBundle.TendsToVector`: converging vectors.

## Main results

* `GromovWitten.CurveBundle.TendsToVector.tendsto_mk`,
  `GromovWitten.CurveBundle.exists_tendsToVector`,
  `GromovWitten.CurveBundle.exists_subseq_of_tendsto_mk`: converging sequences of the total space.
* `GromovWitten.CurveBundle.Total.continuous_of_tendsToVector`: continuous maps.
* `GromovWitten.CurveBundle.tendsToVector_of_smul`: a criterion for convergence.
* `GromovWitten.CurveBundle.tendsToVector_dual_iff`: linear forms.
* `GromovWitten.CurveBundle.tendsToVector_pi_iff`: families of vectors.
-/

open Filter Set Topology StableMappingClass.Moduli RiemannSurface

noncomputable section

namespace GromovWitten.CurveBundle

variable {g n : ℕ} {ι : Type} {w : ι → ℕ} (V : CurveBundle g n w) {C C' : StableNodalCurve g n}
  {D D' : ℕ → StableNodalCurve g n} {h : ∀ k, C.carrier → (D k).carrier}
  {h' : ∀ k, C'.carrier → (D' k).carrier}

/-- Vectors `x k` of a curve bundle over curves that tend to `C` by the maps `h k` **tend to the
vector** `x₀`: their coordinates in the model families do so, after isomorphisms that converge. -/
def TendsToVector (h : ∀ k, C.carrier → (D k).carrier) (x : ∀ k, V.fibre (D k)) (x₀ : V.fibre C) :
    Prop :=
  ∀ (E : StableNodalCurve g n) (F : CoverDiscs E) (hN : ∃ f P r, F.Normalises f P r),
    ∀ a ∈ V.domain F hN, ∀ p h', IsModelLimit F hN a p h' → ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ (e : ∀ k, Biholomorph (D (φ k)).carrier (F.curveFamily hN (p k)).carrier)
        (he : ∀ k, IsNodalIso _ _ (e k)) (γ : Biholomorph C.carrier (F.curveFamily hN a).carrier)
        (hγ : IsNodalIso _ _ γ),
        TendsToIsoBy (fun k => h (φ k)) h' (fun k => ⇑(e k).toEquiv) ⇑γ.toEquiv →
          Tendsto (fun k => V.frame F hN (p k) (V.map (e k) (he k) (x (φ k)))) atTop
            (𝓝 (V.frame F hN a (V.map γ hγ x₀)))

/-- Converging curves are isomorphic to curves of a model family that converge to its centre, along
a subsequence, by isomorphisms that converge together with their inverses. -/
theorem _root_.GromovWitten.IsNearLimit.exists_model (H : IsNearLimit C D h) :
    ∃ (φ : ℕ → ℕ) (E : StableNodalCurve g n) (F : CoverDiscs E)
      (hN : ∃ f P r, F.Normalises f P r) (a : Fin F.paramDim → ℂ) (p : ℕ → Fin F.paramDim → ℂ)
      (h' : ∀ k, (F.curveFamily hN a).carrier → (F.curveFamily hN (p k)).carrier)
      (e : ∀ k, Biholomorph (D (φ k)).carrier (F.curveFamily hN (p k)).carrier)
      (γ : Biholomorph C.carrier (F.curveFamily hN a).carrier),
      StrictMono φ ∧ a = 0 ∧ IsModelLimit F hN a p h' ∧ (∀ k, IsNodalIso _ _ (e k)) ∧
        IsNodalIso _ _ γ ∧
        TendsToIsoBy (fun k => h (φ k)) h' (fun k => ⇑(e k).toEquiv) ⇑γ.toEquiv ∧
          TendsToIsoBy h' (fun k => h (φ k)) (fun k => ⇑(e k).toEquiv.symm) ⇑γ.toEquiv.symm := by
  have hg : 2 < 2 * g + n := by
    by_contra hg
    exact (isEmpty_moduli_of_le_two (not_lt.1 hg)).false (StableNodalCurve.Moduli.mk C)
  obtain ⟨c, hc, -, -, -, ⟨X⟩⟩ := exists_curveChart hg C
  obtain ⟨φ, q, e, hφ, hq, hqc, he⟩ := X.exists_subseq_of_tendsto c.zero_mem (hc ▸ H.tendsto_mk)
  obtain ⟨h', H'⟩ := X.exists_isModelLimit c.zero_mem hq
  obtain ⟨φ₁, hφ₁, γ, hγ, hl⟩ := (H.comp hφ).exists_subseq H'.isNearLimit e he
  obtain ⟨φ₂, hφ₂, hl'⟩ := ((H.comp hφ).comp hφ₁).exists_subseq_symm (H'.comp hφ₁).isNearLimit
    (fun k => he _) hγ hl
  exact ⟨_, _, X.discs, X.normalises, _, _, _, fun k => e (φ₁ (φ₂ k)), γ,
    hφ.comp (hφ₁.comp hφ₂), X.param_zero, H'.comp (hφ₁.comp hφ₂), fun k => he _, hγ,
    hl.comp_strictMono hφ₂, hl'⟩

variable {V}

namespace TendsToVector

variable {x : ∀ k, V.fibre (D k)} {x₀ : V.fibre C}

/-- A subsequence has the same limit. -/
theorem comp (hx : V.TendsToVector h x x₀) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    V.TendsToVector (fun k => h (φ k)) (fun k => x (φ k)) x₀ :=
  fun E F hN a ha p h' H ψ hψ e he γ hγ hl =>
    hx E F hN a ha p h' H (φ ∘ ψ) (hφ.comp hψ) e he γ hγ hl

/-- Converging isomorphisms carry converging vectors to converging vectors. -/
theorem map (hx : V.TendsToVector h x x₀) {e : ∀ k, Biholomorph (D k).carrier (D' k).carrier}
    (he : ∀ k, IsNodalIso (D k) (D' k) (e k)) {γ : Biholomorph C.carrier C'.carrier}
    (hγ : IsNodalIso C C' γ)
    (hl : TendsToIsoBy h h' (fun k => ⇑(e k).toEquiv) ⇑γ.toEquiv) :
    V.TendsToVector h' (fun k => V.map (e k) (he k) (x k)) (V.map γ hγ x₀) := by
  intro E F hN a ha p h'' H φ hφ e' he' γ' hγ' hl'
  have h₁ := hx E F hN a ha p h'' H φ hφ (fun k => biholTrans (e (φ k)) (e' k))
    (fun k => (he (φ k)).trans (he' k)) (biholTrans γ γ') (hγ.trans hγ')
    ((hl.comp_strictMono hφ).trans hγ hl')
  rw [V.map_trans _ _ hγ hγ'] at h₁
  exact h₁.congr fun k => congrArg _ (V.map_trans _ _ _ _ _)

/-- The coordinates in a model family converge. -/
theorem tendsto_frame {F : CoverDiscs C} {hN : ∃ f P r, F.Normalises f P r}
    {a : Fin F.paramDim → ℂ} (ha : a ∈ V.domain F hN) {p : ℕ → Fin F.paramDim → ℂ}
    {h : ∀ k, (F.curveFamily hN a).carrier → (F.curveFamily hN (p k)).carrier}
    (H : IsModelLimit F hN a p h) {x : ∀ k, V.fibre (F.curveFamily hN (p k))}
    {x₀ : V.fibre (F.curveFamily hN a)} (hx : V.TendsToVector h x x₀) :
    Tendsto (fun k => V.frame F hN (p k) (x k)) atTop (𝓝 (V.frame F hN a x₀)) := by
  have h₁ := hx C F hN a ha p h H id strictMono_id (fun k => biholRefl _)
    (fun k => isNodalIso_refl _) (biholRefl _) (isNodalIso_refl _) fun x _ V hV =>
      ⟨V, hV, .of_forall fun k y hy => ⟨y, hy, rfl⟩⟩
  simpa only [map_refl, id] using h₁

end TendsToVector

/-- Vectors converge when each subsequence has a subsequence that does so. -/
theorem tendsToVector_of_subseq {x : ∀ k, V.fibre (D k)} {x₀ : V.fibre C}
    (hs : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      V.TendsToVector (fun k => h (φ (ψ k))) (fun k => x (φ (ψ k))) x₀) :
    V.TendsToVector h x x₀ := by
  intro E F hN a ha p h' H φ hφ e he γ hγ hl
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ψ, hψ, hnψ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨χ, hχ, hx⟩ := hs _ (hφ.comp hnψ)
  exact ⟨fun k => ψ (χ k), hx E F hN a ha _ _ (H.comp (hnψ.comp hχ)) id strictMono_id _
    (fun k => he _) γ hγ (hl.comp_strictMono (hnψ.comp hχ))⟩

variable [Fintype ι]

/-- **Vectors with converging coordinates** in a model family converge. -/
theorem tendsToVector_symm_frame {F : CoverDiscs C} {hN : ∃ f P r, F.Normalises f P r}
    {a : Fin F.paramDim → ℂ} (ha : a ∈ V.domain F hN) {p : ℕ → Fin F.paramDim → ℂ}
    {h : ∀ k, (F.curveFamily hN a).carrier → (F.curveFamily hN (p k)).carrier}
    (H : IsModelLimit F hN a p h) {y : ℕ → ι → ℂ} {y₀ : ι → ℂ} (hy : Tendsto y atTop (𝓝 y₀)) :
    V.TendsToVector h (fun k => (V.frame F hN (p k)).symm (y k)) ((V.frame F hN a).symm y₀) := by
  intro E F' hN' a' ha' p' h' H' φ hφ e he γ hγ hl
  exact tendsto_apply (M := fun k => ((V.frame F hN (p (φ k))).symm.trans
    ((V.map (e k) (he k)).trans (V.frame F' hN' (p' k)))).toLinearMap)
    (M₀ := ((V.frame F hN a).symm.trans ((V.map γ hγ).trans (V.frame F' hN' a'))).toLinearMap)
    (V.tendsto_frame F hN F' hN' a ha a' ha' _ p' _ h' (H.comp hφ) H' e he γ hγ hl)
    (hy.comp hφ.tendsto_atTop)

/-- Vectors converge when their coordinates do so after isomorphisms to the curves of a model family
that converge together with their inverses. -/
theorem tendsToVector_of_frame {F : CoverDiscs C'} {hN : ∃ f P r, F.Normalises f P r}
    {a : Fin F.paramDim → ℂ} (ha : a ∈ V.domain F hN) {p : ℕ → Fin F.paramDim → ℂ}
    {h' : ∀ k, (F.curveFamily hN a).carrier → (F.curveFamily hN (p k)).carrier}
    (H : IsModelLimit F hN a p h') {x : ∀ k, V.fibre (D k)} {x₀ : V.fibre C}
    {e : ∀ k, Biholomorph (D k).carrier (F.curveFamily hN (p k)).carrier}
    (he : ∀ k, IsNodalIso _ _ (e k)) {γ : Biholomorph C.carrier (F.curveFamily hN a).carrier}
    (hγ : IsNodalIso _ _ γ)
    (hl : TendsToIsoBy h' h (fun k => ⇑(e k).toEquiv.symm) ⇑γ.toEquiv.symm)
    (hx : Tendsto (fun k => V.frame F hN (p k) (V.map (e k) (he k) (x k))) atTop
      (𝓝 (V.frame F hN a (V.map γ hγ x₀)))) : V.TendsToVector h x x₀ := by
  have h₁ := (tendsToVector_symm_frame ha H hx).map (e := fun k => biholSymm (e k))
    (fun k => (he k).symm) (γ := biholSymm γ) hγ.symm hl
  simpa only [LinearEquiv.symm_apply_apply, map_symm_map] using h₁

omit [Fintype ι] in
/-- **Converging vectors over converging curves** give converging points of the total space. -/
theorem TendsToVector.tendsto_mk (H : IsNearLimit C D h) {x : ∀ k, V.fibre (D k)} {x₀ : V.fibre C}
    (hx : V.TendsToVector h x x₀) :
    Tendsto (fun k => (Total.mk (x k) : V.Total)) atTop (𝓝 (Total.mk x₀)) := by
  have hg : 2 < 2 * g + n := by
    by_contra hg
    exact (isEmpty_moduli_of_le_two (not_lt.1 hg)).false (StableNodalCurve.Moduli.mk C)
  obtain ⟨c, hc, -, -, -, ⟨X⟩⟩ := exists_curveChart hg C
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ψ, hψ, hnψ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨φ, q, e, hφ, hq, hqc, he⟩ :=
    X.exists_subseq_of_tendsto c.zero_mem (hc ▸ (H.comp hnψ).tendsto_mk)
  obtain ⟨h', H'⟩ := X.exists_isModelLimit c.zero_mem hq
  obtain ⟨φ₁, hφ₁, γ, hγ, hl⟩ := ((H.comp hnψ).comp hφ).exists_subseq H'.isNearLimit e he
  have ha : X.param 0 ∈ V.domain X.discs X.normalises := by
    rw [X.param_zero]
    exact V.zero_mem_domain _ _
  exact ⟨fun k => ψ (φ (φ₁ k)), V.tendsto_total_mk X ⟨c.zero_mem, ha⟩ (hq.comp hφ₁.tendsto_atTop)
    (fun k => he (φ₁ k)) hγ
    (hx _ _ _ _ ha _ _ (H'.comp hφ₁) _ ((hnψ.comp hφ).comp hφ₁) _ _ γ hγ hl)⟩

/-- **A converging sequence of the total space** consists in the end of converging vectors over
converging curves. -/
theorem exists_tendsToVector {X : ℕ → V.Total} {X₀ : V.Total} (hX : Tendsto X atTop (𝓝 X₀)) :
    ∃ (C : StableNodalCurve g n) (D : ℕ → StableNodalCurve g n)
      (h : ∀ k, C.carrier → (D k).carrier) (x : ∀ k, V.fibre (D k)) (x₀ : V.fibre C),
      IsNearLimit C D h ∧ V.TendsToVector h x x₀ ∧ (∀ᶠ k in atTop, Total.mk (x k) = X k) ∧
        Total.mk x₀ = X₀ := by
  obtain ⟨c, K, y, h0, rfl⟩ := V.exists_ofChart_eq X₀
  rw [V.nhds_ofChart K h0] at hX
  obtain ⟨q, hq, hqx⟩ := exists_tendsto_of_tendsto_map hX
  obtain ⟨h, H⟩ := K.exists_isModelLimit c.zero_mem ((continuous_fst.tendsto _).comp hq)
  exact ⟨_, _, h, _, _, H.isNearLimit,
    tendsToVector_symm_frame h0.2 H ((continuous_snd.tendsto _).comp hq), hqx, rfl⟩

/-- **Vectors over converging curves** whose classes converge have converging subsequences, up to an
automorphism of the limit curve. -/
theorem exists_subseq_of_tendsto_mk (H : IsNearLimit C D h) {x : ∀ k, V.fibre (D k)}
    {x₀ : V.fibre C} (hx : Tendsto (fun k => (Total.mk (x k) : V.Total)) atTop (𝓝 (.mk x₀))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (γ : Biholomorph C.carrier C.carrier) (hγ : IsNodalIso C C γ),
      V.TendsToVector (fun k => h (φ k)) (fun k => x (φ k)) (V.map γ hγ x₀) := by
  obtain ⟨C', D', h', x', x₀', H', hx', hk, h0⟩ := exists_tendsToVector hx
  obtain ⟨N, hN⟩ := eventually_atTop.1 hk
  have hs : StrictMono fun k => N + k := fun _ _ h => Nat.add_lt_add_left h N
  choose e he hex using fun k => Total.mk_eq_mk_iff.1 (hN (N + k) (N.le_add_right k))
  obtain ⟨γ₀, hγ₀, rfl⟩ := Total.mk_eq_mk_iff.1 h0
  obtain ⟨φ, hφ, γ, hγ, hl⟩ := (H'.comp hs).exists_subseq (H.comp hs) e he
  refine ⟨fun k => N + φ k, hs.comp hφ, biholTrans (biholSymm γ₀) γ, hγ₀.symm.trans hγ, ?_⟩
  rw [V.map_trans _ _ hγ₀.symm hγ, map_symm_map]
  exact (funext fun k => hex (φ k) : (fun k => V.map _ (he (φ k)) (x' (N + φ k))) = _) ▸
    (hx'.comp (hs.comp hφ)).map (fun k => he (φ k)) hγ hl

/-- **A map out of the total space is continuous** when it carries converging vectors over
converging curves to converging points. -/
theorem Total.continuous_of_tendsToVector {Z : Type*} [TopologicalSpace Z] {f : V.Total → Z}
    (hf : ∀ {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
      {h : ∀ k, C.carrier → (D k).carrier} {x : ∀ k, V.fibre (D k)} {x₀ : V.fibre C},
      IsNearLimit C D h → V.TendsToVector h x x₀ →
        Tendsto (fun k => f (mk (x k))) atTop (𝓝 (f (mk x₀)))) : Continuous f := by
  refine continuous_iff_seqContinuous.2 fun X X₀ hX => ?_
  obtain ⟨C, D, h, x, x₀, H, hx, hk, rfl⟩ := exists_tendsToVector hX
  exact (hf H hx).congr' (hk.mono fun k hk => congrArg f hk)

/-- **Vectors converge** when all limits of their multiples are multiples of one vector. -/
theorem tendsToVector_of_smul (H : IsNearLimit C D h) {x : ∀ k, V.fibre (D k)} {x₀ : V.fibre C}
    (hx : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (c : ℕ → ℂ) (c₀ : ℂ) (x' : V.fibre C),
      Tendsto c atTop (𝓝 c₀) → V.TendsToVector (fun k => h (φ k)) (fun k => c k • x (φ k)) x' →
        x' = c₀ • x₀) : V.TendsToVector h x x₀ := by
  refine tendsToVector_of_subseq fun φ hφ => ?_
  obtain ⟨χ, E, F, hN, a, p, h', e, γ, hχ, rfl, H', he, hγ, hl, hl'⟩ := (H.comp hφ).exists_model
  -- the coordinates, and multiples of them that are bounded
  let y (k : ℕ) : ι → ℂ := V.frame F hN (p k) (V.map (e k) (he k) (x (φ (χ k))))
  let c (k : ℕ) : ℂ := ((1 + ‖y k‖)⁻¹ : ℝ)
  have hc (k : ℕ) : ‖c k‖ = (1 + ‖y k‖)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hcy (k : ℕ) : ‖c k • y k‖ = 1 - ‖c k‖ := by
    rw [norm_smul, hc]
    have : 1 + ‖y k‖ ≠ 0 := by positivity
    field_simp
    ring
  have hcy' (k : ℕ) : (c k, c k • y k) ∈ Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall 0 1 :=
    ⟨mem_closedBall_zero_iff.2 (by linarith [hcy k, norm_nonneg (c k • y k)]),
      mem_closedBall_zero_iff.2 (by linarith [hcy k, norm_nonneg (c k)])⟩
  obtain ⟨⟨c₀, t⟩, -, j, hj, ht⟩ :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).tendsto_subseq hcy'
  have h1 : Tendsto (fun k => c (j k)) atTop (𝓝 c₀) := ht.fst_nhds
  have h2 : Tendsto (fun k => c (j k) • y (j k)) atTop (𝓝 t) := ht.snd_nhds
  have h0 := V.zero_mem_domain F hN
  have h3 := hx _ (hφ.comp (hχ.comp hj)) _ _ ((V.map γ hγ).symm ((V.frame F hN 0).symm t)) h1
    (tendsToVector_of_frame h0 (H'.comp hj) (fun k => he _) hγ (hl'.comp_strictMono hj) (by
      simpa [y] using h2))
  rw [LinearEquiv.symm_apply_eq, LinearEquiv.symm_apply_eq, map_smul, map_smul] at h3
  have hc₀ : c₀ ≠ 0 := by
    rintro rfl
    have h4 : ‖t‖ = 1 - ‖(0 : ℂ)‖ := tendsto_nhds_unique (h2.norm.congr fun k => hcy _)
      (tendsto_const_nhds.sub h1.norm)
    rw [h3, zero_smul, norm_zero, norm_zero, sub_zero] at h4
    exact one_ne_zero h4.symm
  refine ⟨fun k => χ (j k), hχ.comp hj, tendsToVector_of_frame h0 (H'.comp hj) (fun k => he _) hγ
    (hl'.comp_strictMono hj) ?_⟩
  have h5 := (h1.inv₀ hc₀).smul h2
  rw [h3, inv_smul_smul₀ hc₀] at h5
  refine h5.congr fun k => inv_smul_smul₀ (fun h => ?_) (y (j k))
  have h6 := hc (j k)
  rw [h, norm_zero] at h6
  exact (inv_pos.2 (by positivity : 0 < 1 + ‖y (j k)‖)).ne h6

/-- The value of a linear form in the coordinates of a model family. -/
theorem sum_dual_frame_map {F : CoverDiscs C} {hN : ∃ f P r, F.Normalises f P r}
    {a : Fin F.paramDim → ℂ} {e : Biholomorph C'.carrier (F.curveFamily hN a).carrier}
    (he : IsNodalIso C' (F.curveFamily hN a) e) (μ : Module.Dual ℂ (V.fibre C')) (x : V.fibre C') :
    ∑ i, V.dual.frame F hN a (V.dual.map e he μ) i * V.frame F hN a (V.map e he x) i = μ x := by
  classical
  have h := (μ ∘ₗ (V.map e he).symm.toLinearMap ∘ₗ
    (V.frame F hN a).symm.toLinearMap).pi_apply_eq_sum_univ (V.frame F hN a (V.map e he x))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, smul_eq_mul]
  congr 1
  exact congrArg (fun y => μ ((V.map e he).symm ((V.frame F hN a).symm y)))
    (funext fun j => by simp [Pi.single_apply, eq_comm])

/-- **Linear forms converge** when their values at converging vectors converge. -/
theorem tendsToVector_dual_iff (H : IsNearLimit C D h) {μ : ∀ k, Module.Dual ℂ (V.fibre (D k))}
    {μ₀ : Module.Dual ℂ (V.fibre C)} :
    V.dual.TendsToVector h μ μ₀ ↔ ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ (x : ∀ k, V.fibre (D (φ k))) x₀, V.TendsToVector (fun k => h (φ k)) x x₀ →
        Tendsto (fun k => μ (φ k) (x k)) atTop (𝓝 (μ₀ x₀)) := by
  refine ⟨fun hμ φ hφ x x₀ hx => tendsto_of_subseq_tendsto fun ns hns => ?_,
    fun hμ => tendsToVector_of_subseq fun φ hφ => ?_⟩
  · obtain ⟨ψ, hψ, hnψ⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨χ, E, F, hN, a, p, h', e, γ, hχ, rfl, H', he, hγ, hl, hl'⟩ :=
      ((H.comp hφ).comp hnψ).exists_model
    have h₁ := hμ E F hN 0 (V.dual.zero_mem_domain F hN) p h' H' _ (hφ.comp (hnψ.comp hχ)) e he γ
      hγ hl
    have h₂ := hx E F hN 0 (V.zero_mem_domain F hN) p h' H' _ (hnψ.comp hχ) e he γ hγ hl
    have h₃ := tendsto_finsetSum Finset.univ fun i _ =>
      ((tendsto_pi_nhds.1 h₁) i).mul ((tendsto_pi_nhds.1 h₂) i)
    rw [sum_dual_frame_map hγ] at h₃
    exact ⟨fun k => ψ (χ k), h₃.congr fun k => sum_dual_frame_map (he k) _ _⟩
  · obtain ⟨χ, E, F, hN, a, p, h', e, γ, hχ, rfl, H', he, hγ, hl, hl'⟩ := (H.comp hφ).exists_model
    refine ⟨χ, hχ, tendsToVector_of_frame (V := V.dual) (V.dual.zero_mem_domain F hN) H' he hγ hl'
      (tendsto_pi_nhds.2 fun i => ?_)⟩
    have h₁ := (tendsToVector_symm_frame (V.zero_mem_domain F hN) H' (tendsto_const_nhds
      (x := Pi.basisFun ℂ ι i))).map (e := fun k => biholSymm (e k)) (fun k => (he k).symm)
        (γ := biholSymm γ) hγ.symm hl'
    have h₂ {E' : StableNodalCurve g n} {b : Fin F.paramDim → ℂ}
        {e : Biholomorph E'.carrier (F.curveFamily hN b).carrier} (he : IsNodalIso _ _ e)
        (ν : Module.Dual ℂ (V.fibre E')) : ν (V.map (biholSymm e) he.symm ((V.frame F hN b).symm
          (Pi.basisFun ℂ ι i))) = V.dual.frame F hN b (V.dual.map e he ν) i :=
      congrArg ν ((LinearEquiv.eq_symm_apply _).2 (V.map_map_symm he _))
    exact h₂ hγ μ₀ ▸ (hμ _ (hφ.comp hχ) _ _ h₁).congr fun k => h₂ (he k) _

omit [Fintype ι] in
/-- **Families of vectors converge** when their members do. -/
theorem tendsToVector_pi_iff (H : IsNearLimit C D h) {κ : Type} [Finite κ] {ι : κ → Type}
    [∀ j, Fintype (ι j)] {w : ∀ j, ι j → ℕ} {V : ∀ j, CurveBundle g n (w j)}
    {x : ∀ k j, (V j).fibre (D k)} {x₀ : ∀ j, (V j).fibre C} :
    (CurveBundle.pi V).TendsToVector h x x₀ ↔
      ∀ j, (V j).TendsToVector h (fun k => x k j) (x₀ j) := by
  refine ⟨fun hx j => tendsToVector_of_subseq fun φ hφ => ?_,
    fun hx E F hN a ha p h' H' φ hφ e he γ hγ hl => tendsto_pi_nhds.2 fun i => ?_⟩
  · obtain ⟨χ, E, F, hN, a, p, h', e, γ, hχ, rfl, H', he, hγ, hl, hl'⟩ := (H.comp hφ).exists_model
    refine ⟨χ, hχ, tendsToVector_of_frame ((V j).zero_mem_domain F hN) H' he hγ hl' ?_⟩
    have h₁ := hx E F hN 0 ((CurveBundle.pi V).zero_mem_domain F hN) p h' H' _ (hφ.comp hχ) e he γ
      hγ hl
    exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.1 h₁ ⟨j, i⟩
  · exact tendsto_pi_nhds.1 (hx i.1 E F hN a (mem_iInter.1 ha i.1) p h' H' φ hφ e he γ hγ hl) i.2

end GromovWitten.CurveBundle
