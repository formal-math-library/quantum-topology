/-
Compactness of holomorphic discs with one pole whose residues tend to zero.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.Convergence
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Breaking
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleBounds
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleLimit
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleRow
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.UniformLimit

/-!
# Discs whose residues tend to zero

Discs with one pole, whose residues tend to zero, converge off a point to a disc without poles.
Near this point a row of the coordinates converges, so the limit satisfies there the closed
conditions that hold for the row at the poles, and two zeros of a function of the row that converge
to this point give a double zero.  If the degree falls along the limit by as much as along the
discs, then nothing else breaks off.

## Main definitions

* `SymplecticKhovanov.IsPoleLimit`: the limit of discs with one pole, and what is known about it.

## Main results

* `SymplecticKhovanov.HasPoleCoordinates.exists_isPoleLimit`: **the limit exists**.
* `SymplecticKhovanov.IsPoleLimit.row_mem`, `SymplecticKhovanov.IsPoleLimit.deriv_eq_zero`: the row
  at the place of the pole.
-/

open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis SeidelSmith
open FloerAnalysis.Orientation (IsTamedPath)
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace SeidelSmith

/-- Locally uniform convergence to a continuous map is continuous convergence. -/
theorem tendsto_of_tendstoLocallyUniformlyOn {X S W : Type*} [TopologicalSpace X]
    [TopologicalSpace S] [UniformSpace W] {e : X → W} (he : Topology.IsInducing e) {w : ℕ → S → X}
    {w₀ : S → X} {s : Set S} (hw₀ : ContinuousOn w₀ s)
    (h : TendstoLocallyUniformlyOn (fun n z => e (w n z)) (fun z => e (w₀ z)) atTop s) {z : S}
    (hz : z ∈ s) : Tendsto (fun y : ℕ × S => w y.1 y.2) (atTop ×ˢ 𝓝[s] z) (𝓝 (w₀ z)) :=
  he.tendsto_nhds_iff.2 (((he.continuous.tendsto _).comp ((hw₀ z hz).tendsto.comp
    tendsto_snd)).congr_uniformity (tendstoLocallyUniformlyOn_iff_forall_tendsto.1 h z hz))

/-- Locally uniform convergence to a continuous map depends on the topology of its values only. -/
theorem tendstoLocallyUniformlyOn_comp {X S W V : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [UniformSpace W] [UniformSpace V] {e : X → W} (he : Topology.IsInducing e) {ϱ : X → V}
    (hϱ : Continuous ϱ) {w : ℕ → S → X} {w₀ : S → X} {s : Set S} (hw₀ : ContinuousOn w₀ s)
    (h : TendstoLocallyUniformlyOn (fun n z => e (w n z)) (fun z => e (w₀ z)) atTop s) :
    TendstoLocallyUniformlyOn (fun n z => ϱ (w n z)) (fun z => ϱ (w₀ z)) atTop s :=
  tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun z hz =>
    (((hϱ.tendsto _).comp ((hw₀ z hz).tendsto.comp tendsto_snd)).prodMk_nhds ((hϱ.tendsto _).comp
      (tendsto_of_tendstoLocallyUniformlyOn he hw₀ h hz))).trans (nhds_le_uniformity _)

/-- **Strips that converge uniformly off a point**, and have the ends of the limit, converge as
discs. -/
theorem TendstoOff.of_tendstoUniformlyOn {X W : Type*} [TopologicalSpace X] [PseudoMetricSpace W]
    {e : X → W} (he : Topology.IsInducing e) {u : ℕ → C(closedBall (0 : ℂ) 1, X)}
    {v : C(closedBall (0 : ℂ) 1, X)} {t : ℝ × I}
    (hbot : ∀ᶠ n in atTop, u n StripPath.bottomPoint = v StripPath.bottomPoint)
    (htop : ∀ᶠ n in atTop, u n StripPath.topPoint = v StripPath.topPoint)
    (h : ∀ ρ > 0, TendstoUniformlyOn (fun n z => e (stripForm (u n) z)) (fun z => e (stripForm v z))
      atTop {z | z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧ ρ ≤ dist z ((t.2 : ℝ), t.1)}) :
    TendstoOff u v (StripPath.stripPoint t) := by
  intro K hK htK
  have := isCompact_iff_compactSpace.1 hK
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1
    (hK.isClosed.isOpen_compl.preimage StripPath.stripPoint.continuous) t htK
  refine (ContinuousMap.isInducing_postcomp (X := K) ⟨e, he.continuous⟩ he).tendsto_nhds_iff.2
    (ContinuousMap.tendsto_iff_tendstoUniformly.2 (Metric.tendstoUniformly_iff.2 fun ε hε => ?_))
  filter_upwards [hbot, htop, Metric.tendstoUniformlyOn_iff.1 (h ρ hρ) ε hε] with n h1 h2 h3 z
  have hval : ∀ z : closedBall (0 : ℂ) 1, z ∈ K → dist (e (v z)) (e (u n z)) < ε := by
    intro z hz
    obtain rfl | rfl | ⟨s, rfl⟩ := StripPath.eq_or_mem_range z
    · rwa [h1, dist_self]
    · rwa [h2, dist_self]
    · have h4 := h3 (s.2, s.1) ⟨⟨s.2.2, mem_univ _⟩, not_lt.1 fun h0 => hball (mem_ball.2 (by
        rw [Prod.dist_eq, max_comm]
        exact h0)) hz⟩
      rwa [← StripPath.stripArc_eq_stripForm, ← StripPath.stripArc_eq_stripForm] at h4
  exact hval z z.2

end SeidelSmith

namespace SymplecticKhovanov

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {F F' F₁ : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup F'] [NormedSpace ℂ F']
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Φ : X → F} {ℓ : F →L[ℂ] ℂ} {U : Set X}
  {f : X → ℂ} {Ψ : X → F'} {L : F →L[ℂ] F₁} {ϱ : X → F₁} {Q : Set ℂ} {Tα Tβ : Set X}
  {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
  {e : X → W}

/-- Holomorphic functions of a disc that converge off its centre to a function that is continuous
there converge at the centre, too. -/
theorem tendstoLocallyUniformlyOn_ball [CompleteSpace F₁] {g : ℕ → ℂ → F₁} {g₀ : ℂ → F₁} {c : ℂ}
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : ε < ρ) (hg : ∀ᶠ n in atTop, DifferentiableOn ℂ (g n) (ball c ρ))
    (h₀ : ContinuousAt g₀ c) (h : TendstoLocallyUniformlyOn g g₀ atTop (ball c ρ \ {c})) :
    TendstoLocallyUniformlyOn g g₀ atTop (ball c ε) := by
  obtain ⟨r, hr, hrρ⟩ := exists_between (max_lt hε hρ)
  have hr0 : 0 < r := (le_max_right _ _).trans_lt hr
  have hcl := closedBall_subset_ball (x := c) hrρ
  obtain ⟨g₁, hg₁, hlim⟩ := exists_tendstoUniformlyOn_closedBall hr0
    (hg.mono fun n hn => hn.diffContOnCl_ball hcl)
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_sphere c r)).1
      (h.mono fun z hz => ⟨hcl (sphere_subset_closedBall hz), ne_of_mem_sphere hz hr0.ne'⟩))
  have hne : ∀ z ∈ closedBall c r, z ≠ c → g₁ z = g₀ z := fun z hz hzc =>
    tendsto_nhds_unique (hlim.tendsto_at hz) (h.tendsto_at ⟨hcl hz, hzc⟩)
  have hc : g₁ c = g₀ c := by
    refine tendsto_nhds_unique (((hg₁.differentiableOn.differentiableAt
      (ball_mem_nhds c hr0)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
      (h₀.tendsto.mono_left nhdsWithin_le_nhds : Tendsto g₀ (𝓝[≠] c) _)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds c hr0), self_mem_nhdsWithin]
      with z hz hzc using hne z hz hzc
  refine ((hlim.tendstoLocallyUniformlyOn.mono ((ball_subset_ball
    ((le_max_left _ _).trans hr.le)).trans ball_subset_closedBall)).congr_right fun z hz => ?_)
  obtain rfl | hzc := eq_or_ne z c
  · exact hc
  · exact hne z ((ball_subset_ball ((le_max_left _ _).trans hr.le)).trans ball_subset_closedBall hz)
      hzc

/-- If holomorphic functions that converge have equal values at two points that converge to the
centre, then the derivative of the limit is zero there. -/
theorem deriv_eq_zero_of_tendsto {g : ℕ → ℂ → ℂ} {g₀ : ℂ → ℂ} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : ∀ᶠ n in atTop, DifferentiableOn ℂ (g n) (ball c ρ))
    (h : TendstoLocallyUniformlyOn g g₀ atTop (ball c ρ)) {a b : ℕ → ℂ}
    (ha : Tendsto a atTop (𝓝 c)) (hb : Tendsto b atTop (𝓝 c)) (hab : ∀ n, a n ≠ b n)
    (heq : ∀ᶠ n in atTop, g n (a n) = g n (b n)) : deriv g₀ c = 0 := by
  refine norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_)
  have hc : c ∈ ball c ρ := mem_ball_self hρ
  have h1 := tendsto_of_tendstoLocallyUniformlyOn .id
    ((h.differentiableOn hg isOpen_ball).deriv isOpen_ball).continuousOn (h.deriv hg isOpen_ball) hc
  rw [nhdsWithin_eq_nhds.2 (ball_mem_nhds c hρ)] at h1
  obtain ⟨P, hP, P', hP', hPP⟩ := eventually_prod_iff.1 (h1.eventually (ball_mem_nhds _ hε))
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hP' (ball_mem_nhds c hρ))
  obtain ⟨n, ⟨⟨hn, hneq⟩, hnP⟩, hna, hnb⟩ := (((hg.and heq).and hP).and
    ((ha.eventually (ball_mem_nhds c hη)).and (hb.eventually (ball_mem_nhds c hη)))).exists
  have h2 := (convex_ball c η).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => g n z - deriv g₀ c * z) (f' := fun z => deriv (g n) z - deriv g₀ c) (C := ε)
    (fun z hz => (((hn.differentiableAt (isOpen_ball.mem_nhds (hball hz).2)).hasDerivAt.sub
      ((hasDerivAt_id z).const_mul _)).congr_deriv (by simp)).hasDerivWithinAt)
    (fun z hz => (dist_eq_norm _ _).symm.trans_le (mem_ball.1 (hPP hnP (hball hz).1)).le) hna hnb
  rw [hneq, sub_sub_sub_cancel_left, ← mul_sub, norm_mul, norm_sub_rev] at h2
  exact le_of_mul_le_mul_right h2 (norm_pos_iff.2 (sub_ne_zero.2 (hab n).symm))

/-- Discs with one pole, changed near the pole, have values in one compact set without poles and
bounded energy, if the part where they are changed is large against the residue. -/
theorem HasPoleCoordinates.exists_isStripIn [FiniteDimensional ℂ F] [CompleteSpace F₁]
    (h : HasPoleCoordinates (d := d) Φ ℓ U f Ψ) (hϱ : IsPoleRow Φ U f L ϱ) (hQ : IsCompact Q)
    (hQs : ∀ a ∈ Q, a.re ∈ Ioo (0 : ℝ) 1) (hT : IsStraightPair (d := d) Tα Tβ)
    (T : IsStripTarget (E := Fin d → ℂ) Tβ Tα e) (hJ : IsTamedPath Tα Tβ J)
    (htame : ∀ K, IsCompact K → K ⊆ {x | x ∈ U → f x ≠ 0} →
      ∃ (e' : X → W') (θ : W' → W' →L[ℝ] ℝ) (g₀ g₁ : W' → ℝ), IsExactTaming Tβ Tα J e' θ g₀ g₁ K)
    (R : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K ⊆ {x | x ∈ U → f x ≠ 0}, ∃ (e' : X → W' × W) (θ : W' × W → W' × W →L[ℝ] ℝ)
      (gα gβ : W' × W → ℝ), IsExactPair Tα Tβ J e' θ gα gβ K ∧ ∃ A C : ℝ, 0 ≤ C ∧
      ∀ a ∈ Q, ∀ r x y u, IsDiscBetween Tα Tβ J x y u → IsPoleDisc J Φ U f R ρ a r u → ∀ δ > 0,
        C * ‖r‖ ≤ δ → ∃ v,
          EqOn v (stripForm u) (closedBall (Complex.equivRealProdCLM a) (2 * δ))ᶜ ∧
          IsStripIn Tα Tβ K J e' A (closedBall (Complex.equivRealProdCLM a) (2 * δ))ᶜ v := by
  have : ProperSpace F := FiniteDimensional.proper ℂ F
  obtain ⟨C, R', hC, hval⟩ := h.exists_norm_le (J := J) hϱ hQ hQs R hρ
  set K := {x | x ∈ U → f x ≠ 0} ∩ Φ ⁻¹' closedBall 0 R' with hK
  obtain ⟨e', θ, g₀, g₁, ht⟩ :=
    htame K (h.outer.isCompact_preimage _ (isCompact_closedBall _ _)) inter_subset_left
  have hex := ht.isExactPair hT hJ T
  obtain ⟨A, -, hA⟩ := hex.exists_energy_le hJ.1
  refine ⟨K, inter_subset_left, _, _, _, _, hex, A, C, hC, fun a ha r x y u hxy hu δ hδ hr => ?_⟩
  set b := Complex.equivRealProdCLM a with hb
  have hsol := isStripSolution_stripForm hJ.1.1 hxy.isWhitneyDisk hxy.isHolomorphicDisk
    (hT.smooth_disc hJ hxy.left_mem hxy.right_mem hxy.isWhitneyDisk hxy.isHolomorphicDisk).1
  have hvK : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ (closedBall b δ)ᶜ, stripForm u z ∈ K := fun z hz => by
    obtain ⟨z, rfl⟩ := Complex.equivRealProdCLM.surjective z
    have h1 : δ < dist z a := (not_le.1 fun h0 => hz.2 (mem_closedBall.2 h0)).trans_le
      (dist_equivRealProd_le z a).1
    have hza : z ≠ a := dist_pos.1 (hδ.trans h1)
    exact ⟨hu.ne_zero hz.1.1 hza, mem_closedBall_zero_iff.2
      (hval a ha r u hu z hz.1.1 hza (hr.trans h1.le))⟩
  have hsol' := hsol.mono isClosed_closedBall.isOpen_compl (subset_univ (closedBall b δ)ᶜ)
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  refine SeidelSmith.exists_isStripIn isClosed_closedBall.isOpen_compl (measure_mono_null ?_
    (Measure.addHaar_sphere volume b (2 * δ))) (compl_subset_compl.2
      (closedBall_subset_closedBall (by linarith))) hsol' hvK (z₀ := (0, b.2 + 2 * δ)) ⟨by simp, ?_⟩
    ((lintegral_mono_set (inter_subset_inter_right _ (compl_subset_compl.2
      ball_subset_closedBall))).trans (hA δ hδ b _ hsol' fun z hz hzb => hvK z ⟨hz, hzb⟩))
  · rw [frontier_compl]
    exact frontier_closedBall_subset_sphere
  · intro h0
    have h1 := (le_max_right _ _).trans (mem_closedBall.1 h0)
    simp [abs_of_pos hδ] at h1
    linarith

/-- **A limit of discs with one pole whose residues tend to zero.**  The discs `u n` from `x` to `y`
converge to the disc `v` from `p` to `q`, with values in the part `M` without poles, off the place
`t` to which their poles converge, and the row `ϱ` converges there, too.  The degree falls along `v`
by no more than along the discs, and if it falls by as much, nothing else breaks off.  If the times
`τ n` do not converge, the translates of the discs by them converge to one more disc. -/
structure IsPoleLimit (Tα Tβ : Set X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (M : Set X)
    (ϱ : X → F₁) (e : X → W) (deg : X → ℤ) (x y : X) (u : ℕ → C(closedBall (0 : ℂ) 1, X))
    (τ : ℕ → ℝ) (p q : X) (v : C(closedBall (0 : ℂ) 1, X)) (t : ℝ × I) : Prop where
  isDiscBetween : IsDiscBetween Tα Tβ J p q v
  mem : ∀ z, v z ∈ M
  exists_pole : ∃ a : ℕ → ℂ, Tendsto a atTop (𝓝 (StripPath.stripPair t)) ∧
    ∀ n, stripForm (u n) (Complex.equivRealProdCLM (a n)) ∉ M
  tendsto : ∀ b ∈ HeegaardFloer.strip, b ≠ ((t.2 : ℝ), t.1) →
    Tendsto (fun a : ℕ × (ℝ × ℝ) => stripForm (u a.1) a.2) (atTop ×ˢ 𝓝[HeegaardFloer.strip] b)
      (𝓝 (stripForm v b))
  exists_ball : ∃ ε > 0, (∀ᶠ n in atTop, DifferentiableOn ℂ (planeForm ϱ (stripForm (u n)))
      (ball (StripPath.stripPair t) ε)) ∧ TendstoLocallyUniformlyOn
        (fun n => planeForm ϱ (stripForm (u n))) (planeForm ϱ (stripForm v)) atTop
          (ball (StripPath.stripPair t) ε)
  degree_le : deg p - deg q ≤ deg x - deg y
  tendstoOff : deg x - deg y ≤ deg p - deg q →
    p = x ∧ q = y ∧ TendstoOff u v (StripPath.stripPoint t)
  exists_translate : (∃ s, Tendsto τ atTop (𝓝 s)) ∨ Tendsto (fun n => |τ n|) atTop atTop ∧
    ∃ p' q' v', IsDiscBetween Tα Tβ J p' q' v' ∧ (∀ z, v' z ∈ M) ∧
      deg p - deg q + (deg p' - deg q') ≤ deg x - deg y ∧
        TendstoOnParts e (fun n => translate (τ n) (u n)) v'

namespace IsPoleLimit

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [NormedSpace ℝ W]

variable {M : Set X} {deg : X → ℤ} {x y p q : X} {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {τ : ℕ → ℝ}
  {v : C(closedBall (0 : ℂ) 1, X)} {t : ℝ × I}
  (h : IsPoleLimit Tα Tβ J M ϱ e deg x y u τ p q v t)

include h

/-- Closed conditions on the values hold for the limit. -/
theorem forall_mem {D : Set ((ℝ × ℝ) × X)} (hD : IsClosed D)
    (hu : ∀ n, ∀ z ∈ HeegaardFloer.strip, (z, stripForm (u n) z) ∈ D) :
    ∀ z ∈ HeegaardFloer.strip, (z, stripForm v z) ∈ D :=
  mem_of_forall_notMem v hD (finite_singleton ((t.2 : ℝ), t.1)) fun z hz => by
    have h1 := (h.tendsto z hz.1 hz.2).comp (tendsto_id.prodMk
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds (x := z), Eventually.of_forall fun _ => hz.1⟩))
    exact hD.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds h1)
      (Eventually.of_forall fun n => hu n z hz.1)

/-- The values of the row converge near the place of the pole. -/
theorem tendsto_row [CompleteSpace F₁] {b : ℕ → ℂ}
    (hb : Tendsto b atTop (𝓝 (StripPath.stripPair t))) :
    Tendsto (fun n => planeForm ϱ (stripForm (u n)) (b n)) atTop
      (𝓝 (planeForm ϱ (stripForm v) (StripPath.stripPair t))) := by
  obtain ⟨ε, hε, hd, hlim⟩ := h.exists_ball
  have hnhds := ball_mem_nhds (StripPath.stripPair t) hε
  refine tendsto_comp_of_locally_uniform_limit ((hlim.differentiableOn hd
    isOpen_ball).differentiableAt hnhds).continuousAt hb fun s hs => ?_
  obtain ⟨U, hU, hUs⟩ := hlim s hs _ (mem_ball_self hε)
  exact ⟨U, nhdsWithin_eq_nhds.2 hnhds ▸ hU, hUs⟩

/-- At the place of the pole the limit satisfies the closed conditions on the row at the poles. -/
theorem row_mem [CompleteSpace F₁] {Z : Set F₁} (hZ : IsClosed Z) (hϱ : ∀ x ∉ M, ϱ x ∈ Z) :
    planeForm ϱ (stripForm v) (StripPath.stripPair t) ∈ Z := by
  obtain ⟨a, ha, haM⟩ := h.exists_pole
  exact hZ.mem_of_tendsto (h.tendsto_row ha) (Eventually.of_forall fun n => hϱ _ (haM n))

/-- **A function of the row** that has the same value at two points near the pole has the derivative
zero along the limit. -/
theorem deriv_eq_zero [CompleteSpace F₁] {E : F₁ → ℂ} (hE : Differentiable ℂ E) {a b : ℕ → ℂ}
    (ha : Tendsto a atTop (𝓝 (StripPath.stripPair t)))
    (hb : Tendsto b atTop (𝓝 (StripPath.stripPair t))) (hab : ∀ n, a n ≠ b n)
    (heq : ∀ᶠ n in atTop, planeForm (E ∘ ϱ) (stripForm (u n)) (a n) =
      planeForm (E ∘ ϱ) (stripForm (u n)) (b n)) :
    deriv (planeForm (E ∘ ϱ) (stripForm v)) (StripPath.stripPair t) = 0 := by
  obtain ⟨ε, hε, hd, hlim⟩ := h.exists_ball
  refine deriv_eq_zero_of_tendsto hε (hd.mono fun n hn => hE.comp_differentiableOn hn) ?_ ha hb hab
    heq
  exact tendstoLocallyUniformlyOn_comp .id hE.continuous
    (hlim.differentiableOn hd isOpen_ball).continuousOn hlim

end IsPoleLimit

/-- **Compactness as the residue tends to zero.** -/
theorem HasPoleCoordinates.exists_isPoleLimit [FiniteDimensional ℂ F] [CompleteSpace F₁]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ W']
    (h : HasPoleCoordinates (d := d) Φ ℓ U f Ψ) (hϱ : IsPoleRow Φ U f L ϱ) (hQ : IsCompact Q)
    (hQs : ∀ a ∈ Q, a.re ∈ Ioo (0 : ℝ) 1) (hT : IsStraightPair (d := d) Tα Tβ)
    (T : IsStripTarget (E := Fin d → ℂ) Tβ Tα e) (hJ : IsTamedPath Tα Tβ J)
    (htame : ∀ K, IsCompact K → K ⊆ {x | x ∈ U → f x ≠ 0} →
      ∃ (e' : X → W') (θ : W' → W' →L[ℝ] ℝ) (g₀ g₁ : W' → ℝ), IsExactTaming Tβ Tα J e' θ g₀ g₁ K)
    (R : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {deg : X → ℤ}
    (hdeg : ∀ x y v, IsDiscBetween Tα Tβ J x y v → (∀ z, v z ∈ U → f (v z) ≠ 0) →
      (∃ z z', v z ≠ v z') → deg y < deg x) {x y : X}
    {a r : ℕ → ℂ} {u : ℕ → C(closedBall (0 : ℂ) 1, X)} (ha : ∀ n, a n ∈ Q)
    (hr : Tendsto r atTop (𝓝 0)) (hu : ∀ n, IsDiscBetween Tα Tβ J x y (u n))
    (hp : ∀ n, IsPoleDisc J Φ U f R ρ (a n) (r n) (u n)) (τ : ℕ → ℝ) :
    ∃ (φ : ℕ → ℕ) (p q : X) (v : C(closedBall (0 : ℂ) 1, X)) (t : ℝ × I), StrictMono φ ∧
      StripPath.stripPair t ∈ Q ∧ IsPoleLimit Tα Tβ J {x | x ∈ U → f x ≠ 0} ϱ e deg x y (u ∘ φ)
        (τ ∘ φ) p q v t := by
  obtain ⟨K, hKM, e', θ, gα, gβ, hex, A, C, hC, hstrip⟩ :=
    h.exists_isStripIn hϱ hQ hQs hT T hJ htame R hρ
  obtain ⟨c, hc, φ₀, hφ₀, hac⟩ := hQ.tendsto_subseq ha
  set δ : ℕ → ℝ := fun n => C * ‖r (φ₀ n)‖ + 1 / (n + 1) with hδdef
  have hδ : ∀ n, 0 < δ n := fun n => by positivity
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    simpa [hδdef] using ((hr.comp hφ₀.tendsto_atTop).norm.const_mul C).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose v hvu hv using fun n => hstrip _ (ha (φ₀ n)) _ _ _ _ (hu (φ₀ n)) (hp (φ₀ n)) (δ n) (hδ n)
    (le_add_of_nonneg_right (by positivity))
  set b₀ := Complex.equivRealProdCLM c with hb₀
  have hb : Tendsto (fun n => Complex.equivRealProdCLM (a (φ₀ n))) atTop (𝓝 b₀) :=
    (Complex.equivRealProdCLM.continuous.tendsto c).comp hac
  have hoff : ∀ ρ > 0, ∀ᶠ n in atTop, {z | ∀ p ∈ ({b₀} : Set (ℝ × ℝ)), ρ < dist z p} ⊆
      (closedBall (Complex.equivRealProdCLM (a (φ₀ n))) (2 * δ n))ᶜ := fun ρ hρ => by
    filter_upwards [Metric.tendsto_nhds.1 hb (ρ / 2) (half_pos hρ),
      hδ0.eventually_lt_const (by positivity : 0 < ρ / 4)] with n h1 h2 z hz h3
    linarith [dist_triangle z (Complex.equivRealProdCLM (a (φ₀ n))) b₀, hz b₀ rfl,
      mem_closedBall.1 h3]
  have he := hex.isClosedEmbedding
  have hfar : ∀ n, ∃ M : ℝ, ∀ z : ℝ × ℝ, M ≤ |z.2| → v n z = stripForm (u (φ₀ n)) z := fun n =>
    ⟨|(a (φ₀ n)).im| + 2 * δ n + 1, fun z hz => hvu n fun h0 => by
      have h1 := (le_max_right _ _).trans (mem_closedBall.1 h0)
      have h2 := abs_sub_abs_le_abs_sub z.2 (a (φ₀ n)).im
      have h3 : |z.2 - (a (φ₀ n)).im| ≤ 2 * δ n := h1
      linarith⟩
  have hbot : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
      dist (e' (v n z)) (e' x) < ε := fun n ε hε => by
    obtain ⟨M, hM⟩ := hfar n
    obtain ⟨S, hS⟩ := StripDisc.exists_mapsTo_halfStrip_bot (hu (φ₀ n)).isWhitneyDisk
      ((he.continuous.tendsto x) (ball_mem_nhds (e' x) hε))
    refine ⟨max M S, fun z hz => ?_⟩
    have h1 : max M S ≤ -z.2 := le_neg.1 hz.2
    rw [hM z ((le_max_left _ _).trans (h1.trans (neg_le_abs _)))]
    simpa using hS (x := (z.1, -z.2)) ⟨hz.1, mem_Ici.2 ((le_max_right _ _).trans h1)⟩
  have htop : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
      dist (e' (v n z)) (e' y) < ε := fun n ε hε => by
    obtain ⟨M, hM⟩ := hfar n
    obtain ⟨S, hS⟩ := StripDisc.exists_mapsTo_halfStrip_top (hu (φ₀ n)).isWhitneyDisk
      ((he.continuous.tendsto y) (ball_mem_nhds (e' y) hε))
    refine ⟨max M S, fun z hz => ?_⟩
    have h1 : max M S ≤ z.2 := hz.2
    rw [hM z ((le_max_left _ _).trans (h1.trans (le_abs_self _)))]
    exact hS (x := z) ⟨hz.1, mem_Ici.2 ((le_max_right _ _).trans h1)⟩
  have hfin := finite_singleton b₀
  have hbS : ({b₀} : Set (ℝ × ℝ)) ⊆ Icc (0 : ℝ) 1 ×ˢ univ :=
    singleton_subset_iff.2 ⟨Ioo_subset_Icc_self (hQs c hc), mem_univ _⟩
  have hdegK : ∀ x y v, IsDiscBetween Tα Tβ J x y v → (∀ z, v z ∈ K) → (∃ z z', v z ≠ v z') →
      deg y < deg x := fun x y v hv hvK => hdeg x y v hv fun z => hKM (hvK z)
  obtain ⟨ψ, p, q, p', q', w, w', Z, hψ, hZ, hw, hwK, hw', hwK', hle, hle', hval, -, hval'⟩ :=
    hex.exists_outer_limit (J' := fun _ => J) (fun _ => hJ) tendsto_const_nhds hfin hbS hdegK hoff
      hv (x := fun _ => x) (y := fun _ => y) (fun n => (hu 0).left_mem) (fun n => (hu 0).right_mem)
      hbot htop (τ ∘ φ₀)
  set t : ℝ × I := (c.im, ⟨c.re, Ioo_subset_Icc_self (hQs c hc)⟩) with ht
  have htc : StripPath.stripPair t = c := Complex.re_add_im c
  have hac' : Tendsto (a ∘ φ₀ ∘ ψ) atTop (𝓝 c) := hac.comp hψ.tendsto_atTop
  have hvalu : TendstoLocallyUniformlyOn (fun n z => e' (stripForm (u (φ₀ (ψ n))) z))
      (fun z => e' (stripForm w z)) atTop (Icc (0 : ℝ) 1 ×ˢ univ \ {b₀}) := by
    refine tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun z hz =>
      (tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hval z hz).congr' ?_
    have hd : dist z b₀ / 2 < dist z b₀ := half_lt_self (dist_pos.2 hz.2)
    filter_upwards [(hψ.tendsto_atTop.eventually (hoff _ (half_pos (dist_pos.2 hz.2)))).prod_inl
      (𝓝[Icc (0 : ℝ) 1 ×ˢ univ \ {b₀}] z), (((continuous_id.dist continuous_const).tendsto
        z).eventually_const_lt hd |>.filter_mono nhdsWithin_le_nhds).prod_inr atTop] with y h1 h2
    rw [hvu _ (h1 fun p hp => by rwa [mem_singleton_iff.1 hp])]
  refine ⟨φ₀ ∘ ψ, p, q, w, t, hφ₀.comp hψ, htc ▸ hc, hw, fun z => hKM (hwK z),
    ⟨_, htc ▸ hac', fun n h0 => ?_⟩, fun b hb hbt => ?_, ?_, hle 0, fun hdeg' => ?_, ?_⟩
  · have h1 := (hp (φ₀ (ψ n))).hasResidue
    obtain ⟨h2, h3⟩ := (h1.eq_zero_iff _ (Ioo_subset_Icc_self h1.re_mem)).2 rfl
    exact h0 h2 h3
  · have hbt' : b ≠ b₀ := hbt
    have h1 := tendsto_of_tendstoLocallyUniformlyOn he.isInducing
      ((StripDisc.continuousOn_stripForm w).mono sdiff_subset) hvalu ⟨hb, hbt'⟩
    rwa [hbt'.nhdsWithin_sdiff_singleton] at h1
  · obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.preimage Complex.continuous_re) c
      (hQs c hc)
    set ρ₁ := min ρ (ρ₀ / 2) with hρ₁
    have h0 : 0 < ρ₁ := lt_min hρ (half_pos hρ₀)
    have hsub : ball c (ρ₁ / 2) ⊆ Complex.re ⁻¹' Ioo 0 1 :=
      (ball_subset_ball (by linarith [min_le_right ρ (ρ₀ / 2)])).trans hball
    have hd : ∀ᶠ n in atTop, DifferentiableOn ℂ (planeForm ϱ (stripForm (u (φ₀ (ψ n)))))
        (ball c (ρ₁ / 2)) := by
      filter_upwards [hac'.eventually (ball_mem_nhds c (half_pos h0))] with n hn
      have hn' : dist (a (φ₀ (ψ n))) c < ρ₁ / 2 := hn
      refine ((hp (φ₀ (ψ n))).differentiableOn_row h hϱ h0 (min_le_left _ _) fun z hz =>
        hball ?_).mono fun z hz => ?_
      · rw [mem_ball] at hz ⊢
        linarith [dist_triangle z (a (φ₀ (ψ n))) c, min_le_right ρ (ρ₀ / 2)]
      · rw [mem_ball]
        linarith [dist_triangle_right z (a (φ₀ (ψ n))) c, mem_ball.1 hz]
    rw [htc]
    refine ⟨ρ₁ / 4, by positivity, hd.mono fun n hn => hn.mono (ball_subset_ball (by linarith)),
      tendstoLocallyUniformlyOn_ball (half_pos h0) (by linarith) hd (hϱ.continuous.continuousAt.comp
        (continuousAt_stripForm w (hQs c hc))) ?_⟩
    exact (tendstoLocallyUniformlyOn_comp he.isInducing hϱ.continuous
      ((StripDisc.continuousOn_stripForm w).mono sdiff_subset) hvalu).comp _ (fun z hz =>
        ⟨⟨Ioo_subset_Icc_self (hsub hz.1), mem_univ _⟩, fun h1 => hz.2
          (Complex.equivRealProdCLM.injective h1)⟩)
      Complex.equivRealProdCLM.continuous.continuousOn
  · -- nothing breaks off
    obtain ⟨hends, hunif⟩ := hex.tendstoUniformlyOn_of_degree_le (J' := fun _ => J) (fun _ => hJ)
      tendsto_const_nhds hfin hbS hdegK (fun ρ hρ => hψ.tendsto_atTop.eventually (hoff ρ hρ))
      (fun n => hv (ψ n)) (x := fun _ => x) (y := fun _ => y) (fun n => (hu 0).left_mem)
      (fun n => (hu 0).right_mem) (fun n => hbot (ψ n)) (fun n => htop (ψ n)) hw hval
      fun _ => hdeg'
    obtain ⟨-, rfl, rfl⟩ := hends.exists
    refine ⟨rfl, rfl, .of_tendstoUniformlyOn he.isInducing (Eventually.of_forall fun n =>
        ((hu _).isWhitneyDisk.1 StripPath.bottomPoint rfl).trans
          (hw.isWhitneyDisk.1 StripPath.bottomPoint rfl).symm) (Eventually.of_forall fun n =>
        ((hu _).isWhitneyDisk.2.1 StripPath.topPoint rfl).trans
          (hw.isWhitneyDisk.2.1 StripPath.topPoint rfl).symm) fun ρ hρ => ?_⟩
    refine ((hunif ρ hρ).mono fun z hz => ⟨hz.1, fun b hb => ?_⟩).congr ?_
    · rw [mem_singleton_iff.1 hb]
      exact hz.2
    · filter_upwards [hψ.tendsto_atTop.eventually (hoff _ (half_pos hρ))] with n hn z hz
      refine congrArg e' (hvu _ (hn fun b hb => ?_))
      rw [mem_singleton_iff.1 hb]
      exact (half_lt_self hρ).trans_le hz.2
  · -- the translates
    obtain ⟨hτ, rfl⟩ | ⟨s, hs, -⟩ := id hZ
    · refine .inr ⟨hτ, p', q', w', hw', fun z => hKM (hwK' z), hle' hτ 0, fun R ε hε => ?_⟩
      have hbox : stripBox (-R) R ⊆ (Icc (0 : ℝ) 1 ×ˢ univ) \ ∅ := fun z hz =>
        ⟨⟨hz.1, mem_univ _⟩, notMem_empty _⟩
      filter_upwards [Metric.tendstoUniformlyOn_iff.1
        ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
          (isCompact_Icc.prod isCompact_Icc)).1 ((tendstoLocallyUniformlyOn_comp he.isInducing
            T.isClosedEmbedding.continuous ((StripDisc.continuousOn_stripForm w').mono sdiff_subset)
              hval').mono hbox)) ε hε, hψ.tendsto_atTop.eventually (hoff 1 one_pos),
        hτ.eventually_gt_atTop (|c.im| + R + 1)] with n h1 h2 h3 z hz
      have h4 := h1 z hz
      rw [dist_comm, hvu _ (h2 fun b hb => ?_)] at h4
      · rwa [Continuation.stripForm_translate _ _ (hbox hz).1]
      · rw [mem_singleton_iff.1 hb]
        refine lt_of_lt_of_le ?_ (le_max_right _ _)
        have h5 := abs_le.2 hz.2
        have h6 : |τ (φ₀ (ψ n))| ≤ |z.2 + τ (φ₀ (ψ n)) - c.im| + |z.2| + |c.im| := by
          have := abs_add_three (z.2 + τ (φ₀ (ψ n)) - c.im) (-z.2) c.im
          rw [abs_neg] at this
          exact (by ring_nf : |τ (φ₀ (ψ n))| = _).trans_le this
        have h7 : |c.im| + R + 1 < |τ (φ₀ (ψ n))| := h3
        change 1 < |z.2 + τ (φ₀ (ψ n)) - c.im|
        linarith
    · exact .inl ⟨s, hs⟩

end SymplecticKhovanov
