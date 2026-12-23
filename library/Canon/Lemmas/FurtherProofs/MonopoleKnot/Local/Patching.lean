/-
Local limits of pairs after gauge transformations are limits on the whole manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.CirclePatching
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.GaugeLimits

/-!
# Patching gauge transformations

If pairs of a one-form and a spinor converge near every point after gauge transformations defined
there, a subsequence converges on the whole manifold after gauge transformations of the whole
manifold.

## Main result

* `FurtherProofs.MonopoleKnot.exists_gauge_convergesSmoothly`: the gauge transformations.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Filter SmoothConvergence GaugePatching

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {k : T.Index} {c : M} {z : E}

/-- The form of a pair in the chart at `c`, computed in a gauge, times the imaginary unit. -/
private def chartForm (S : SpincBundle T) (k : T.Index) (c : M) (w : M → PairSpace) (z : E) :
    E →L[ℝ] ℂ :=
  ∑ i, ((ContinuousLinearMap.proj i).comp (T.coframe k c z)).smulRight
    (((S.pairs.read k w ((extChartAt I c).symm z)).fst i : ℂ) * Complex.I)

private theorem tendstoNear_chartForm {ι : Type*} {l : Filter ι} {w : ι → M → PairSpace}
    {v : M → PairSpace} (hz : z ∈ T.chartDomain k c)
    (h : S.pairs.TendstoSmoothlyAt l w v ((extChartAt I c).symm z)) :
    TendstoNear l (fun n => chartForm S k c (w n)) (chartForm S k c v) z := by
  let Ψ : (E →L[ℝ] Fin 4 → ℝ) × PairSpace → E →L[ℝ] ℂ := fun p =>
    ∑ i, ((ContinuousLinearMap.proj i).comp p.1).smulRight ((p.2.fst i : ℂ) * Complex.I)
  have hΨ : ContDiff ℝ ∞ Ψ := by
    refine ContDiff.sum fun i _ => ((ContinuousLinearMap.smulRightL ℝ E ℂ).contDiff.comp
      (contDiff_const.clm_comp contDiff_fst)).clm_apply (ContDiff.mul ?_ contDiff_const)
    exact (Complex.ofRealCLM.comp ((PiLp.proj 2 (fun _ : Fin 4 => ℝ) i : _ →L[ℝ] ℝ).comp
      (WithLp.fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]))).contDiff.comp contDiff_snd
  have h1 := TendstoNearM.chart hz.1 ((MetricBundle.tendstoSmoothlyAt_iff hz.2).1 h)
  have h2 : TendstoNear l (fun _ => T.coframe k c) (T.coframe k c) z :=
    tendstoNear_const (T.isOpen_chartDomain k c) hz (T.contDiffOn_coframe k c)
  exact (h2.prodMk h1).comp isOpen_univ hΨ.contDiffOn (mem_univ _)

private theorem fderiv_div {g g' : M → ℂ} (hz : z ∈ T.chartDomain k c)
    (hg : ∀ᶠ y in 𝓝 ((extChartAt I c).symm z), ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g y ∧ ‖g y‖ = 1)
    (hg' : ∀ᶠ y in 𝓝 ((extChartAt I c).symm z), ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g' y ∧ ‖g' y‖ = 1)
    (u : M → PairSpace) : fderiv ℝ ((fun y => g y / g' y) ∘ (extChartAt I c).symm) z =
      transitionRhs (g ((extChartAt I c).symm z) / g' ((extChartAt I c).symm z),
        chartForm S k c (gauge T g u) z, chartForm S k c (gauge T g' u) z) := by
  set y := (extChartAt I c).symm z
  set t : M → ℂ := fun y => g y / g' y
  have h0 : ∀ᶠ y in 𝓝 y, g' y ≠ 0 :=
    hg'.mono fun y hy => norm_ne_zero_iff.1 (hy.2.trans_ne one_ne_zero)
  have ht : MDifferentiableAt I 𝓘(ℝ, ℂ) t y := (contMDiffAt_div hg.self_of_nhds.1
    hg'.self_of_nhds.1 h0.self_of_nhds).mdifferentiableAt (by simp)
  have ht1 : ∀ᶠ y in 𝓝 y, ‖t y‖ = 1 := by
    filter_upwards [hg, hg'] with y hy hy'
    rw [norm_div, hy.2, hy'.2, div_one]
  have h1 : gaugeForm T g y = gaugeForm T t y + gaugeForm T g' y := by
    rw [← gaugeForm_mul ht (hg'.self_of_nhds.1.mdifferentiableAt (by simp))
      (norm_ne_zero_iff.1 (ht1.self_of_nhds.trans_ne one_ne_zero)) h0.self_of_nhds]
    exact gaugeForm_congr (h0.mono fun y hy => (div_mul_cancel₀ _ hy).symm)
  have h2 (i : Fin 4) : frameDeriv (T.gauge k) i t y =
      (((S.pairs.read k (gauge T g' u) y).fst i - (S.pairs.read k (gauge T g u) y).fst i : ℝ) : ℂ) *
        (Complex.I * t y) := by
    have h3 : frameDeriv (T.gauge k) i t y = ∑ j, T.turn k y i j • frameDeriv T.frame j t y :=
      (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => map_smul _ _ _)
    have h4 (g : M → ℂ) : (S.pairs.read k (gauge T g u) y).fst i =
        ∑ j, T.turn k y i j • ((u y).fst j - gaugeForm T g y j) := rfl
    rw [h3, h4, h4, ← Finset.sum_sub_distrib, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [frameDeriv_eq_gaugeForm_smul ht ht1, h1, PiLp.add_apply, Complex.real_smul,
      Complex.real_smul, smul_eq_mul, smul_eq_mul]
    push_cast
    ring
  refine (T.fderiv_eq_sum_coframe hz ht).trans (ContinuousLinearMap.ext fun v => ?_)
  rw [transitionRhs_apply]
  simp only [chartForm, sum_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply, h2, show (extChartAt I c).symm z = y from rfl,
    show g y / g' y = t y from rfl, Complex.real_smul, Complex.real_smul, Complex.real_smul,
    Complex.ofReal_sub]
  ring

/-- The subsequence `φ` of the pairs `u` converges on `s` after gauge transformations there. -/
private def HasLimit (S : SpincBundle T) (u : ℕ → M → PairSpace) (s : Set M) (φ : ℕ → ℕ) : Prop :=
  ∃ (g : ℕ → M → ℂ) (v : M → PairSpace), ∀ y ∈ s,
    (∀ n, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (g n) y ∧ ‖g n y‖ = 1) ∧
      S.pairs.TendstoSmoothlyAt atTop (fun n => gauge T (g n) (u (φ n))) v y

omit [I.Boundaryless] in
private theorem HasLimit.comp {u : ℕ → M → PairSpace} {s : Set M} {φ φ' σ : ℕ → ℕ}
    (h : HasLimit S u s φ) (hσ : Tendsto σ atTop atTop) (hφ : φ' =ᶠ[atTop] φ ∘ σ) :
    HasLimit S u s φ' := by
  obtain ⟨g, v, h⟩ := h
  exact ⟨fun n => g (σ n), v, fun y hy => ⟨fun n => (h y hy).1 _, (h y hy).2.comp_tendsto hσ
    (hφ.mono fun n hn => by rw [hn]; rfl)⟩⟩

omit [I.Boundaryless] in
/-- One subsequence converges near every point after gauge transformations there. -/
private theorem exists_subseq_hasLimit [SecondCountableTopology M] {u : ℕ → M → PairSpace}
    (h : ∀ x, ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (s : Set M) (ψ : ℕ → ℕ), IsOpen s ∧ x ∈ s ∧
      StrictMono ψ ∧ HasLimit S u s (φ ∘ ψ)) :
    ∃ (φ : ℕ → ℕ) (b : ℕ → Set M), StrictMono φ ∧ (∀ i, IsOpen (b i)) ∧
      ∀ x, ∃ i, x ∈ b i ∧ HasLimit S u (b i) φ := by
  obtain ⟨b, hb⟩ := ((TopologicalSpace.countable_countableBasis M).insert ∅).exists_eq_range
    (insert_nonempty _ _)
  have hbo (i : ℕ) : IsOpen (b i) := by
    have h1 : b i ∈ insert ∅ (TopologicalSpace.countableBasis M) := hb ▸ mem_range_self i
    rcases h1 with h1 | h1
    · exact h1 ▸ isOpen_empty
    · exact TopologicalSpace.isOpen_of_mem_countableBasis h1
  obtain ⟨φ, hφ, hP⟩ := exists_diagonal_subseq (P := fun i φ => HasLimit S u (b i) φ ∨
    ∀ σ, Tendsto σ atTop atTop → ¬HasLimit S u (b i) (φ ∘ σ)) (fun i φ _ => by
      by_cases hex : ∃ σ, Tendsto σ atTop atTop ∧ HasLimit S u (b i) (φ ∘ σ)
      · obtain ⟨σ, hσ, hl⟩ := hex
        obtain ⟨τ, hτ, hστ⟩ := strictMono_subseq_of_tendsto_atTop hσ
        exact ⟨σ ∘ τ, hστ, Or.inl (hl.comp hτ.tendsto_atTop EventuallyEq.rfl)⟩
      · exact ⟨id, strictMono_id, Or.inr fun σ hσ hl => hex ⟨σ, hσ, hl⟩⟩)
    (fun i φ φ' σ hP hσ he => hP.imp (fun hl => hl.comp hσ he) fun hn σ' hσ' hl =>
      hn (σ ∘ σ') (hσ.comp hσ') (hl.comp tendsto_id (he.comp_tendsto hσ').symm))
  refine ⟨φ, b, hφ, hbo, fun x => ?_⟩
  obtain ⟨s, ψ, hs, hx, hψ, g, v, hl⟩ := h x φ hφ
  obtain ⟨t, ht, hxt, hts⟩ :=
    (TopologicalSpace.isBasis_countableBasis M).exists_subset_of_mem_open hx hs
  obtain ⟨i, rfl⟩ : t ∈ range b := hb ▸ mem_insert_of_mem _ ht
  exact ⟨i, hxt, (hP i).resolve_right fun hn =>
    hn ψ hψ.tendsto_atTop ⟨g, v, fun y hy => hl y (hts hy)⟩⟩

/-- **Local limits of pairs after gauge transformations are global.**  The maps `r m` retract the
manifold smoothly to compact parts. -/
theorem exists_gauge_convergesSmoothly [T2Space M] [SigmaCompactSpace M] (S : SpincBundle T)
    {C : ℕ → Set M} (hC : ∀ m, IsCompact (C m)) (hC' : ∀ m, C m ⊆ interior (C (m + 1)))
    (hU : ⋃ m, C m = univ) {r : ℕ → M → M} (hr : ∀ m, ContMDiff I I ∞ (r m))
    (hrC : ∀ m, EqOn (r m) id (C m)) (hrC' : ∀ m x, r m x ∈ C (m + 1)) {u : ℕ → M → PairSpace}
    (hu : ∀ n, S.pairs.IsSmooth (u n)) (h : ∀ x, ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ (s : Set M) (ψ : ℕ → ℕ) (g : ℕ → M → ℂ) (v : M → PairSpace), IsOpen s ∧ x ∈ s ∧
        StrictMono ψ ∧ (∀ n, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (g n) s ∧ ∀ y ∈ s, ‖g n y‖ = 1) ∧
        (∀ y ∈ s, S.pairs.IsSmoothAt v y) ∧
        S.pairs.ConvergesSmoothly s (fun n => gauge T (g n) (u (φ (ψ n)))) v) :
    ∃ (ψ : ℕ → ℕ) (g : ℕ → M → ℂ) (v : M → PairSpace), StrictMono ψ ∧
      (∀ n, ContMDiff I 𝓘(ℝ, ℂ) ∞ (g n) ∧ ∀ y, ‖g n y‖ = 1) ∧ S.pairs.IsSmooth v ∧
      S.pairs.ConvergesSmoothly univ (fun n => gauge T (g n) (u (ψ n))) v := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨φ, b, hφ, hb, hcov⟩ := exists_subseq_hasLimit (S := S) (u := u) fun x φ hφ => by
    obtain ⟨s, ψ, g, v, hs, hx, hψ, hg, hv, hl⟩ := h x φ hφ
    have hg' (n : ℕ) (y : M) (hy : y ∈ s) : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (g n) y ∧ ‖g n y‖ = 1 :=
      ⟨(hg n).1.contMDiffAt (hs.mem_nhds hy), (hg n).2 y hy⟩
    refine ⟨s, ψ, hs, hx, hψ, g, v, fun y hy => ⟨fun n => hg' n y hy, ?_⟩⟩
    refine (MetricBundle.convergesSmoothly_iff hs (fun n y hy => ?_) hv).1 hl y hy
    exact SpincBundle.isSmoothAt_gauge (hg' n y hy).1
      (norm_ne_zero_iff.1 ((hg' n y hy).2.trans_ne one_ne_zero)) ((hu _).isSmoothAt y)
  choose g₀ v₀ hl₀ using fun a : {i // HasLimit S u (b i) φ} => a.2
  obtain ⟨U, hUo, hUcov, hfin, hUb⟩ := precise_refinement
    (fun a : {i // HasLimit S u (b i) φ} => b a) (fun a => hb a)
    (iUnion_eq_univ_iff.2 fun x => have ⟨i, hx, hi⟩ := hcov x; ⟨⟨i, hi⟩, hx⟩)
  have hg (a) (x : M) (hx : x ∈ U a) (n : ℕ) := (hl₀ a x (hUb a hx)).1 n
  have hg0 (a) (x : M) (hx : x ∈ U a) (n : ℕ) : g₀ a n x ≠ 0 :=
    norm_ne_zero_iff.1 ((hg a x hx n).2.trans_ne one_ne_zero)
  have hS : IsCompact {z : ℂ | ‖z‖ = 1} := by
    simpa [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : ℂ) 1
  obtain ⟨φ₂, q, hφ₂, hq, -⟩ := exists_limit_cocycle (I := I) (U := U) hS
    (gn := fun n a b y => g₀ a n y / g₀ b n y)
    (α := fun a x n z => chartForm S (T.index x) x (gauge T (g₀ a n) (u (φ n))) z)
    (αl := fun a x z => chartForm S (T.index x) x (v₀ a) z) (fun a a' x hx => by
      refine ⟨T.chartDomain (T.index x) x ∩ (extChartAt I x).symm ⁻¹' (U a ∩ U a'),
        T.isOpen_chartDomain_inter _ x ((hUo a).inter (hUo a')), ?_, fun z hz =>
          ⟨tendstoNear_chartForm hz.1 (hl₀ a _ (hUb a hz.2.1)).2,
            tendstoNear_chartForm hz.1 (hl₀ a' _ (hUb a' hz.2.2)).2⟩,
        Eventually.of_forall fun n => ⟨fun z hz => ?_, fun z hz => ⟨?_, ?_⟩⟩⟩
      · exact ⟨MetricFrame.mem_chartDomain (T.mem_source_index x), by
          rwa [mem_preimage, extChartAt_to_inv]⟩
      · exact (contDiffAt_comp_chart hz.1.1 (contMDiffAt_div (hg a _ hz.2.1 n).1
          (hg a' _ hz.2.2 n).1 (hg0 a' _ hz.2.2 n))).contDiffWithinAt
      · show ‖g₀ a n _ / g₀ a' n _‖ = 1
        rw [norm_div, (hg a _ hz.2.1 n).2, (hg a' _ hz.2.2 n).2, div_one]
      · exact fderiv_div hz.1 (mem_of_superset ((hUo a).mem_nhds hz.2.1) fun y hy => hg a y hy n)
          (mem_of_superset ((hUo a').mem_nhds hz.2.2) fun y hy => hg a' y hy n) (u (φ n)))
    (fun a b c x hx => Eventually.of_forall fun n => div_mul_div_cancel₀ (hg0 b x hx.1.2 n))
  obtain ⟨G, w, hG, hw⟩ := exists_global_of_ratio (I := I) hUo hUcov hfin hC hC' hU hr hrC hrC'
    (g := fun n a => g₀ a (φ₂ n)) (fun n a x hx => hg a x hx (φ₂ n)) fun a b x hx => (hq a b x hx).1
  have hG0 (n : ℕ) (x : M) : G n x ≠ 0 := norm_ne_zero_iff.1 (((hG n).2 x).trans_ne one_ne_zero)
  -- the limits of the transforms under the global maps
  have hlim (a) (x : M) (hx : x ∈ U a) : S.pairs.TendstoSmoothlyAt atTop
      (fun n => gauge T (G n) (u (φ (φ₂ n)))) (gauge T (w a) (v₀ a)) x := by
    have h1 : S.pairs.TendstoSmoothlyAt atTop
        (fun n => gauge T (g₀ a (φ₂ n)) (u (φ (φ₂ n)))) (v₀ a) x :=
      (hl₀ a x (hUb a hx)).2.comp_tendsto hφ₂.tendsto_atTop (Eventually.of_forall fun _ => rfl)
    refine (SpincBundle.tendstoSmoothlyAt_gauge (hw a x hx).1 (hw a x hx).2 h1).congr
      ((hUo a).mem_nhds hx) (Eventually.of_forall fun n y hy => ?_) fun _ _ => rfl
    have h2 := hg0 a y hy (φ₂ n)
    rw [← gauge_mul ((contMDiffAt_div ((hG n).1 y) (hg a y hy _).1 h2).mdifferentiableAt (by simp))
      ((hg a y hy _).1.mdifferentiableAt (by simp)) (div_ne_zero (hG0 n y) h2) h2]
    refine gauge_congr ?_ _
    filter_upwards [(hUo a).mem_nhds hy] with z hz
    exact (div_mul_cancel₀ _ (hg0 a z hz _)).symm
  choose idx hidx using iUnion_eq_univ_iff.1 hUcov
  have hlim' (x : M) : S.pairs.TendstoSmoothlyAt atTop (fun n => gauge T (G n) (u (φ (φ₂ n))))
      (fun y => gauge T (w (idx y)) (v₀ (idx y)) y) x :=
    (hlim (idx x) x (hidx x)).congr ((hUo _).mem_nhds (hidx x))
      (Eventually.of_forall fun _ _ _ => rfl) fun y hy =>
        tendsto_nhds_unique (hlim _ y (hidx y)).tendsto_apply (hlim _ y hy).tendsto_apply
  refine ⟨φ ∘ φ₂, G, _, hφ.comp hφ₂, hG, MetricBundle.isSmooth_iff.2 fun x => (hlim' x).isSmoothAt,
    (MetricBundle.convergesSmoothly_iff isOpen_univ (fun n x _ => ?_) fun x _ =>
      (hlim' x).isSmoothAt).2 fun x _ => hlim' x⟩
  exact SpincBundle.isSmoothAt_gauge ((hG n).1 x) (hG0 n x) ((hu _).isSmoothAt x)

end FurtherProofs.MonopoleKnot
