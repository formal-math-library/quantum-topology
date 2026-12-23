/-
Sequences of monopoles which converge after gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.OfDimension
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.TranslateChart

/-!
# Convergence of monopoles

Let the fields of a sequence of bounded monopoles come near that of a monopole after gauge
transformations.  If this monopole has a slice, bounded gauge transformations carry the sequence to
one which converges in the space of bounded monopoles.

## Main definition

* `FurtherProofs.MonopoleKnot.HasSecondSlices P K`: the bounded monopoles in `K` have slices.

## Main result

* `FurtherProofs.MonopoleKnot.HasSecondSlices.exists_tendsto_smul`
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Module Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- A sequence whose orbits come near a point has translates which converge to it. -/
private theorem exists_tendsto_smul_of_forall {G X : Type*} [Monoid G] [MulAction G X]
    [PseudoEMetricSpace X] {y : ℕ → X} {z : X}
    (h : ∀ δ > 0, ∀ᶠ n in atTop, ∃ g : G, edist (g • y n) z ≤ δ) :
    ∃ g : ℕ → G, Tendsto (fun n => g n • y n) atTop (𝓝 z) := by
  let d (n : ℕ) : ℝ≥0∞ := ⨅ g : G, edist (g • y n) z
  have h1 (n : ℕ) : ∃ g : G, edist (g • y n) z ≤ d n + (n : ℝ≥0∞)⁻¹ := by
    by_cases hn : d n = ⊤
    · exact ⟨1, by rw [hn, top_add]; exact le_top⟩
    · obtain ⟨g, hg⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right hn
        (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)))
      exact ⟨g, hg.le⟩
  choose g hg using h1
  have h2 : Tendsto d atTop (𝓝 0) := ENNReal.tendsto_nhds_zero.2 fun δ hδ =>
    (h δ hδ).mono fun n ⟨g, hn⟩ => (iInf_le _ g).trans hn
  refine ⟨g, tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ?_ (fun n => zero_le) hg)⟩
  have h3 := h2.add ENNReal.tendsto_inv_nat_nhds_zero
  rwa [add_zero] at h3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- Each bounded monopole in `K` has a gap, and a transform with a slice map which is bounded with
two derivatives. -/
def HasSecondSlices (P : Problem S.theory Λ Φ) (K : Set (Λ × (M → PairSpace))) : Prop :=
  ∀ z ∈ P.solutions K, S.pairs.IsBounded z.2 → (∃ C, HasPhaseGap T (fun x => (z.2 x).snd) C) ∧
    ∃ (g : secondGaugeGroup T) (Ψ : Λ × S.pairs.secondJets → S.targets.jets × Φ),
      P.IsSecondSlice S.targets K (z.1, turn g.1 z.2) Ψ ∧
        S.plus.forms.IsBounded (S.plus.gradient fun x => (turn g.1 z.2 x).snd)

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {P : Problem S.theory Λ Φ}
  {K : Set (Λ × (M → PairSpace))} [P.IsInvariant K]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {τ : M → ℝ}
  {e : κ → T.End J} {K' : Set M}

/-- **A sequence of monopoles converges after gauge transformations** if transforms of its fields
come near a transform `u` of the limit. -/
theorem HasSecondSlices.exists_tendsto_smul (hs : HasSecondSlices P K) (hE : finrank ℝ E = 4)
    (he : IsEndSystem τ e) (hG : MetricFrame.IsSmoothFamily P.metric) (hK' : IsCompact K')
    (h1 : ∀ l, ∀ x ∉ K', (P.metric l).toFun x = 1) (hP : IsGaugeInvariant P)
    {y : ℕ → boundedSolutions P K} {z : boundedSolutions P K} {u : M → PairSpace}
    (hu : S.theory.IsField u) (huz : IsGaugeEquivalent T u (boundedPair z).2)
    (hl : Tendsto (fun n => (boundedPair (y n)).1) atTop (𝓝 (boundedPair z).1))
    (h : ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ n in atTop, ∃ v, IsGaugeEquivalent T (boundedPair (y n)).2 v ∧
      S.distance v u ≤ δ) :
    ∃ g : ℕ → secondGaugeGroup T, Tendsto (fun n => g n • y n) atTop (𝓝 z) := by
  obtain ⟨⟨C, hC⟩, g₀, Ψ, hΨ, hb⟩ := hs (boundedPair z) ⟨z.1.isSolution, z.1.mem⟩ z.2
  set z' := g₀ • z
  change P.IsSecondSlice S.targets K (boundedPair z') Ψ at hΨ
  change S.plus.forms.IsBounded (S.plus.gradient fun x => ((boundedPair z').2 x).snd) at hb
  obtain ⟨g₁, hg₁⟩ := exists_turn_eq hu z'.1.isSolution.isField
    ((equivalence_isGaugeEquivalent T).trans huz
      ⟨_, g₀.1.2.1, fun x => (g₀.1.1 x).norm_coe, rfl⟩)
  suffices h0 : ∀ δ > 0, ∀ᶠ n in atTop, ∃ g : secondGaugeGroup T, edist (g • y n) z' ≤ δ by
    obtain ⟨g, hg⟩ := exists_tendsto_smul_of_forall h0
    refine ⟨fun n => g₀⁻¹ * g n, ?_⟩
    have h2 := ((continuous_const_smul g₀⁻¹).tendsto z').comp hg
    simpa only [Function.comp_def, mul_smul, z', inv_smul_smul] using h2
  intro δ hδ
  obtain ⟨D, hD⟩ := he.exists_isSobolevPiece_univ
  obtain ⟨B, hB⟩ := SpincBundle.exists_distance_le z'.2 hD
  have hC' : HasPhaseGap T (fun x => ((boundedPair z').2 x).snd) C := by
    have h2 (x : M) : ‖((boundedPair z').2 x).snd‖ = ‖((boundedPair z).2 x).snd‖ :=
      (norm_phase _ _).trans ((congrArg (_ * ·) (Circle.norm_coe _)).trans (mul_one _))
    rw [HasPhaseGap] at hC ⊢
    simpa only [h2] using hC
  -- the size of the small zeros
  obtain ⟨r, hr, hrB⟩ := Metric.nhds_basis_ball.eventually_iff.1 hΨ.eventually_exists
  obtain ⟨ε, hε, hεr, hε1, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ r ∧ ε ≤ 1 ∧ B * ENNReal.ofReal ε ≤ δ := by
    have h2 : Tendsto (fun ε : ℝ => B * ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
      have h3 := (ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using ENNReal.Tendsto.const_mul (a := (B : ℝ≥0∞)) h3 (.inr ENNReal.coe_ne_top)
    exact ((h2.eventually (ge_mem_nhds hδ)).and (Ioc_mem_nhdsGT (lt_min hr one_pos))).exists.imp
      fun ε h => ⟨h.2.1, h.2.2.trans (min_le_left _ _), h.2.2.trans (min_le_right _ _), h.1⟩
  obtain ⟨η, hη, h2⟩ := exists_forall_eq_zero (z := boundedPair z') hE he hG hK' h1 hP z'.2 hC' hb
    hΨ.toIsSecondSliceMap hε
  have h3 : ∀ᶠ n in atTop, edist (boundedPair (y n)).1 (boundedPair z').1 < min δ (.ofReal ε) :=
    hl.eventually (Metric.eball_mem_nhds _ (lt_min hδ (ENNReal.ofReal_pos.2 hε)))
  filter_upwards [hl.eventually h2, h3, h η (ENNReal.coe_pos.2 hη)] with n h4 h5 ⟨v, hv, hvz⟩
  have hy := (y n).1.isSolution
  have hv₁ : S.distance (turn g₁ v) (boundedPair z').2 ≤ η := by
    refine (congrArg (S.distance _) hg₁.symm).trans_le (le_trans (le_of_eq ?_) hvz)
    exact SpincBundle.distance_gauge (IsGaugeEquivalent.isSmooth hv hy.isField.1) hu.1 g₁.2.1
      fun x => (g₁.1 x).norm_coe
  obtain ⟨j, w, hjε, hj, h0, hw⟩ := h4 (boundedPair (y n)) rfl hy (turn g₁ v)
    ((equivalence_isGaugeEquivalent T).trans hv ⟨_, g₁.2.1, fun x => (g₁.1 x).norm_coe, rfl⟩) hv₁
  have hjr : ((boundedPair (y n)).1 - (boundedPair z').1, j) ∈ Metric.ball 0 r := by
    refine mem_ball_zero_iff.2 (max_lt ?_ (hjε.trans_le hεr))
    rw [← dist_eq_norm]
    refine ((ENNReal.ofReal_lt_ofReal_iff hε).1 ?_).trans_le hεr
    rw [← edist_dist]
    exact h5.trans_le (min_le_right _ _)
  obtain ⟨w', hjw', hbw', -⟩ := hrB hjr h0
  obtain rfl : w' = w := hjw'.fst.section_eq hj.fst
  have hb' : S.pairs.IsBounded ((boundedPair z').2 + w') := z'.2.add hbw'
  let y' : boundedSolutions P K := ⟨⟨((boundedPair (y n)).1, (boundedPair z').2 + w'),
    Problem.IsInvariant.mem_solutions (y n).1.2
      ⟨hb'.isSmooth, hb'.exists_bound.imp fun C hC x => (hC x).1⟩ hw⟩, hb'⟩
  obtain ⟨g, hg⟩ := (exists_smul_eq_iff_boundedPair (z := y n) (w := y')).2 ⟨rfl, hw⟩
  refine ⟨g, hg ▸ max_le (h5.le.trans (min_le_left _ _)) ?_⟩
  have h6 := hB w' 0 j 0 hj .zero (hjε.le.trans hε1) (norm_zero.trans_le zero_le_one)
  rw [add_zero, sub_zero] at h6
  refine h6.trans (le_trans (mul_le_mul' le_rfl ?_) hεδ)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hjε.le

end FurtherProofs.MonopoleKnot
