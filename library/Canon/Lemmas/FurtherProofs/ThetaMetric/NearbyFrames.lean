/-
Frames of the flat bundles near one of them.
-/
import Canon.Lemmas.FurtherProofs.LaszloSection.FrameSeries

/-!
# Frames of the flat bundles near one of them

All the flat unitary bundles near one of them, reducible or not, are glued by one word whose
coefficients are smooth functions of the values of the representation, and the expansions of the
frames at the marked point depend smoothly on these values.

## Main definition

* `ThetaMetric.IsFrameField`: words and frames near a representation.

## Main result

* `ThetaMetric.exists_isFrameField`: their existence.
-/

open FarTopology.ConformalBlocks FlatConnection FurtherTheory.Faithful LaszloLoops LaszloRoute
open QuantumRep.SUn FurtherProofs.LaszloSection Filter Matrix Set Topology
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace ThetaMetric

variable {g N : ℕ}

/-- Smooth gluings near a representation over one curve. -/
theorem exists_isGluingData_near [NeZero N] (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (ρ₀ : Rep g N) :
    ∃ (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ ×
        ((Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) → ℂ))) (r : ℝ)
      (A B : (Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) → ℂ → Matrix (Fin N) (Fin N) ℂ), 0 < r ∧
      (∀ f ∈ L, ContDiffAt ℝ ∞ f.2.2 ρ₀.value) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) r, IsSmoothWithin (fun y : _ × ℂ => B y.1 y.2)
        (range Rep.value ×ˢ univ) (ρ₀.value, s)) ∧
      ∀ᶠ y in 𝓝[range Rep.value] ρ₀.value,
        IsGluingData (mirrorMarking h) y (wordAt L y) r (A y) (B y) := by
  obtain ⟨L, r, A, B, hr, hL, -, hB, hAB⟩ := LaszloRoute.exists_isGluingData_near (T := ℝ) (t₀ := 0)
    (h := fun _ => h) hg (fun _ => hh) (fun _ _ _ => contDiffAt_const) ρ₀
  have h1 : Tendsto (fun y : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ => ((0 : ℝ), y))
      (𝓝[range Rep.value] ρ₀.value) (𝓝[univ ×ˢ range Rep.value] (0, ρ₀.value)) :=
    tendsto_nhdsWithin_iff.2 ⟨(Continuous.prodMk_right 0).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun y hy => ⟨mem_univ _, hy⟩⟩
  refine ⟨L.map fun f => (f.1, f.2.1, fun y => f.2.2 (0, y)), r, fun y => A (0, y),
    fun y => B (0, y), hr, ?_, fun s hs => ?_, ?_⟩
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun f hf => (hL f hf).comp ρ₀.value (contDiffAt_const.prodMk contDiffAt_id)
  · exact IsSmoothWithin.comp (z := (ρ₀.value, s)) (φ := fun y => (((0 : ℝ), y.1), y.2)) (hB s hs)
      ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)
      (eventually_mem_nhdsWithin.mono fun y hy => ⟨⟨mem_univ _, hy.1⟩, mem_univ _⟩)
  · filter_upwards [h1.eventually hAB] with y hy
    rwa [wordAt, List.map_map]

/-- Over the open set `J` of values at the generators the words `L` glue the bundles of the
representations on the conjugate of the curve of `h`, and `P` gives the expansions of the frames at
the marked point; the words are of class `C^{n+1}`, the expansions of class `C^n`. -/
structure IsFrameField (h : SurfaceGroupExtension g →* SL(2, ℝ)) (n : ℕ)
    (J : Set (Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ))
    (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ ×
      ((Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) → ℂ)))
    (P : (Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) →
      SpecialLinearGroup (Fin N) (LaurentSeries ℂ)) : Prop where
  isOpen : IsOpen J
  contDiffOn : ∀ f ∈ L, ContDiffOn ℝ (n + 1) f.2.2 J
  isMatrixFamily : IsMatrixFamily n (J ∩ range Rep.value) fun y => (P y).1
  isFrameExpansion : ∀ ρ : Rep g N, ρ.value ∈ J →
    IsFrameExpansion h ρ.value (wordAt L ρ.value) (P ρ.value)

/-- **Frames of the flat bundles near one of them.** -/
theorem exists_isFrameField [NeZero N] (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (ρ₀ : Rep g N) (n : ℕ) :
    ∃ J L P, ρ₀.value ∈ J ∧ IsFrameField h n J L P := by
  obtain ⟨L, r, A, B, hr, hL, hB, hAB⟩ := exists_isGluingData_near hg hh ρ₀
  obtain ⟨m, G, hG, hGd, hGe⟩ := exists_loopMatrix_mul_eq L
  obtain ⟨q, hq, hqr⟩ : ∃ q : NNReal, 0 < q ∧ (q : ℝ) < r :=
    ⟨⟨r / 2, by positivity⟩, half_pos hr, half_lt_self hr⟩
  have hr2 : Metric.closedBall (0 : ℂ) q ⊆ Metric.ball 0 r := Metric.closedBall_subset_ball hqr
  have hK : IsCompact (Metric.closedBall (0 : ℂ) q) := isCompact_closedBall _ _
  obtain ⟨F, hF, hBF⟩ := exists_contDiffAt_extension (n := (n + 1 : ℕ)) (f := B)
    (R := range Rep.value) (x₀ := ρ₀.value) hK fun s hs => by
      obtain ⟨F, hF, hBF⟩ := hB s (hr2 hs)
      refine ⟨fun y s => F (y, s), ?_, hBF⟩
      exact (Continuous.prodMk_right ρ₀.value).continuousAt.eventually
        ((hF.of_le (by exact_mod_cast le_top)).eventually (by exact_mod_cast WithTop.coe_ne_top))
  -- the frames times a power of the coordinate extend over the disc, smoothly in the values
  let f : Fin N → Fin N → (Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) → ℂ → ℂ :=
    fun i j y s => (F y s * G y s) i j
  have hf : ∀ᶠ y in 𝓝 ρ₀.value, ∀ s ∈ Metric.closedBall (0 : ℂ) q, ∀ i j,
      ContDiffAt ℝ (n + 1) (fun q : _ × ℂ => f i j q.1 q.2) (y, s) := by
    refine hK.eventually_forall_of_forall_eventually fun s hs => eventually_all.2 fun i =>
      eventually_all.2 fun j => ContDiffAt.eventually ?_ (by exact_mod_cast WithTop.coe_ne_top)
    have h1 (k) : ContDiffAt ℝ (n + 1) (fun q : _ × ℂ => F q.1 q.2 i k) (ρ₀.value, s) :=
      ((entryCLM i k).contDiff.restrict_scalars ℝ).contDiffAt.comp (ρ₀.value, s)
        (by exact_mod_cast hF s hs)
    simp only [f, Matrix.mul_apply]
    exact ContDiffAt.sum fun k _ => (h1 k).mul ((hG _ hL s k j).of_le (by exact_mod_cast le_top))
  have hL' : ∀ᶠ y in 𝓝 ρ₀.value, ∀ f ∈ L, ContDiffAt ℝ (n + 1) f.2.2 y :=
    (eventually_all_finite L.finite_toSet).2 fun f hf =>
      ((hL f hf).of_le (by exact_mod_cast le_top)).eventually (by exact_mod_cast WithTop.coe_ne_top)
  obtain ⟨J, hJ, hJo, h0⟩ := eventually_nhds_iff.1 ((hf.and hL').and
    (eventually_nhdsWithin_iff.1 (hAB.and hBF)))
  let M : (Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) → Matrix (Fin N) (Fin N) (LaurentSeries ℂ) :=
    fun y => Matrix.of fun i j => HahnSeries.single (-m : ℤ) 1 *
      powerSeries (cauchyPowerSeries (f i j y) 0 q)
  have hpunct : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ Metric.closedBall (0 : ℂ) q ∧ s ≠ 0 := Eventually.and
    (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds 0 hq)) self_mem_nhdsWithin
  have hM : ∀ ρ : Rep g N, ρ.value ∈ J → IsMatrixExpansion (M ρ.value)
      fun s => A ρ.value (Complex.I + s) := fun ρ hρ i j => by
    obtain ⟨-, h1⟩ := hJ _ hρ
    obtain ⟨h1, h2⟩ := h1 (mem_range_self ρ)
    have h3 : DifferentiableOn ℂ (f i j ρ.value) (Metric.closedBall 0 q) := by
      refine DifferentiableOn.congr (f := fun s => (B ρ.value s * G ρ.value s) i j) ?_
        fun s hs => by simp only [f, h2 s hs]
      simp only [Matrix.mul_apply]
      exact DifferentiableOn.fun_sum fun l _ =>
        ((h1.differentiableOn_disc i l).mono hr2).mul (hGd _ l j).differentiableOn
    refine ((LaurentSeries.isExpansionAtZero_monomial (-m) 1).mul_series
      (isExpansionAtZero_powerSeries
        (h3.hasFPowerSeriesOnBall hq).hasFPowerSeriesAt)).of_eventuallyEq ?_
    filter_upwards [hpunct] with s hs
    rw [Pi.mul_apply, one_mul]
    simp only [f]
    rw [← h2 s hs.1, h1.eq_mul s (hr2 hs.1) hs.2, mul_assoc, hGe _ s hs.2, mul_smul_comm, mul_one,
      Matrix.smul_apply, smul_eq_mul, ← mul_assoc, _root_.zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero m hs.2), one_mul]
  have hM1 : ∀ ρ : Rep g N, ρ.value ∈ J → (M ρ.value).det = 1 := fun ρ hρ => by
    refine (hM ρ hρ).det.eq_series (LaurentSeries.IsExpansionAtZero.of_eventuallyEq
      (LaurentSeries.isExpansionAtZero_monomial 0 1) ?_)
    filter_upwards [hpunct] with s hs
    rw [det_frame_eq_one ((hJ _ hρ).2 (mem_range_self ρ)).1 (hr2 hs.1) hs.2, zpow_zero, mul_one]
  have hM2 : IsMatrixFamily n J M := fun i j => (IsSeriesFamily.const _).mul
    (isSeriesFamily_cauchyPowerSeries hJo hq fun y hy θ =>
      (hJ y hy).1.1 _ (circleMap_mem_closedBall 0 q.2 θ) i j)
  have hex : ∀ y, ∃ Q : SpecialLinearGroup (Fin N) (LaurentSeries ℂ),
      ((M y).det = 1 → Q.1 = M y) ∧ ((M y).det ≠ 1 → Q.1 = 1) := fun y => by
    by_cases hy : (M y).det = 1
    · exact ⟨⟨M y, hy⟩, fun _ => rfl, fun h => absurd hy h⟩
    · exact ⟨1, fun h => absurd h hy, fun _ => rfl⟩
  choose P hP hP1 using hex
  refine ⟨J, L, P, h0, hJo, fun f hf y hy => ((hJ y hy).1.2 f hf).contDiffWithinAt, fun i j =>
    ⟨fun k => (((hM2 i j).1 k).mono inter_subset_left).congr ?_, ?_⟩, fun ρ hρ => ⟨r, A ρ.value,
      B ρ.value, hr, ((hJ _ hρ).2 (mem_range_self ρ)).1, ?_⟩⟩
  · rintro _ ⟨hy, ρ, rfl⟩
    exact congrArg (fun X => (X i j).coeff k) (hP _ (hM1 ρ hy))
  · obtain ⟨b, hb⟩ := (hM2 i j).2
    refine ⟨min b 0, fun y k hk => ?_⟩
    by_cases hy : (M y).det = 1
    · exact (congrArg (fun X => (X i j).coeff k) (hP y hy)).trans
        (hb y k (hk.trans_le (min_le_left _ _)))
    · refine (congrArg (fun X => (X i j).coeff k) (hP1 y hy)).trans ?_
      rw [Matrix.one_apply]
      split_ifs
      · exact HahnSeries.coeff_single_of_ne (hk.trans_le (min_le_right _ _)).ne
      · rfl
  · rw [hP _ (hM1 ρ hρ)]
    exact hM ρ hρ

end ThetaMetric
