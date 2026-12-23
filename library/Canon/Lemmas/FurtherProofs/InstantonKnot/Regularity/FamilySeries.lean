/-
Series of smooth families of sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FamilyAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.ChartFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothSeries
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.ReadAlongMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Continuity

/-!
# Series of smooth families

A family of sections with finitely many parameters gives a path of sections along each line in the
parameter.  A series of smooth families is smooth if the covariant derivatives of these paths on the
cylinder have summable bounds.  So there is no need to look at mixed derivatives.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.isSmoothFamily_tsum`.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The inverse of a chart, with a parameter. -/
private theorem contMDiffOn_prod_symm (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    (k : T.Index) (c : M) : ContMDiffOn 𝓘(ℝ, P × E) (𝓘(ℝ, P).prod I) ∞
      (fun z : P × E => (z.1, (extChartAt I c).symm z.2)) (univ ×ˢ T.chartDomain k c) :=
  contDiff_fst.contMDiff.contMDiffOn.prodMk ((contMDiffOn_extChartAt_symm c).comp
    contDiff_snd.contMDiff.contMDiffOn fun _ hz => hz.2.1)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ V] in
/-- A smooth family in a gauge and a chart. -/
private theorem contDiffOn_read {f : P → M → V} (hf : F.IsSmoothFamily univ f) (k : T.Index)
    (c : M) : ContDiffOn ℝ ∞ (fun z : P × E => F.read k (f z.1) ((extChartAt I c).symm z.2))
      (univ ×ˢ T.chartDomain k c) :=
  ((hf k).comp (contMDiffOn_prod_symm P k c) fun _ hz => ⟨hz.1, hz.2.2⟩).contDiffOn

/-- Derivatives along lines in the parameter and a chart. -/
private theorem exists_diagonal_le (F : MetricBundle T V) {k : T.Index} {c : M} {L : Set E}
    (hL : IsCompact L) (hLk : L ⊆ T.chartDomain k c) (m : ℕ) : ∃ C : ℝ≥0, ∀ f : P → M → V,
      F.IsSmoothFamily univ f → ∀ (p : P), ∀ y ∈ L, ∀ w : P × E, ‖w‖ ≤ 1 →
        ‖iteratedFDeriv ℝ m (fun z : P × E => F.read k (f z.1) ((extChartAt I c).symm z.2)) (p, y)
          fun _ => w‖ₑ ≤ C * F.cylinder.orderSize m (fun q => f (p + q.1 • w.1) q.2)
            (0, (extChartAt I c).symm y) := by
  set φ := extChartAt I c
  have hO := T.isOpen_chartDomain k c
  obtain ⟨C, hC⟩ := exists_enorm_iteratedFDeriv_read_le_of_isOpen (T := T.cylinder) (k := k)
    F.cylinder (isOpen_univ.prod hO) (contMDiffOn_prod_symm ℝ k c) (fun z hz => hz.2.2)
    (isCompact_singleton.prod hL : IsCompact ({0} ×ˢ L : Set (ℝ × E)))
    (prod_mono (subset_univ _) hLk) m
  refine ⟨C, fun f hf p y hy w hw => ?_⟩
  have h1 : F.cylinder.IsSmooth fun q : ℝ × M => f (p + q.1 • w.1) q.2 :=
    isSmoothFamily_univ_iff.1 (hf.comp_param (φ := fun t : ℝ => p + t • w.1)
      (by fun_prop) (mapsTo_univ _ _))
  refine le_trans ?_ (hC _ h1 (0, y) ⟨rfl, hy⟩ m le_rfl)
  -- the path as a function of the time and the point in the chart
  set G : P × E → V := fun z => F.read k (f z.1) (φ.symm z.2)
  have hG : ContDiffOn ℝ ∞ G (univ ×ˢ T.chartDomain k c) := contDiffOn_read hf k c
  let A : ℝ × E →L[ℝ] P × E := ((ContinuousLinearMap.fst ℝ ℝ E).smulRight w.1).prod
    (ContinuousLinearMap.snd ℝ ℝ E)
  set W : Set (P × E) := (fun z => z + (p, 0)) ⁻¹' (univ ×ˢ T.chartDomain k c)
  have hW : IsOpen W := (isOpen_univ.prod hO).preimage (by fun_prop)
  have h2 : ContDiffOn ℝ ∞ (fun z => G (z + (p, 0))) W := hG.comp (by fun_prop) fun z hz => hz
  have h3 : A (0, y) ∈ W := ⟨mem_univ _, by simpa [A] using hLk hy⟩
  have h4 := A.iteratedFDerivWithin_comp_right h2 hW.uniqueDiffOn
    (hW.preimage A.continuous).uniqueDiffOn h3 (i := m) (mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen _ (hW.preimage A.continuous) h3,
    iteratedFDerivWithin_of_isOpen _ hW h3, iteratedFDeriv_comp_add_right] at h4
  have h5 : (fun z : ℝ × E => F.cylinder.read k (fun q : ℝ × M => f (p + q.1 • w.1) q.2)
      (z.1, φ.symm z.2)) = (fun z => G (z + (p, 0))) ∘ A := funext fun z => by
    simp [A, G, add_comm p]
    rfl
  have h6 : A (0, y) + (p, 0) = (p, y) := by simp [A]
  have h7 : A (1, w.2) = w := by simp [A]
  have h8 : ‖((1 : ℝ), w.2)‖ ≤ 1 := norm_prod_le_iff.2 ⟨norm_one.le, (norm_snd_le w).trans hw⟩
  rw [h5, h4, h6]
  refine enorm_le_iff_norm_le.2 (le_trans (le_of_eq ?_) (ContinuousMultilinearMap.unit_le_opNorm _
    (m := fun _ => ((1 : ℝ), w.2)) ((pi_norm_const_le _).trans h8)))
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, h7]

/-- **Series of smooth families**, when the paths of sections along the lines in the parameter have
summable bounds. -/
theorem isSmoothFamily_tsum {f : ℕ → P → M → V} (hf : ∀ i, F.IsSmoothFamily univ (f i))
    (h : ∀ (m : ℕ) (p : P) (x : M), ∃ c : ℕ → ℝ≥0∞, ∑' i, c i ≠ ⊤ ∧ ∀ᶠ z in 𝓝 (p, x), ∀ i,
      ∀ v : P, ‖v‖ ≤ 1 → F.cylinder.orderSize m (fun q => f i (z.1 + q.1 • v) q.2) (0, z.2) ≤ c i) :
    F.IsSmoothFamily univ fun p x => ∑' i, f i p x := by
  refine (isSmoothFamily_iff_forall isOpen_univ).2 fun p₀ _ x₀ => ?_
  set k := T.index x₀
  set φ := extChartAt I x₀
  have hO := T.isOpen_chartDomain k x₀
  have h1 : ContDiffOn ℝ ∞ (fun z : P × E => ∑' i, F.read k (f i z.1) (φ.symm z.2))
      (univ ×ˢ T.chartDomain k x₀) := by
    refine contDiffOn_tsum_of_diagonal (isOpen_univ.prod hO) (fun i => contDiffOn_read (hf i) k x₀)
      fun m z hz => ?_
    obtain ⟨L, hL, hzL, hLO⟩ := exists_compact_subset hO hz.2
    obtain ⟨C, hC⟩ := exists_diagonal_le (P := P) F hL hLO m
    obtain ⟨c, hc, hle⟩ := h m z.1 (φ.symm z.2)
    have hc' : ∑' i, C * c i ≠ ⊤ := by
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top hc
    refine ⟨fun i => (C * c i).toReal, ENNReal.summable_toReal hc', ?_⟩
    have h2 : ContinuousAt (fun y : P × E => (y.1, φ.symm y.2)) z :=
      (contMDiffOn_prod_symm P k x₀).continuousOn.continuousAt ((isOpen_univ.prod hO).mem_nhds hz)
    filter_upwards [h2.eventually hle,
      continuousAt_snd.eventually (mem_interior_iff_mem_nhds.1 hzL)] with y hy hyL i w hw
    rw [← toReal_enorm]
    refine ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top hc' i)
      ((hC (f i) (hf i) y.1 y.2 hyL w hw).trans (mul_le_mul' le_rfl ?_))
    exact hy i w.1 ((norm_fst_le w).trans hw)
  have h2 : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, P × E) ∞ (fun z : P × M => (z.1, φ z.2)) (p₀, x₀) :=
    contMDiffAt_fst.prodMk_space ((contMDiffAt_extChartAt (I := I) (x := x₀)).comp (p₀, x₀)
      contMDiffAt_snd)
  have h3 := (h1.contDiffAt ((isOpen_univ.prod hO).mem_nhds
    (⟨mem_univ p₀, T.mem_chartDomain (T.mem_source_index x₀)⟩ :
      (p₀, φ x₀) ∈ univ ×ˢ T.chartDomain k x₀))).contMDiffAt.comp (p₀, x₀) h2
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) x₀)]
    with z hz
  simp only [Function.comp_apply, φ, (extChartAt I x₀).left_inv hz]
  exact (F.turn k z.2).toContinuousLinearEquiv.map_tsum

end FurtherProofs.InstantonKnot.MetricBundle
