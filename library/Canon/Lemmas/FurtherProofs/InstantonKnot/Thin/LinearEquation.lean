/-
Bounded solutions of linear differential equations off thin sets.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PullBack
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.LinearSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Sections

/-!
# Linear differential equations off thin sets

A bounded solution of a linear total differential equation with smooth coefficients, which is given
off a thin set in a Riemannian manifold, extends smoothly over the set: its covariant derivatives of
all orders are bounded.

## Main result

* `FurtherProofs.InstantonKnot.IsThin.exists_contDiffAt_of_fderiv_eq`
-/

open Set Manifold Filter Topology
open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A function which is smooth near a point agrees near it with a smooth function. -/
private theorem exists_contDiff_eventuallyEq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) : ∃ g, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x).mem_iff.1 hf
  have h1 {y} (hy : y ∈ tsupport χ) : ContDiffAt ℝ ∞ f y := hχ hy
  refine ⟨fun y => χ y • f y, (contMDiff_of_tsupport fun y hy => χ.contMDiff.contMDiffAt.smul
    (h1 (tsupport_smul_subset_left _ _ hy)).contMDiffAt).contDiff, ?_⟩
  filter_upwards [χ.eventuallyEq_one] with y hy
  rw [hy, Pi.one_apply, one_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  {T : MetricFrame I M n} {S : Set M} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G]

/-- **Bounded solutions of linear differential equations** off a thin set extend smoothly over
it. -/
theorem IsThin.exists_contDiffAt_of_fderiv_eq (hS : IsThin T S) {c : M}
    {Ψ : E → G →ₗ[ℝ] E →L[ℝ] G} {u : E → G} (h : ∀ᶠ z in 𝓝 (extChartAt I c c),
      (∀ x, ContDiffAt ℝ ∞ (fun z => Ψ z x) z) ∧
        ((extChartAt I c).symm z ∉ S → ContDiffAt ℝ ∞ u z ∧ ‖u z‖ ≤ 1 ∧ fderiv ℝ u z = Ψ z (u z))) :
    ∃ g : E → G, ∀ᶠ z in 𝓝 (extChartAt I c c), ContDiffAt ℝ ∞ g z ∧
      ((extChartAt I c).symm z ∉ S → u z = g z) := by
  set φ := extChartAt I c
  set b := Module.finBasis ℝ G
  let β (i) : G →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  set N : ℝ := ∑ i, ‖β i‖ + 1
  have hN : 0 < N := by positivity
  let s (i) (y : M) : ℝ := N⁻¹ * β i (u (φ y))
  -- the coefficients
  have hΛ (i j) : ∃ Λ : E → E →L[ℝ] ℝ, ContDiff ℝ ∞ Λ ∧
      Λ =ᶠ[𝓝 (φ c)] fun z => (β i).comp (Ψ z (b j)) :=
    exists_contDiff_eventuallyEq (h.mono fun z hz => contDiffAt_const.clm_comp (hz.1 (b j)))
  choose Λ hΛ hΛΨ using hΛ
  -- the chart as a function which is smooth everywhere
  have hφ := isOpen_extChartAt_source (I := I) c
  have hc := mem_extChartAt_source (I := I) c
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) c).mem_iff.1
    (hφ.mem_nhds hc)
  have hP : ContMDiff I 𝓘(ℝ, E) ∞ fun y => χ y • φ y := contMDiff_of_tsupport fun y hy =>
    χ.contMDiff.contMDiffAt.smul (contMDiffAt_extChartAt' (by
      rw [← extChartAt_source I]
      exact hχ (tsupport_smul_subset_left _ _ hy)))
  have h1 : ∀ᶠ y in 𝓝 c, y ∈ φ.source ∧ (fun y => χ y • φ y) =ᶠ[𝓝 y] φ ∧
      (∀ i j, Λ i j (φ y) = (β i).comp (Ψ (φ y) (b j))) ∧ (y ∉ S → ContDiffAt ℝ ∞ u (φ y) ∧
        ‖u (φ y)‖ ≤ 1 ∧ fderiv ℝ u (φ y) = Ψ (φ y) (u (φ y))) := by
    have h2 : ∀ᶠ y in 𝓝 c, (fun y => χ y • φ y) =ᶠ[𝓝 y] φ := by
      refine EventuallyEq.eventuallyEq_nhds ?_
      filter_upwards [χ.eventuallyEq_one] with y hy
      rw [hy, Pi.one_apply, one_smul]
    filter_upwards [hφ.mem_nhds hc, h2, (continuousAt_extChartAt c).eventually
      (h.and (eventually_all.2 fun i => eventually_all.2 fun j => hΛΨ i j))] with y hy hy2 hy3
    refine ⟨hy, hy2, hy3.2, fun hyS => hy3.1.2 ?_⟩
    rwa [φ.left_inv hy]
  obtain ⟨O, hO, hOo, hcO⟩ := eventually_nhds_iff.1 h1
  obtain ⟨ψ, -, hψ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) c).mem_iff.1
    (hOo.mem_nhds hcO)
  have hs {y : M} (hy : y ∈ O \ S) (i) : ContMDiffAt I 𝓘(ℝ) ∞ (s i) y :=
    contMDiffAt_const.mul ((β i).contDiff.contMDiff.contMDiffAt.comp y
      (((hO y hy.1).2.2.2 hy.2).1.comp_contMDiffAt (contMDiffAt_extChartAt' (by
        rw [← extChartAt_source I]
        exact (hO y hy.1).1))))
  have hs1 {y : M} (hy : y ∈ O \ S) (i) : ‖s i y‖ ≤ 1 := by
    rw [norm_mul, norm_inv, Real.norm_of_nonneg hN.le]
    refine inv_mul_le_one_of_le₀ (((β i).le_of_opNorm_le le_rfl _).trans ?_) hN.le
    refine (mul_le_of_le_one_right (norm_nonneg _) ((hO y hy.1).2.2.2 hy.2).2.1).trans ?_
    exact (Finset.single_le_sum (fun i _ => norm_nonneg (β i)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hsd {y : M} (hy : y ∈ O \ S) (i) (μ : Fin n) :
      (MetricBundle.trivial T ℝ).deriv μ (s i) y = ∑ j, Λ i j (χ y • φ y)
        (Manifold.frameDeriv T.frame μ (fun y => χ y • φ y) y) • s j y := by
    obtain ⟨h2, h3, h4, h5⟩ := hO y hy.1
    obtain ⟨h5, -, h6⟩ := h5 hy.2
    have h7 : MDifferentiableAt I 𝓘(ℝ, E) φ y := (contMDiffAt_extChartAt' (n := ∞) (by
      rwa [← extChartAt_source I])).mdifferentiableAt (by simp)
    have h8 : mfderiv I 𝓘(ℝ) (s i) y = (N⁻¹ • β i).comp ((fderiv ℝ u (φ y)).comp
        (mfderiv I 𝓘(ℝ, E) φ y)) := by
      have h9 := ((N⁻¹ • β i).hasFDerivAt.comp (φ y)
        (h5.differentiableAt (by simp)).hasFDerivAt).hasMFDerivAt.comp y h7.hasMFDerivAt
      exact h9.mfderiv
    have h9 : χ y • φ y = φ y := h3.self_of_nhds
    have h10 := b.sum_repr (u (φ y))
    rw [MetricBundle.deriv_trivial, Manifold.frameDeriv, Manifold.frameDeriv, h3.mfderiv_eq, h8,
      h9, h6]
    set w : E := mfderiv I 𝓘(ℝ, E) φ y (T.frame μ y)
    change N⁻¹ * β i (Ψ (φ y) (u (φ y)) w) = ∑ j, Λ i j (φ y) w * (N⁻¹ * b.coord j (u (φ y)))
    conv_lhs => rw [← h10]
    simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, Finset.mul_sum, h4]
    refine Finset.sum_congr rfl fun j _ => ?_
    change N⁻¹ * (b.coord j (u (φ y)) * β i (Ψ (φ y) (b j) w)) =
      β i (Ψ (φ y) (b j) w) * (N⁻¹ * b.coord j (u (φ y)))
    ring
  have h2 (i) : ∃ v : M → ℝ, (MetricBundle.trivial T ℝ).IsSmooth v ∧
      ∀ y ∉ S, v y = ψ y • s i y := by
    classical
    refine hS.exists_isSmooth_of_orderSize (fun y hy => ?_) fun m K hK => ?_
    · by_cases hyψ : y ∈ tsupport ψ
      · exact ψ.contMDiff.contMDiffAt.smul (hs ⟨hψ hyψ, hy⟩ i)
      · refine MetricBundle.isSmoothAt_trivial.2
          ((contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_)
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hyψ] with z hz
        rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
    · have h3 (j) : (MetricBundle.trivial T ℝ).IsSmooth fun y => if j = i then ψ y else 0 := by
        by_cases hj : j = i
        · simpa [hj] using MetricBundle.isSmooth_trivial.2 ψ.contMDiff
        · simpa [hj] using MetricBundle.isSmooth_trivial.2 (contMDiff_const (c := (0 : ℝ)))
      obtain ⟨C, hC⟩ := MetricBundle.exists_orderSize_sum_le (F := MetricBundle.trivial T ℝ)
        (hOo.sdiff hS.isClosed) ψ.hasCompactSupport.isCompact (fun i y hy => hs1 hy i)
        (fun i y hy => (hs hy i).mdifferentiableAt (by simp))
        (fun i j => MetricBundle.isSmooth_pullForm hP (hΛ i j)) (fun i μ y hy => hsd hy i μ)
        (MetricBundle.trivial T ℝ).isParallelPairing_smul h3 m
      refine ⟨C, fun y hy hyS => ?_⟩
      by_cases hyψ : y ∈ tsupport ψ
      · refine le_of_eq_of_le ?_ (hC y hyψ ⟨hψ hyψ, hyS⟩)
        refine congrArg (fun f => (MetricBundle.trivial T ℝ).orderSize m f y) (funext fun z => ?_)
        simp [ite_mul]
      · rw [MetricBundle.orderSize_eq_zero_of_notMem_tsupport]
        · exact zero_le
        · exact fun h => hyψ (tsupport_smul_subset_left _ _ h)
  choose v hv hvs using h2
  refine ⟨fun z => N • ∑ i, v i (φ.symm z) • b i, ?_⟩
  have h3 : Tendsto φ.symm (𝓝 (φ c)) (𝓝 c) := by
    have h4 := continuousAt_extChartAt_symm (I := I) c
    rwa [ContinuousAt, extChartAt_to_inv] at h4
  filter_upwards [h3.eventually (ψ.eventuallyEq_one.and (hOo.eventually_mem hcO)),
    (isOpen_extChartAt_target (I := I) c).mem_nhds (mem_extChartAt_target c)] with z hz hzt
  have h4 : φ (φ.symm z) = z := φ.right_inv hzt
  refine ⟨contDiffAt_const.smul (ContDiffAt.sum fun i _ => ContDiffAt.smul ?_ contDiffAt_const),
    fun hzS => ?_⟩
  · exact (((MetricBundle.isSmooth_trivial.1 (hv i)).contMDiffAt).comp z
      ((contMDiffOn_extChartAt_symm c).contMDiffAt ((isOpen_extChartAt_target c).mem_nhds
        hzt))).contDiffAt
  · have h5 (i) : v i (φ.symm z) = N⁻¹ * b.coord i (u z) := by
      rw [hvs i _ hzS, hz.1, Pi.one_apply, one_smul]
      exact congrArg (fun z => N⁻¹ * β i (u z)) h4
    simp only [h5, mul_smul, ← Finset.smul_sum, smul_inv_smul₀ hN.ne']
    exact (b.sum_repr (u z)).symm

end FurtherProofs.InstantonKnot
