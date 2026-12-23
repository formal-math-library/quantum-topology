/-
Multiplication of square integrable functions by a smooth family of functions.
-/
import Canon.Geometry.Manifold.DifferentialOperator.SobolevSection
import Canon.Lemmas.FurtherTheory.Faithful.Frames.SmoothFamily
import Canon.Lemmas.FloerAnalysis.TR.Superposition

/-!
# Multiplication by smooth families

On a closed manifold the multiplication of square integrable functions by the members of a smooth
family of functions depends smoothly on the parameter, in the operator norm.

## Main results

* `FurtherTheory.Faithful.IsSmoothFamily.exists_contDiffAt`: into the bounded functions.
* `FurtherTheory.Faithful.IsSmoothFamily.exists_contDiffAt_mul`: the multiplications.
-/

open Bundle Set Filter Metric EllipticPatch Manifold MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology BoundedContinuousFunction

noncomputable section

namespace FurtherTheory.Faithful

universe u v

variable {n : ℕ} {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {O : Set Y}
  {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The members of a smooth family near one parameter as a family over a ball. -/
theorem IsSmoothFamily.isSmoothFibreFamily [FiniteDimensional ℝ Y] [CompactSpace M] {u : Y → M → W}
    (hu : IsSmoothFamily n O u) {y₀ : Y} {r : ℝ} (hr : ball y₀ r ⊆ O) :
    IsSmoothFibreFamily (fun (x : M) (v : Y) => u (y₀ + v) x) r := by
  have hmem : ∀ v ∈ ball (0 : Y) r, y₀ + v ∈ O := fun v hv => hr (by simpa using hv)
  have hloc : ∀ P : Patch n M, ContDiffOn ℝ ∞ (fun z : (Fin n → ℝ) × Y =>
      u (y₀ + z.2) (P.chart.symm z.1)) (P.chart.target ×ˢ ball 0 r) := fun P =>
    (hu.contDiffOn_patch P).comp (f := fun z : (Fin n → ℝ) × Y => (y₀ + z.2, z.1))
      ((contDiff_const.add contDiff_snd).prodMk contDiff_fst).contDiffOn
      fun z hz => ⟨hmem _ hz.2, hz.1⟩
  refine .of_static (fun x => ?_) (fun k => ?_)
    ⟨univ, isCompact_univ, fun x => ⟨x, mem_univ _, rfl⟩⟩
  · obtain ⟨P, hx, -⟩ := exists_patch (n := n) x univ_mem
    have h := (hloc P).comp (contDiff_prodMk_right (P.chart x)).contDiffOn
      fun v hv => ⟨P.chart.map_source hx, hv⟩
    simpa only [Function.comp_def, P.chart.left_inv hx] using h
  · rintro ⟨x, v⟩ ⟨-, hv⟩
    obtain ⟨P, hx, -⟩ := exists_patch (n := n) x univ_mem
    have hS := P.chart.open_target.uniqueDiffOn (𝕜 := ℝ)
    have hball : UniqueDiffOn ℝ (ball (0 : Y) r) := isOpen_ball.uniqueDiffOn
    have hc : ContinuousOn (fun z : M × Y =>
        (iteratedFDerivWithin ℝ k (fun z : (Fin n → ℝ) × Y => u (y₀ + z.2) (P.chart.symm z.1))
          (P.chart.target ×ˢ ball 0 r) (P.chart z.1, z.2)).compContinuousLinearMap
            fun _ => ContinuousLinearMap.inr ℝ (Fin n → ℝ) Y) (P.chart.source ×ˢ ball 0 r) :=
      (ContinuousMultilinearMap.compContinuousLinearMapL
        fun _ : Fin k => ContinuousLinearMap.inr ℝ (Fin n → ℝ) Y).continuous.comp_continuousOn
        (((hloc P).continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
          (hS.prod hball)).comp
            ((P.chart.continuousOn.comp continuousOn_fst fun z hz => hz.1).prodMk continuousOn_snd)
              fun z hz => ⟨P.chart.map_source hz.1, hz.2⟩)
    have hop : P.chart.source ×ˢ ball (0 : Y) r ∈ 𝓝 (x, v) :=
      (P.chart.open_source.prod isOpen_ball).mem_nhds ⟨hx, hv⟩
    refine ((hc.continuousAt hop).congr ?_).continuousWithinAt
    filter_upwards [hop] with z hz
    rw [← iteratedFDerivWithin_of_isOpen k isOpen_ball hz.2]
    have h := iteratedFDerivWithin_section hS hball (hloc P) k (P.chart.map_source hz.1) hz.2
    simp only [P.chart.left_inv hz.1] at h
    exact h.symm

/-- Near every parameter a smooth family is a smooth map into the bounded continuous maps. -/
theorem IsSmoothFamily.exists_contDiffAt [FiniteDimensional ℝ Y] [CompactSpace M] (hO : IsOpen O)
    {u : Y → M → W} (hu : IsSmoothFamily n O u) {y₀ : Y} (hy₀ : y₀ ∈ O) :
    ∃ C : Y → M →ᵇ W, ContDiffAt ℝ ∞ C y₀ ∧ ∀ᶠ y in 𝓝 y₀, ∀ x, C y x = u y x := by
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO y₀ hy₀
  have hg := hu.isSmoothFibreFamily hrO
  let K : Y →L[ℝ] M →ᵇ Y := LinearMap.mkContinuous
    { toFun := BoundedContinuousFunction.const M
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun v => by
        rw [one_mul]
        exact BoundedContinuousFunction.norm_const_le v
  have hK : ∀ y ∈ ball y₀ r, ‖K (y - y₀)‖ < r := fun y hy =>
    (BoundedContinuousFunction.norm_const_le (y - y₀)).trans_lt (by rwa [← dist_eq_norm])
  refine ⟨fun y => fibreMap (fun (x : M) (v : Y) => u (y₀ + v) x) (K (y - y₀)), ?_, ?_⟩
  · refine ContDiffAt.comp (g := fibreMap fun (x : M) (v : Y) => u (y₀ + v) x) y₀ ?_
      (K.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
    exact (contDiffOn_fibreMap hg).contDiffAt (isOpen_ball.mem_nhds (by simpa using hr))
  · filter_upwards [ball_mem_nhds y₀ hr] with y hy x
    rw [hg.fibreMap_apply (hK y hy)]
    show u (y₀ + (y - y₀)) x = u y x
    rw [add_sub_cancel]

variable {𝕜 : Type u} [RCLike 𝕜] {W' : Type u} [NormedAddCommGroup W'] [NormedSpace ℝ W']
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

set_option maxSynthPendingDepth 3 in
/-- The application of the members of a smooth family of linear maps to square integrable
functions is smooth in the operator norm. -/
theorem IsSmoothFamily.exists_contDiffAt_fibreMul [FiniteDimensional ℝ Y] (hO : IsOpen O)
    (μ : Measure M) {A : Y → M → W →L[ℝ] W'} (hA : IsSmoothFamily n O A) {y₀ : Y} (hy₀ : y₀ ∈ O) :
    ∃ R : Y → Lp W 2 μ →L[ℝ] Lp W' 2 μ,
      ContDiffAt ℝ ∞ R y₀ ∧ ∀ᶠ y in 𝓝 y₀, ∀ f, R y f =ᵐ[μ] fun x => A y x (f x) := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨C, hC, hCe⟩ := hA.exists_contDiffAt hO hy₀
  refine ⟨fun y => fibreMul μ 2 (C y), (ContinuousLinearMap.contDiff
    (fibreMul (V := W) (U := W') μ 2)).contDiffAt.comp y₀ hC, ?_⟩
  filter_upwards [hCe] with y hy f
  filter_upwards [coeFn_fibreMul (μ := μ) (p := 2) (C y) f] with x hx
  rw [hx, hy]

/-- The multiplication of square integrable functions by the members of a smooth family is smooth
in the operator norm. -/
theorem IsSmoothFamily.exists_contDiffAt_mul [FiniteDimensional ℝ Y] (hO : IsOpen O)
    (μ : Measure M) {c : Y → M → 𝕜} (hc : IsSmoothFamily n O c) {y₀ : Y} (hy₀ : y₀ ∈ O) :
    ∃ R : Y → Lp 𝕜 2 μ →L[ℝ] Lp 𝕜 2 μ,
      ContDiffAt ℝ ∞ R y₀ ∧ ∀ᶠ y in 𝓝 y₀, ∀ f, R y f =ᵐ[μ] fun x => c y x * f x :=
  IsSmoothFamily.exists_contDiffAt_fibreMul hO μ
    (A := fun y x => ContinuousLinearMap.mul ℝ 𝕜 (c y x))
    ((ContinuousLinearMap.mul ℝ 𝕜).contDiff.contMDiff.comp_contMDiffOn hc) hy₀

end FurtherTheory.Faithful

end
