/-
The velocity of a chord.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.Push
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.MaurerCartan
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The velocity of a chord

A point of a manifold moves along a straight line of a chart and is pushed away from a plane of
another chart. Its velocity at the start is continuous and is not opposite to the velocity without
the push.

## Main definitions

* `liftPoint`: the moving point.

## Main results

* `tendsto_slope_of_chart`: slopes of functions in terms of slopes of a chart.
* `IsPush.exists_chordVelocity`: the velocity of the pushed moving point.
-/

open Set Metric Filter Function Topology Manifold3.KKT
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {w w' φ ψ : OpenPartialHomeomorph M VecThree} {q₀ : M}

/-- The slope of a function on a manifold between two points which approach a third one, in terms of
the slope of a chart. -/
theorem tendsto_slope_of_chart (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hq₀ : q₀ ∈ ψ.source)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : M → F}
    (hK : ContMDiffAt (𝓡 3) 𝓘(ℝ, F) 1 K q₀) {ι : Type*} {l : Filter ι} {s : ι → ℝ} {a b : ι → M}
    (ha : Tendsto a l (𝓝 q₀)) (hb : Tendsto b l (𝓝 q₀)) {X : VecThree}
    (hX : Tendsto (fun i => (s i)⁻¹ • (ψ (a i) - ψ (b i))) l (𝓝 X)) :
    Tendsto (fun i => (s i)⁻¹ • (K (a i) - K (b i))) l
      (𝓝 (fderiv ℝ (K ∘ ψ.symm) (ψ q₀) X)) := by
  have h1 : ContDiffAt ℝ 1 (K ∘ ψ.symm) (ψ q₀) := by
    rw [← contMDiffAt_iff_contDiffAt]
    refine ContMDiffAt.comp (ψ q₀) (by rwa [ψ.left_inv hq₀]) ?_
    exact ((contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt
      (ψ.open_target.mem_nhds (ψ.map_source hq₀))).of_le (by simp)
  have h2 := tendsto_slope_of_hasStrictFDerivAt (h1.hasStrictFDerivAt one_ne_zero)
    ((ψ.continuousAt hq₀).tendsto.comp ha) ((ψ.continuousAt hq₀).tendsto.comp hb) hX
  refine h2.congr' ?_
  filter_upwards [ha.eventually (ψ.open_source.eventually_mem hq₀),
    hb.eventually (ψ.open_source.eventually_mem hq₀)] with i hai hbi
  simp only [comp_apply, ψ.left_inv hai, ψ.left_inv hbi]

/-- Changes of charts have invertible derivatives. -/
theorem injective_fderiv_chartChange (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hφq : q₀ ∈ φ.source) (hψq : q₀ ∈ ψ.source) :
    Injective (fderiv ℝ (φ ∘ ψ.symm) (ψ q₀)) := by
  have hd : ∀ {φ ψ : OpenPartialHomeomorph M VecThree}, φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M →
      ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M → q₀ ∈ φ.source → q₀ ∈ ψ.source →
        DifferentiableAt ℝ (φ ∘ ψ.symm) (ψ q₀) := fun {φ ψ} hφ hψ hφq hψq => by
    have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ (ψ.symm (ψ q₀)) := by
      rw [ψ.left_inv hψq]
      exact (contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds hφq)
    have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ.symm (ψ q₀) :=
      (contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt
        (ψ.open_target.mem_nhds (ψ.map_source hψq))
    exact (contMDiffAt_iff_contDiffAt.1 (h1.comp (ψ q₀) h2)).differentiableAt (by simp)
  have h1 : (φ ∘ ψ.symm) (ψ q₀) = φ q₀ := congrArg φ (ψ.left_inv hψq)
  have h2 : (ψ ∘ φ.symm) ∘ (φ ∘ ψ.symm) =ᶠ[𝓝 (ψ q₀)] id := by
    filter_upwards [(ψ.continuousAt_symm (ψ.map_source hψq)).eventually
      (by rw [ψ.left_inv hψq]; exact φ.open_source.eventually_mem hφq),
      ψ.open_target.eventually_mem (ψ.map_source hψq)] with x hx hx'
    simp only [comp_apply, φ.left_inv hx, ψ.right_inv hx', id]
  have h3 := fderiv_comp (ψ q₀) (h1.symm ▸ hd hψ hφ hψq hφq) (hd hφ hψ hφq hψq)
  rw [h2.fderiv_eq, fderiv_id] at h3
  exact LeftInverse.injective (g := fderiv ℝ (ψ ∘ φ.symm) ((φ ∘ ψ.symm) (ψ q₀))) fun x =>
    (congrArg (fun L : VecThree →L[ℝ] VecThree => L x) h3).symm

/-- The point `q` moves along a straight line of the chart `w`. -/
noncomputable def liftPoint (w : OpenPartialHomeomorph M VecThree) (u : VecThree) (x : ℝ × M) : M :=
  w.symm (w x.2 + x.1 • u)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The moving point starts at its place. -/
theorem tendsto_liftPoint (hq₀ : q₀ ∈ w.source) (u : VecThree) {l : Filter (ℝ × M)}
    (hl : l ≤ 𝓝 (0, q₀)) : Tendsto (liftPoint w u) l (𝓝 q₀) := by
  have h1 : ContinuousAt (fun x : ℝ × M => w x.2 + x.1 • u) (0, q₀) :=
    ((w.continuousAt hq₀).comp continuousAt_snd).add (continuousAt_fst.smul continuousAt_const)
  have h3 := (w.continuousAt_symm (w.map_source hq₀)).tendsto
  rw [w.left_inv hq₀] at h3
  refine (h3.comp ?_).mono_left hl
  have h4 := h1.tendsto
  simpa using h4

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The velocity of the moving point in its chart. -/
theorem tendsto_slope_liftPoint (hq₀ : q₀ ∈ w.source) (u : VecThree) {l : Filter (ℝ × M)}
    (hl : l ≤ 𝓝 (0, q₀)) (hl0 : ∀ᶠ x in l, 0 < x.1) :
    Tendsto (fun x : ℝ × M => x.1⁻¹ • (w (liftPoint w u x) - w x.2)) l (𝓝 u) := by
  have h1 : ContinuousAt (fun x : ℝ × M => w x.2 + x.1 • u) (0, q₀) :=
    ((w.continuousAt hq₀).comp continuousAt_snd).add (continuousAt_fst.smul continuousAt_const)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hl0, hl (h1.eventually (w.open_target.eventually_mem
    (show w q₀ + (0 : ℝ) • u ∈ w.target by simpa using w.map_source hq₀)))] with x hx0 hx
  rw [liftPoint, w.right_inv hx, add_sub_cancel_left, inv_smul_smul₀ hx0.ne']

/-- **The velocity of a pushed moving point.** It is not opposite to the velocity without the push.
-/
theorem IsPush.exists_chordVelocity {κ : M → ℝ} {C : ℝ} (h : IsPush φ κ C)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hw : w ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hw' : w' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hwq : q₀ ∈ w.source) (hwq' : q₀ ∈ w'.source)
    {u : VecThree} (hu : u ≠ 0) {l : Filter (ℝ × M)} [l.NeBot] (hl : l ≤ 𝓝 (0, q₀))
    (hl0 : ∀ᶠ x in l, 0 < x.1) :
    ∃ Z, Tendsto (fun x : ℝ × M => x.1⁻¹ • (w (pushPoint φ κ C x.2 (liftPoint w' u x)) - w x.2)) l
      (𝓝 Z) ∧ ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • fderiv ℝ (w ∘ w'.symm) (w' q₀) u + t • Z ≠ 0 := by
  have hq : Tendsto (fun x : ℝ × M => x.2) l (𝓝 q₀) := (continuous_snd.tendsto (0, q₀)).mono_left hl
  have hz := tendsto_liftPoint hwq' u hl
  have hu' := tendsto_slope_liftPoint hwq' u hl hl0
  have hat : ∀ {ψ : OpenPartialHomeomorph M VecThree}, ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M →
      q₀ ∈ ψ.source → ContMDiffAt (𝓡 3) (𝓡 3) 1 ψ q₀ := fun {ψ} hψ hψq =>
    ((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt (ψ.open_source.mem_nhds hψq)).of_le (by simp)
  have h0 := tendsto_slope_of_chart hw' hwq' (hat hw hwq) hz hq hu'
  by_cases hφq : q₀ ∈ φ.source
  · have h1 := tendsto_slope_of_chart hw' hwq' (hat hφ hφq) hz hq hu'
    have h2 := h.tendsto_slope hφq hl0 hq hz h1
    have hy : Tendsto (fun x : ℝ × M => pushPoint φ κ C x.2 (liftPoint w' u x)) l (𝓝 q₀) := by
      have h3 := (h.continuous_pushPoint.tendsto (q₀, q₀)).comp (hq.prodMk_nhds hz)
      rwa [pushPoint_self] at h3
    have h3 := tendsto_slope_of_chart hφ hφq (hat hw hwq) hy hq h2
    have h4 := tendsto_slope_of_chart hφ hφq (hat hw hwq) hz hq h1
    refine ⟨_, h3, fun t ht => ?_⟩
    have h5 := (map_ne_zero_iff _ (injective_fderiv_chartChange hφ hw' hφq hwq')).2 hu
    rw [tendsto_nhds_unique h0 h4]
    generalize fderiv ℝ (φ ∘ w'.symm) (w' q₀) u = X at h5
    have h6 : ‖t • (C * κ q₀ * κ q₀ * ‖X‖ * φ q₀ 0) • (EuclideanSpace.single 0 1 : VecThree)‖
        < ‖X‖ := by
      have h9 : C * (κ q₀ * κ q₀) * |φ q₀ 0| ≤ 1 / 4 := by
        by_cases hκ : κ q₀ = 0
        · norm_num [hκ]
        · have h10 := mul_le_of_le_one_left (mul_nonneg h.nonneg (abs_nonneg (φ q₀ 0)))
            (mul_le_one₀ (h.mem_Icc q₀).2 (h.mem_Icc q₀).1 (h.mem_Icc q₀).2)
          linarith [h.mul_abs_le q₀ hκ]
      have h10 : C * κ q₀ * κ q₀ * ‖X‖ * |φ q₀ 0| = C * (κ q₀ * κ q₀) * |φ q₀ 0| * ‖X‖ := by ring
      have h11 : 0 < ‖X‖ := norm_pos_iff.2 h5
      rw [norm_smul, norm_smul, PiLp.norm_single, norm_one, mul_one, norm_mul,
        Real.norm_of_nonneg ht.1, Real.norm_eq_abs (φ q₀ 0), Real.norm_of_nonneg (by
          have := h.nonneg; have := (h.mem_Icc q₀).1; positivity), h10]
      refine (mul_le_of_le_one_left (by
        have := h.nonneg; have := (h.mem_Icc q₀).1; positivity) ht.2).trans_lt ?_
      nlinarith
    have h7 : ∀ R : VecThree, (1 - t) • fderiv ℝ (w ∘ φ.symm) (φ q₀) X +
        t • fderiv ℝ (w ∘ φ.symm) (φ q₀) (X + R) = fderiv ℝ (w ∘ φ.symm) (φ q₀) (X + t • R) :=
      fun R => by
        simp only [map_add, map_smul]
        module
    rw [h7]
    refine (map_ne_zero_iff _ (injective_fderiv_chartChange hw hφ hwq hφq)).2 fun h8 => ?_
    have h9 := congrArg norm (eq_neg_of_add_eq_zero_left h8)
    rw [norm_neg] at h9
    exact h6.ne h9.symm
  · refine ⟨_, h0.congr' ?_, fun t ht => ?_⟩
    · filter_upwards [hq.eventually (h.eventually_eq_zero hφq)] with x hx
      rw [pushPoint_eq_self (Or.inl hx)]
    · rw [← add_smul, sub_add_cancel, one_smul]
      exact (map_ne_zero_iff _ (injective_fderiv_chartChange hw hw' hwq hwq')).2 hu

end FurtherProofs.KuperbergFramed
