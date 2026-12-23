/-
The maximum principle for sections of metric bundles.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.Weitzenbock

/-!
# The maximum principle for sections

The length of a section `f` with `|f|⁴ ≤ Δ |f|² + A |f|²` is bounded on compact sets by a constant
that does not depend on the section.

## Main results

* `FurtherProofs.MonopoleKnot.sq_mul_le_of_isLocalMax`: the inequality at a maximum of the product
  with a cut-off function.
* `FurtherProofs.MonopoleKnot.exists_norm_sq_le`: the bound near a point.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Cut-off functions near a point. -/
theorem exists_cutoff {K : Set M} {x : M} (hx : K ∈ 𝓝 x) :
    ∃ (θ : M → ℝ) (Q : Set M), IsCompact Q ∧ Q ⊆ K ∧ (∀ y ∈ Q, ContMDiffAt I 𝓘(ℝ) ∞ θ y) ∧
      IsOpen (Function.support θ) ∧ Function.support θ ⊆ Q ∧ ∀ᶠ y in 𝓝 x, θ y = 1 := by
  have h1 : (extChartAt I x).symm ⁻¹' K ∈ 𝓝[range I] extChartAt I x x := by
    refine mem_nhdsWithin_of_mem_nhds ((continuousAt_extChartAt_symm x).preimage_mem_nhds ?_)
    rwa [extChartAt_to_inv x]
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhdsWithin_range_basis (I := I) (c := x)).mem_iff.1 h1
  refine ⟨f, _, f.isCompact_symm_image_closedBall, image_subset_iff.2 hf, fun y hy => ?_,
    f.isOpen_support, ?_, f.eventuallyEq_one⟩
  · have hy' : y ∈ (chartAt H x).source := by
      obtain ⟨p, hp, rfl⟩ := hy
      rw [← extChartAt_source I]
      exact (extChartAt I x).map_target (f.closedBall_subset hp)
    refine ContMDiffAt.congr_of_eventuallyEq ?_ (f.eqOn_source.eventuallyEq_of_mem
      ((chartAt H x).open_source.mem_nhds hy'))
    exact f.contDiffAt.contMDiffAt.comp _ (contMDiffAt_extChartAt' hy')
  · rw [f.support_eq_symm_image]
    exact image_mono (inter_subset_inter_left _ Metric.ball_subset_closedBall)

variable {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The inequality at a maximum** of the product with a cut-off function. -/
theorem sq_mul_le_of_isLocalMax [BoundarylessManifold I M] {F : MetricBundle T V} {f : M → V}
    {θ : M → ℝ} {x : M} (hf : F.IsSmoothAt f x) (hθ : ContMDiffAt I 𝓘(ℝ) ∞ θ x)
    (hx : IsLocalMax (fun y => ‖θ y • f y‖ ^ 2) x) :
    θ x ^ 2 * (2 * ⟪laplacian F f x, f x⟫) ≤
      (6 * ‖(MetricBundle.trivial T ℝ).gradient θ x‖ ^ 2 +
        2 * (|θ x| * ‖laplacian (MetricBundle.trivial T ℝ) θ x‖)) * ‖f x‖ ^ 2 := by
  have hs := MetricBundle.IsSmoothAt.smul hθ hf
  have hw : (MetricBundle.trivial T ℝ).IsSmoothAt (fun y => ‖θ y • f y‖ ^ 2) x := by
    have h := F.isParallelPairing_inner.isSmoothAt hs hs
    simpa only [innerₗ_apply_apply, real_inner_self_eq_norm_sq] using h
  have h1 := laplacian_nonpos (T := T) (MetricBundle.isSmoothAt_trivial.1 hw) hx
  rw [laplacian_norm_sq hs, laplacian_smul hθ hf, PiLp.norm_sq_eq_of_L2] at h1
  set Δ := laplacian F f x
  set l := laplacian (MetricBundle.trivial T ℝ) θ x
  have h2 (i : Fin n) : 0 ≤ ‖F.gradient (fun y => θ y • f y) x i‖ ^ 2 +
      2 * θ x * frameDeriv T.frame i θ x * ⟪F.deriv i f x, f x⟫ +
        3 * frameDeriv T.frame i θ x ^ 2 * ‖f x‖ ^ 2 := by
    have h := sq_nonneg ‖θ x • F.deriv i f x + (2 * frameDeriv T.frame i θ x) • f x‖
    rw [MetricBundle.gradient_apply, MetricBundle.deriv_smul (hθ.mdifferentiableAt (by simp))
      hf.isDiffAt, norm_add_sq_real]
    rw [norm_add_sq_real] at h
    simp only [norm_smul, mul_pow, real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs,
      sq_abs, real_inner_comm (F.deriv i f x)] at h ⊢
    nlinarith
  have h3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h2 i
  have h4 : ‖(MetricBundle.trivial T ℝ).gradient θ x‖ ^ 2 =
      ∑ i, frameDeriv T.frame i θ x ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [MetricBundle.deriv_trivial]
  simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← h4] at h3
  simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, sum_inner,
    real_inner_self_eq_norm_sq] at h1
  have h5 : -(θ x * l) ≤ |θ x| * ‖l‖ := by
    rw [Real.norm_eq_abs, ← abs_mul]
    exact neg_le_abs _
  have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖f x‖)
  nlinarith

/-- The bound of a section `f` with `|f|⁴ ≤ Δ |f|² + A |f|²` at the points where a cut-off function
is one. -/
theorem norm_sq_le_of_cutoff [BoundarylessManifold I M] {F : MetricBundle T V} {f : M → V}
    {θ : M → ℝ} {Q : Set M} (hQ : IsCompact Q) (hθ : ∀ y ∈ Q, ContMDiffAt I 𝓘(ℝ) ∞ θ y)
    (ho : IsOpen (Function.support θ)) (hθQ : Function.support θ ⊆ Q) {A C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ y ∈ Q, θ y ^ 2 * A + 6 * ‖(MetricBundle.trivial T ℝ).gradient θ y‖ ^ 2 +
      2 * (|θ y| * ‖laplacian (MetricBundle.trivial T ℝ) θ y‖) ≤ C)
    (hf : ∀ z ∈ Q, F.IsSmoothAt f z ∧
      ‖f z‖ ^ 4 ≤ 2 * ⟪laplacian F f z, f z⟫ + A * ‖f z‖ ^ 2) {y : M} (hy : θ y = 1) :
    ‖f y‖ ^ 2 ≤ C := by
  have hyQ : y ∈ Q := hθQ (by simp [hy])
  have hc : ContinuousOn (fun z => ‖θ z • f z‖ ^ 2) Q := fun z hz =>
    ((MetricBundle.IsSmoothAt.smul (hθ z hz) (hf z hz).1).continuousAt_norm.pow
      2).continuousWithinAt
  obtain ⟨q, hq, hm⟩ := hQ.exists_isMaxOn ⟨y, hyQ⟩ hc
  have h2 : ‖f y‖ ^ 2 ≤ ‖θ q • f q‖ ^ 2 := by
    have h := hm hyQ
    simpa [hy] using h
  refine h2.trans ?_
  by_cases h0 : θ q • f q = 0
  · rwa [h0, norm_zero, zero_pow two_ne_zero]
  obtain ⟨hθ0, hf0⟩ := smul_ne_zero_iff.1 h0
  have h3 := sq_mul_le_of_isLocalMax (hf q hq).1 (hθ q hq)
    (Filter.eventually_of_mem (ho.mem_nhds hθ0) fun z hz => hm (hθQ hz))
  have h4 := mul_le_mul_of_nonneg_left (hf q hq).2 (sq_nonneg (θ q))
  have h5 : 0 < ‖f q‖ ^ 2 := by positivity
  refine le_of_mul_le_mul_right (a := ‖f q‖ ^ 2) ?_ h5
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb q hq) h5.le)
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  nlinarith

/-- **The a priori bound near a point** of all sections `f` with `|f|⁴ ≤ Δ |f|² + A |f|²`. -/
theorem exists_norm_sq_le [BoundarylessManifold I M] (T : MetricFrame I M n) {K : Set M} {x : M}
    (hx : K ∈ 𝓝 x) (A : ℝ) : ∃ C, ∀ᶠ y in 𝓝 x, ∀ (F : MetricBundle T V) (f : M → V),
      (∀ z ∈ K, F.IsSmoothAt f z ∧
        ‖f z‖ ^ 4 ≤ 2 * ⟪laplacian F f z, f z⟫ + A * ‖f z‖ ^ 2) → ‖f y‖ ^ 2 ≤ C := by
  obtain ⟨θ, Q, hQ, hQK, hθ, ho, hθQ, h1⟩ := exists_cutoff (I := I) hx
  set b : M → ℝ := fun y => θ y ^ 2 * A + 6 * ‖(MetricBundle.trivial T ℝ).gradient θ y‖ ^ 2 +
    2 * (|θ y| * ‖laplacian (MetricBundle.trivial T ℝ) θ y‖)
  have hb : ContinuousOn b Q := fun y hy => by
    have h : (MetricBundle.trivial T ℝ).IsSmoothAt θ y := hθ y hy
    have h2 := h.gradient.continuousAt_norm
    have h3 := (isSmoothAt_laplacian h).continuousAt_norm
    have h4 := (hθ y hy).continuousAt
    exact (((h4.pow 2).mul_const A).add ((h2.pow 2).const_mul 6)
      |>.add ((h4.abs.mul h3).const_mul 2)).continuousWithinAt
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn hb
  exact ⟨C, h1.mono fun y hy F f hf => norm_sq_le_of_cutoff hQ hθ ho hθQ
    ((norm_nonneg _).trans (hC y (hθQ (by simp [hy]))))
    (fun z hz => (le_abs_self _).trans (hC z hz)) (fun z hz => hf z (hQK hz)) hy⟩

end FurtherProofs.MonopoleKnot
