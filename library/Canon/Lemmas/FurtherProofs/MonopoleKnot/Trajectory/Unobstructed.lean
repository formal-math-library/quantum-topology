/-
Regular flow lines have no obstructions.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.SliceBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Obstruction

/-!
# Regular flow lines have no obstructions

An obstruction along a flow line is a decaying solution of the adjoint of the linearised equation.
If the linearised equation has a solution for the product of the obstruction with a bump function,
the scalar product of the two grows in time and tends to zero at both ends.  So the obstruction
vanishes.

## Main result

* `FurtherProofs.MonopoleKnot.IsRegularLine.eq_zero_of_isObstruction`: the theorem.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory MonopoleFloer Filter
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  [T2Space Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {x y : MonopoleFloer.Field Y} {z k : ℝ → MonopoleFloer.Field Y}

/-- The scalar product of an obstruction with a path of variations that converges tends to zero. -/
theorem IsObstruction.tendsto_fieldInner (hk : IsObstruction he u q z k) {l : Filter ℝ}
    (hl : l ≤ cocompact ℝ) {h : ℝ → MonopoleFloer.Field Y} (hh : ∀ t, IsSmoothField (h t))
    {w : MonopoleFloer.Field Y} (hw : IsSmoothField w) (h0 : TendsToField e l h w) :
    Tendsto (fun t => fieldInner e (k t) (h t)) l (𝓝 0) := by
  have h1 := (hk.tendsto_fieldNorm.mono_left hl).mul
    (((tendsToField_iff he hh hw).1 h0 0).add_const (fieldNorm e 0 w))
  rw [zero_mul] at h1
  refine squeeze_zero_norm (fun t => (abs_fieldInner_le he (isSmoothField_slice hk.smooth t)
    (hh t)).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))) h1
  simpa only [sub_add_cancel] using
    fieldNorm_add_le he 0 (x := h t - w) ⟨(hh t).1.sub hw.1, (hh t).2.sub hw.2⟩ hw

/-- **Regular flow lines have no obstructions.** -/
theorem IsRegularLine.eq_zero_of_isObstruction
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (hr : IsRegularLine he u q x y z) (hx : IsSmoothField x) (hy : IsSmoothField y)
    (hz : ∀ t, IsSmoothField (z t)) (hk : IsObstruction he u q z k) : k = 0 := by
  funext t₀
  have hn := contMDiff_direction he u hu hu0
  let χ : ContDiffBump t₀ := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨h, ⟨hh, ⟨f, hf, hf'⟩, g, hg, hg'⟩, hp⟩ := hr (fun t => χ t • k t)
    (isSmoothFamily_smul hk.smooth χ.contDiff) ⟨|t₀| + 2, fun t ht => by
      rw [χ.zero_of_le_dist (show (2 : ℝ) ≤ dist t t₀ by
        rw [Real.dist_eq]
        linarith [abs_sub_abs_le_abs_sub t t₀]), zero_smul]⟩
  have hks := isSmoothField_slice hk.smooth
  have hhs := isSmoothField_slice hh
  have h1 : ∀ t, HasDerivAt (fun s => fieldInner e (k s) (h s))
      (χ t * fieldInner e (k t) (k t)) t := fun t => by
    refine (hasDerivAt_fieldInner_path he hk.smooth hh t).congr_deriv ?_
    have h2 := congrFun hp t
    have hD := isSmoothField_fieldDerivative (isSmoothMap_gradient hn hq.smooth) (hz t) (hhs t)
    rw [hk.flow, fieldInner_fieldDerivative_gradient hu hu0 hq (hz t) (hks t) (hhs t), add_comm,
      ← fieldInner_add_right he (hks t)
        (isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hh 1) t) hD]
    refine (congrArg (fieldInner e (k t)) h2).trans ?_
    simp only [fieldInner, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, real_inner_smul_right,
      smul_eq_mul, mul_left_comm _ (χ t), ← Finset.mul_sum, ← mul_add, integral_const_mul]
  have h2 : Monotone fun t => fieldInner e (k t) (h t) := monotone_of_hasDerivAt_nonneg h1 fun t =>
    mul_nonneg χ.nonneg (fieldInner_self_nonneg _ _)
  have h3 := hk.tendsto_fieldInner (he := he) atBot_le_cocompact hhs
    (isSmoothField_orbitDirection hf hn hx) hf'
  have h4 := hk.tendsto_fieldInner (he := he) atTop_le_cocompact hhs
    (isSmoothField_orbitDirection hg hn hy) hg'
  have h5 : (fun t => fieldInner e (k t) (h t)) = fun _ => 0 := funext fun t =>
    le_antisymm (h2.ge_of_tendsto h4 t) (h2.le_of_tendsto h3 t)
  have h6 := h1 t₀
  rw [h5, χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), one_mul] at h6
  exact eq_zero_of_fieldInner_self he (hks t₀) (h6.unique (hasDerivAt_const t₀ (0 : ℝ)))

end FurtherProofs.MonopoleKnot
