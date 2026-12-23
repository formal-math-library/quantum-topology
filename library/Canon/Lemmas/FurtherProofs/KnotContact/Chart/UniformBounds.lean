/-
Inverses, increments and functions of two points for families with uniformly bounded derivatives.
-/
import Canon.Lemmas.FloerAnalysis.REG.BoundedDerivs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# More on families with uniformly bounded derivatives

## Main results

* `FloerAnalysis.HasUniformDerivBounds.inverse`: the inverses of uniformly invertible linear maps.
* `FloerAnalysis.HasUniformDerivBounds.exists_norm_sub_le`: increments along segments.
* `FloerAnalysis.HasUniformDerivBounds.exists_norm_le_of_diagonal`: functions of two points that
  vanish when the points are equal.
-/

open Set Metric
open scoped ContDiff Topology

namespace FloerAnalysis.HasUniformDerivBounds

section Inverse

variable {ι X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {n : ℕ∞} {f : ι → X → E →L[ℝ] F} {s : Set X} {c : ℝ}

/-- The inverses of a uniformly invertible family of linear maps have uniform bounds. -/
theorem inverse (h : HasUniformDerivBounds n f s) (hs : UniqueDiffOn ℝ s) (hc : 0 < c)
    (hf : ∀ i, ∀ x ∈ s, (f i x).IsInvertible ∧ ∀ v, c * ‖v‖ ≤ ‖f i x v‖) :
    HasUniformDerivBounds n (fun i x => (f i x).inverse) s := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun i => (IsEmpty.false i).elim, fun k _ => ⟨0, fun i => (IsEmpty.false i).elim⟩⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨fun i x hx => hx.elim, fun k _ => ⟨0, fun i x hx => hx.elim⟩⟩
  obtain ⟨e, -⟩ := (hf (Classical.arbitrary ι) x₀ hx₀).1
  obtain ⟨C, -, hC⟩ := h.exists_norm_le
  let K : Set (E →L[ℝ] F) := {P | ∀ v, c * ‖v‖ ≤ ‖P v‖} ∩ closedBall 0 C
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_left <| by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (by fun_prop)
  let U : Set (E →L[ℝ] F) := range fun e : E ≃L[ℝ] F => (e : E →L[ℝ] F)
  have hKU : K ⊆ U := fun P hP => by
    have h0 : Function.Injective P.toLinearMap := (injective_iff_map_eq_zero _).2 fun v hv => by
      have := hP.1 v
      rw [show P v = 0 from hv, norm_zero] at this
      exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this hc)
    exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq P.toLinearMap h0
      e.toLinearEquiv.finrank_eq).toContinuousLinearEquiv, rfl⟩
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK ContinuousLinearEquiv.isOpen hKU
  have h1 : ContDiffOn ℝ n (ContinuousLinearMap.inverse : (E →L[ℝ] F) → F →L[ℝ] E) U := by
    rintro _ ⟨e, rfl⟩
    exact (contDiffAt_map_inverse e).contDiffWithinAt
  exact (of_contDiffOn_isCompact (ι := ι) h1 ContinuousLinearEquiv.isOpen.uniqueDiffOn hL hLU
    interior_subset isOpen_interior.uniqueDiffOn).comp h isOpen_interior.uniqueDiffOn hs
      fun i x hx => hKL ⟨(hf i x hx).2, by simpa using hC i x hx⟩

end Inverse

variable {ι X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {s : Set X}

/-- A family with uniform bounds for the first derivatives is uniformly Lipschitz along segments. -/
theorem exists_norm_sub_le {f : ι → X → E} (h : HasUniformDerivBounds 1 f s) (hs : IsOpen s) :
    ∃ M ≥ 0, ∀ i, ∀ x y : X, segment ℝ x y ⊆ s → ‖f i y - f i x‖ ≤ M * ‖y - x‖ := by
  obtain ⟨M, hM0, hM⟩ := (h.fderivWithin (m := 0) hs.uniqueDiffOn le_rfl).exists_norm_le
  refine ⟨M, hM0, fun i x y hxy => ?_⟩
  refine (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le (f' := fderiv ℝ (f i))
    (fun z hz => ?_) (fun z hz => ?_) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  · exact (((h.1 i).differentiableOn (by simp)).differentiableAt
      (hs.mem_nhds (hxy hz))).hasFDerivAt.hasFDerivWithinAt
  · rw [← fderivWithin_of_isOpen hs (hxy hz)]
    exact hM i z (hxy hz)

/-- Functions of two points that vanish if the points are equal. -/
theorem exists_norm_le_of_diagonal {Γ : ι → X × X → E} (hs : IsOpen s)
    (h : HasUniformDerivBounds 2 Γ (s ×ˢ s)) (h0 : ∀ i, ∀ x ∈ s, Γ i (x, x) = 0) :
    ∃ M ≥ 0, ∀ i, ∀ x y : X, segment ℝ x y ⊆ s → ‖Γ i (x, y)‖ ≤ M * ‖y - x‖ ∧
      ∀ v w : X, ‖fderiv ℝ (Γ i) (x, y) (v, w)‖ ≤ M * (‖w - v‖ + ‖y - x‖ * ‖v‖) := by
  have hss := hs.prod hs
  obtain ⟨M, hM0, hM⟩ := (h.of_le one_le_two).exists_norm_sub_le hss
  have h1 := h.fderivWithin (m := 1) hss.uniqueDiffOn le_rfl
  obtain ⟨M', hM0', hM'⟩ := h1.exists_norm_le
  obtain ⟨M'', hM0'', hM''⟩ := h1.exists_norm_sub_le hss
  refine ⟨max M (max M' M''), hM0.trans (le_max_left _ _), fun i x y hxy => ?_⟩
  have hx := hxy (left_mem_segment ℝ x y)
  have hy := hxy (right_mem_segment ℝ x y)
  have h2 : segment ℝ (x, x) (x, y) ⊆ s ×ˢ s := by
    rw [← Prod.image_mk_segment_right]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hx, hxy hz⟩
  have h3 : ‖((x, y) : X × X) - (x, x)‖ = ‖y - x‖ := by simp
  refine ⟨?_, fun v w => ?_⟩
  · have := hM i _ _ h2
    rw [h0 i x hx, sub_zero, h3] at this
    exact this.trans (by gcongr; exact le_max_left _ _)
  · have h4 : fderiv ℝ (Γ i) (x, x) (v, v) = 0 := by
      have h5 := ((((h.1 i).differentiableOn (by simp)).differentiableAt
        (hss.mem_nhds ⟨hx, hx⟩)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).prodMk (hasFDerivAt_id x))).congr_of_eventuallyEq
            (f₁ := fun _ => 0) (Filter.eventually_of_mem (hs.mem_nhds hx) fun z hz =>
              (h0 i z hz).symm)
      exact congrArg (· v) (h5.unique (hasFDerivAt_const 0 x))
    have h5 := hM'' i _ _ h2
    rw [h3, fderivWithin_of_isOpen hss ⟨hx, hy⟩, fderivWithin_of_isOpen hss ⟨hx, hx⟩] at h5
    have h6 := hM' i (x, y) ⟨hx, hy⟩
    rw [fderivWithin_of_isOpen hss ⟨hx, hy⟩] at h6
    have h7 : fderiv ℝ (Γ i) (x, y) (v, w) = fderiv ℝ (Γ i) (x, y) (0, w - v) +
        (fderiv ℝ (Γ i) (x, y) - fderiv ℝ (Γ i) (x, x)) (v, v) := by
      rw [sub_apply, h4, sub_zero, ← map_add]
      simp
    rw [h7, mul_add, ← mul_assoc]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine ((fderiv ℝ (Γ i) (x, y)).le_of_opNorm_le h6 _).trans ?_
      rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
      gcongr
      exact (le_max_left _ _).trans (le_max_right _ _)
    · refine (ContinuousLinearMap.le_of_opNorm_le _ h5 _).trans ?_
      rw [Prod.norm_mk, max_self]
      gcongr
      exact (le_max_right _ _).trans (le_max_right _ _)

end FloerAnalysis.HasUniformDerivBounds
