/-
Long necks for other Riemannian metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Identification
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LateTime

/-!
# Long necks and change of the metric

Let the metrics on the halves of a manifold with a long neck be changed off the neck.  For the new
metrics the manifold has a long neck, too.  Its time stands still where the metrics change.

## Main definitions

* `FurtherProofs.InstantonKnot.LongNeck.IsHalfMetric X G G'`: on the left half the metric `G` is
  the metric `G'`, which is not changed on the neck.
* `FurtherProofs.InstantonKnot.LongNeck.stretch`: the neck for the new metrics.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' L n}
  {T'' : MetricFrame I'' R n} {s : L → ℝ} {s' : R → ℝ} {σ : M → ℝ} {r : ℝ}
  {G : T.Stretch} {G' : T'.Stretch} {G'' : T''.Stretch}

/-- Functions of the time with slope at most one, which stand still where the metric changes. -/
private theorem MetricFrame.IsNeckTime.stretch (h : T.IsNeckTime σ) {b b' : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) (hb' : ∀ t, HasDerivAt b (b' t) t) (hb1 : ∀ t, |b' t| ≤ 1)
    (hG : ∀ x, b' (σ x) ≠ 0 → G.toFun x = 1) : (T.stretch G).IsNeckTime fun x => b (σ x) where
  contMDiff := hb.comp_contMDiff h.contMDiff
  sum_sq_frameDeriv_le x := by
    have h1 (i : Fin n) : frameDeriv T.frame i (fun x => b (σ x)) x =
        b' (σ x) * frameDeriv T.frame i σ x := by
      rw [frameDeriv_comp_real (hb' _).differentiableAt (h.contMDiff.mdifferentiableAt (by simp)),
        (hb' _).deriv]
    rcases eq_or_ne (b' (σ x)) 0 with h0 | h0
    · simp [frameDeriv_stretch, h1, h0]
    · have h2 (i : Fin n) : frameDeriv (T.stretch G).frame i (fun x => b (σ x)) x =
          b' (σ x) * frameDeriv T.frame i σ x := by
        rw [frameDeriv_stretch, hG x h0]
        simp [Matrix.one_apply, h1]
      simp only [h2, mul_pow, ← Finset.mul_sum]
      exact mul_le_one₀ ((sq_le_one_iff_abs_le_one _).2 (hb1 _)) (by positivity)
        (h.sum_sq_frameDeriv_le x)

namespace LongNeck

/-- On the left half the metric `G` is the metric `G'`, which is not changed on the neck. -/
structure IsHalfMetric (X : LongNeck T' s T'' s' T r) (G : T.Stretch) (G' : T'.Stretch) :
    Prop where
  apply_eq {x : L} : s x < 2 * r → G.toFun (X.left x) = G'.toFun x
  eq_one {x : L} : 0 ≤ s x → G'.toFun x = 1

variable {X : LongNeck T' s T'' s' T r}

/-- The metric on the neck is not changed. -/
theorem IsHalfMetric.eq_one_of_mem (h : X.IsHalfMetric G G') {y : M} (hy : X.time y ∈ Ico (-r) r) :
    G.toFun y = 1 := by
  obtain ⟨h1, h2⟩ := X.apply_left_symm hy.2
  rw [← X.left.right_inv h1, h.apply_eq (by linarith [hy.2]), h.eq_one (by linarith [hy.1])]

/-- One half for other metrics. -/
private theorem isNeckHalf_stretch (h : X.IsHalfMetric G G') (hr : 2 < r) :
    (T'.stretch G').IsNeckHalf (T.stretch G) (X.left.restrOpen {x | s x < 2 * r - 2}
      (isOpen_lt X.isNeckTime_left.contMDiff.continuous continuous_const)) (fun x => lateTime (s x))
        (fun y => lateNeckTime (r - 2) (X.time y)) (r - 2) where
  toIsIdentification := by
    have h1 : (T'.stretch G').IsIdentification (T.stretch G) X.left :=
      X.isNeckHalf_left.toIsIdentification.stretch fun x hx => h.apply_eq (by
        rwa [X.isNeckHalf_left.source_eq] at hx)
    exact ⟨h1.contMDiffOn.mono inter_subset_left, h1.contMDiffOn_symm.mono inter_subset_left,
      fun i x hx => h1.mfderiv_frame i x hx.1⟩
  source_eq := by
    rw [OpenPartialHomeomorph.restrOpen_source, X.isNeckHalf_left.source_eq]
    ext x
    have h1 := lateTime_lt_iff (c := 2 * (r - 2)) (t := s x) (by linarith)
    exact ⟨fun hx => h1.2 (by linarith [show s x < 2 * r - 2 from hx.2]), fun hx =>
      have h2 := h1.1 hx
      ⟨show s x < 2 * r by linarith, show s x < 2 * r - 2 by linarith⟩⟩
  target_eq := by
    ext y
    have h1 := lateNeckTime_lt_iff (T := r - 2) (t := X.time y) (by linarith)
    refine Iff.trans ⟨fun hy => ?_, fun hy => ?_⟩ h1.symm
    · have h2 : X.time y < r := by
        have h3 : y ∈ X.left.target := hy.1
        rwa [X.isNeckHalf_left.target_eq] at h3
      have h3 : s (X.left.symm y) < 2 * r - 2 := hy.2
      rw [(X.apply_left_symm h2).2] at h3
      linarith
    · obtain ⟨h2, h3⟩ := X.apply_left_symm (y := y) (by linarith)
      refine ⟨h2, show s (X.left.symm y) < 2 * r - 2 from ?_⟩
      rw [h3]
      linarith
  apply_eq x hx := by
    have h1 := (lateTime_lt_iff (c := 2 * (r - 2)) (t := s x) (by linarith)).1 hx
    have h2 := X.isNeckHalf_left.apply_eq x (by linarith)
    show lateNeckTime (r - 2) (X.time (X.left x)) = _
    rw [h2, lateNeckTime_of_lt (by linarith)]
    ring_nf

/-- **The neck for other metrics**, which are not changed on the neck. -/
@[simps]
def stretch (h' : X.IsHalfMetric G G') (h'' : X.swap.IsHalfMetric G G'') (hr : 2 < r) :
    LongNeck (T'.stretch G') (fun x => lateTime (s x)) (T''.stretch G'') (fun x => lateTime (s' x))
      (T.stretch G) (r - 2) where
  left := X.left.restrOpen {x | s x < 2 * r - 2}
    (isOpen_lt X.isNeckTime_left.contMDiff.continuous continuous_const)
  right := X.right.restrOpen {x | s' x < 2 * r - 2}
    (isOpen_lt X.isNeckTime_right.contMDiff.continuous continuous_const)
  time y := lateNeckTime (r - 2) (X.time y)
  pos := by linarith
  isNeckTime := by
    refine X.isNeckTime.stretch (b' := fun t => Real.smoothTransition ((t + (r - 2) + 2) / 2) -
      Real.smoothTransition ((t - (r - 2)) / 2)) ?_ (fun t => ?_) (fun t => ?_) fun y hy => ?_
    · exact (((contDiff_lateTime.comp ((contDiff_id.add contDiff_const).add contDiff_const)).sub
        (contDiff_lateTime.comp (contDiff_id.sub contDiff_const))).sub contDiff_const).sub
          contDiff_const
    · have h2 := (hasDerivAt_lateTime (t + (r - 2) + 2)).comp t
        (((hasDerivAt_id t).add_const (r - 2)).add_const 2)
      have h3 := (hasDerivAt_lateTime (t - (r - 2))).comp t ((hasDerivAt_id t).sub_const (r - 2))
      rw [mul_one] at h2 h3
      exact ((h2.sub h3).sub_const (r - 2)).sub_const 1
    · have h2 := Real.smoothTransition.monotone
        (show (t - (r - 2)) / 2 ≤ (t + (r - 2) + 2) / 2 by linarith)
      rw [abs_of_nonneg (sub_nonneg.2 h2)]
      linarith [Real.smoothTransition.le_one ((t + (r - 2) + 2) / 2),
        Real.smoothTransition.nonneg ((t - (r - 2)) / 2)]
    · refine h'.eq_one_of_mem ⟨?_, ?_⟩ <;> by_contra! h0 <;> refine hy (sub_eq_zero.2 ?_)
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith)]
      · rw [Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.one_of_one_le (by linarith)]
  isNeckTime_left := X.isNeckTime_left.stretch contDiff_lateTime hasDerivAt_lateTime
    (fun t => by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _) fun x hx => h'.eq_one <| by
        by_contra! h0
        exact hx (Real.smoothTransition.zero_of_nonpos (by linarith))
  isNeckTime_right := X.isNeckTime_right.stretch contDiff_lateTime hasDerivAt_lateTime
    (fun t => by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _) fun x hx => h''.eq_one <| by
        by_contra! h0
        exact hx (Real.smoothTransition.zero_of_nonpos (by linarith))
  isNeckHalf_left := isNeckHalf_stretch h' hr
  isNeckHalf_right := by
    have h := isNeckHalf_stretch h'' hr
    simp only [swap_time, lateNeckTime_neg] at h
    exact h

/-- The times in the middle of the neck are the same. -/
theorem time_lt_of_stretch (h' : X.IsHalfMetric G G') (h'' : X.swap.IsHalfMetric G G'') (hr : 2 < r)
    {y : M} (hy : (X.stretch h' h'' hr).time y < (r - 2) / 2) : X.time y < (r - 2) / 2 := by
  rw [stretch_time] at hy
  by_contra! h
  rcases lt_or_ge (X.time y) (r - 2) with h1 | h1
  · rw [lateNeckTime_of_lt h1, lateTime_of_ge (by linarith)] at hy
    linarith
  · linarith [(lateNeckTime_lt_iff (T := r - 2) (by linarith)).not.2 h1.not_gt]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
  {F' : MetricBundle T' V} {F'' : MetricBundle T'' V}

/-- Bundles on the left half. -/
theorem isIdentification_stretch_left (h' : X.IsHalfMetric G G') (h'' : X.swap.IsHalfMetric G G'')
    (hr : 2 < r) (hF' : F'.IsIdentification F X.left) :
    (F'.stretch G').IsIdentification (F.stretch G) (X.stretch h' h'' hr).left :=
  (hF'.stretch fun _ hx => h'.apply_eq (by
    rwa [X.isNeckHalf_left.source_eq] at hx)).restrOpen
      (isOpen_lt X.isNeckTime_left.contMDiff.continuous continuous_const)

/-- Bundles on the right half. -/
theorem isIdentification_stretch_right (h' : X.IsHalfMetric G G') (h'' : X.swap.IsHalfMetric G G'')
    (hr : 2 < r) (hF'' : F''.IsIdentification F X.right) :
    (F''.stretch G'').IsIdentification (F.stretch G) (X.stretch h' h'' hr).right :=
  X.swap.isIdentification_stretch_left h'' (by simpa only [swap_swap] using h') hr hF''

end LongNeck

end FurtherProofs.InstantonKnot
