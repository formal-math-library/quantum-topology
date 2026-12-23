/-
The time on the right half of a long neck, made nearly constant before the neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Pieces
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LateTime

/-!
# The time before the neck

The time on a half of a long neck only matters in the neck.  So it may be made nearly constant
before the neck, as the time on the ends of a manifold is.  Sections are cut as before.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.late X`: the same neck with this time on the right half.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.pieces_late`: sections are cut as before.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (lateTime contDiff_lateTime hasDerivAt_lateTime lateTime_of_ge
  lateTime_nonpos lateTime_pos_iff lateTime_lt_iff neckLeft neckLeft_eq_one neckLeft_eq_zero)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {σ : M → ℝ}

/-- The time, nearly constant before a moment. -/
theorem MetricFrame.IsNeckTime.late (h : T.IsNeckTime σ) (c : ℝ) :
    T.IsNeckTime fun x => lateTime (c + σ x) where
  contMDiff := contDiff_lateTime.comp_contMDiff (contMDiff_const.add h.contMDiff)
  sum_sq_frameDeriv_le x := by
    have h1 := h.sum_sq_frameDeriv_comp_le one_pos (p := fun t => lateTime (c + t)) (D := 1)
      (contDiff_lateTime.comp (contDiff_const.add contDiff_id)) (fun t => ?_) x
    · simpa using h1
    · rw [((hasDerivAt_lateTime (c + t)).comp_const_add c t).deriv,
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _

/-- The time up to a constant and up to its direction. -/
theorem MetricFrame.IsNeckTime.const_sub (h : T.IsNeckTime σ) (c : ℝ) :
    T.IsNeckTime fun x => c - σ x where
  contMDiff := contMDiff_const.sub h.contMDiff
  sum_sq_frameDeriv_le x := by
    have h1 := h.sum_sq_frameDeriv_comp_le one_pos (p := fun t => c - t) (D := 1)
      (contDiff_const.sub contDiff_id) (fun t => by simp) x
    simpa using h1

end Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {T : MetricFrame I M n} {T' : MetricFrame I₁ L n} {T'' : MetricFrame I₂ R n}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ}

namespace LongNeck

/-- The same neck, with a time on the right half which is nearly constant before the neck. -/
@[simps left right]
def late (X : LongNeck T' s T'' s' T r) : LongNeck T' s T'' (fun x => lateTime (2 + s' x)) T r where
  left := X.left
  right := X.right
  time y := r - lateTime (2 + r - X.time y)
  pos := X.pos
  isNeckTime := by
    simpa only [add_sub_assoc] using ((X.isNeckTime.const_sub r).late 2).const_sub r
  isNeckTime_left := X.isNeckTime_left
  isNeckTime_right := X.isNeckTime_right.late 2
  isNeckHalf_left :=
    { toIsIdentification := X.isNeckHalf_left.toIsIdentification
      source_eq := X.isNeckHalf_left.source_eq
      target_eq := X.isNeckHalf_left.target_eq.trans <| ext fun y => by
        rw [mem_ofPred_eq, mem_ofPred_eq, sub_lt_self_iff, lateTime_pos_iff]
        constructor <;> intro h <;> linarith
      apply_eq := fun x hx => by
        rw [X.isNeckHalf_left.apply_eq x hx, lateTime_of_ge (by linarith)]
        ring }
  isNeckHalf_right :=
    { toIsIdentification := X.isNeckHalf_right.toIsIdentification
      source_eq := X.isNeckHalf_right.source_eq.trans <| ext fun x => by
        rw [mem_ofPred_eq, mem_ofPred_eq, lateTime_lt_iff (mul_pos two_pos X.pos)]
        constructor <;> intro h <;> linarith
      target_eq := X.isNeckHalf_right.target_eq.trans <| ext fun y => by
        rw [mem_ofPred_eq, mem_ofPred_eq, neg_sub, sub_lt_iff_lt_add,
          lateTime_lt_iff (add_pos X.pos X.pos)]
        constructor <;> intro h <;> linarith
      apply_eq := fun x hx => by
        have h1 := X.isNeckHalf_right.apply_eq x (by
          rw [lateTime_lt_iff (mul_pos two_pos X.pos)] at hx
          linarith)
        rw [neg_sub, sub_left_inj]
        congr 1
        linarith }

private theorem neckLeft_lateTime (hr : 0 < r) (t : ℝ) :
    neckLeft (lateTime (2 + t) / r - 1) = neckLeft (t / r - 1) := by
  rcases le_or_gt 0 t with ht | ht
  · rw [lateTime_of_ge (by linarith), add_sub_cancel_left]
  · rw [neckLeft_eq_one, neckLeft_eq_one]
    · linarith [div_neg_of_neg_of_pos ht hr]
    · linarith [div_nonpos_of_nonpos_of_nonneg (lateTime_nonpos (t := 2 + t) (by linarith)) hr.le]

private theorem neckLeft_time (X : LongNeck T' s T'' s' T r) (y : M) :
    neckLeft (X.late.time y / r) = neckLeft (X.time y / r) ∧
      neckLeft (-X.late.time y / r) = neckLeft (-X.time y / r) := by
  have hr := X.pos
  change neckLeft ((r - lateTime (2 + r - X.time y)) / r) = _ ∧
    neckLeft (-(r - lateTime (2 + r - X.time y)) / r) = _
  rcases le_or_gt (X.time y) r with h | h
  · rw [lateTime_of_ge (by linarith), show r - (2 + r - X.time y - 2) = X.time y by ring]
    exact ⟨rfl, rfl⟩
  · have h1 := lateTime_nonpos (t := 2 + r - X.time y) (by linarith)
    have h2 : 1 ≤ (r - lateTime (2 + r - X.time y)) / r := (one_le_div hr).2 (by linarith)
    have h3 : 1 ≤ X.time y / r := (one_le_div hr).2 h.le
    rw [neg_div, neg_div, neckLeft_eq_zero (by linarith), neckLeft_eq_zero (by linarith),
      neckLeft_eq_one (by linarith), neckLeft_eq_one (by linarith)]
    exact ⟨rfl, rfl⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I₁ L] [SigmaCompactSpace L] [T2Space L]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R]
  [BoundarylessManifold I₂ R] [SigmaCompactSpace R] [T2Space R]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {F'' : MetricBundle T'' V}

/-- Equal cut-offs cut in the same way. -/
private theorem cut_congr {j : OpenPartialHomeomorph L M} {δ : ℝ} {χ₁ χ₂ : L → ℝ} {χ₁' χ₂' : M → ℝ}
    (h₁ : T'.IsSharedCutoff T j δ χ₁ χ₁') (h₂ : T'.IsSharedCutoff T j δ χ₂ χ₂') (h : χ₁ = χ₂)
    (h' : χ₁' = χ₂') (hF : F'.IsIdentification F j) : h₁.cutJets hF = h₂.cutJets hF ∧
      h₁.cutLp W = h₂.cutLp W ∧ h₁.symm.cutJets hF.symm = h₂.symm.cutJets hF.symm ∧
        h₁.symm.cutLp W = h₂.symm.cutLp W := by
  subst h h'
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Sections are cut as before.** -/
theorem pieces_late (X : LongNeck T' s T'' s' T r) (hF' : F'.IsIdentification F X.left)
    (hF'' : F''.IsIdentification F X.right) :
    X.late.pieces W hF' hF'' = X.pieces W hF' hF'' := by
  have h1 {P Q : Pieces F.jets (Lp W 2 T.volume) (F'.jets × F''.jets)
      (Lp W 2 T'.volume × Lp W 2 T''.volume)} (h : P.cut = Q.cut) (h' : P.cutF = Q.cutF)
      (h₁ : P.glue = Q.glue) (h₁' : P.glueF = Q.glueF) : P = Q := by
    cases P
    cases Q
    subst h h' h₁ h₁'
    rfl
  obtain ⟨h2, h3, h4, h5⟩ := cut_congr W X.late.isSharedCutoff X.isSharedCutoff rfl
    (funext fun y => (X.neckLeft_time y).1) hF'
  obtain ⟨h2', h3', h4', h5'⟩ := cut_congr W X.late.swap.isSharedCutoff X.swap.isSharedCutoff
    (funext fun x => neckLeft_lateTime X.pos (s' x)) (funext fun y => (X.neckLeft_time y).2) hF''
  exact h1 (congrArg₂ ContinuousLinearMap.prod h2 h2') (congrArg₂ ContinuousLinearMap.prod h3 h3')
    (congrArg₂ ContinuousLinearMap.coprod h4 h4') (congrArg₂ ContinuousLinearMap.coprod h5 h5')

end LongNeck

end FurtherProofs.InstantonKnot
