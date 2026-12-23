/-
Sections over a manifold with a long neck which are near a glued section.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CutSecondJets
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Glue
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckHessian
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.GluedGauge
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Sections near glued sections

A section over a manifold with a long neck is near a glued section if on both halves the differences
are small in `L²_2`, cut off in the middle of the neck.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.exists_isSecondJet_sub_glue`
-/

open scoped Manifold ContDiff
open Set Manifold
open FurtherProofs.PropertyP (neckLeft neckLeft_eq_zero)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L]
  {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' L n}
  {T'' : MetricFrame I'' R n} {s : L → ℝ} {s' : R → ℝ} {r c : ℝ} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {v : M → V} {w a : L → V} {w' b : R → V}

/-- The difference on one half, cut off twice. -/
private theorem smul_smul_sub (X : LongNeck T' s T'' s' T r)
    (hv : ∀ x, s x < 3 / 2 * r → v (X.left x) = w x) (y : M) :
    neckLeft (X.time y / r) • neckLeft (s (X.left.symm y) / r - 1) •
      (w (X.left.symm y) - a (X.left.symm y)) = X.weight y • (v y - a (X.left.symm y)) := by
  have hr := X.pos
  rcases le_or_gt (r / 2) (X.time y) with hy | hy
  · rw [X.weight_eq_zero hy, neckLeft_eq_zero (by rw [le_div_iff₀ hr]; linarith), zero_smul,
      zero_smul]
  · obtain ⟨h1, h2⟩ := X.left_symm_eq (y := y) (hy.trans_le (half_le_self hr.le))
    have h3 := hv (X.left.symm y) (by linarith)
    rw [h1] at h3
    rw [h2, add_div, div_self hr.ne', add_sub_cancel_right, ← h3, smul_smul, weight, sq]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L]
  [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
  {F'' : MetricBundle T'' V}

/-- **Sections near a glued section.** -/
theorem exists_isSecondJet_sub_glue (X : LongNeck T' s T'' s' T r)
    (hc : T.HasHessianBound X.time c) (hF' : F'.IsIdentification F X.left)
    (hF'' : F''.IsIdentification F X.right) (hv : ∀ x, s x < 3 / 2 * r → v (X.left x) = w x)
    (hv' : ∀ x, s' x < 3 / 2 * r → v (X.right x) = w' x) {J : F'.secondJets}
    (hJ : F'.IsSecondJet J.1 fun x => neckLeft (s x / r - 1) • (w x - a x)) {K : F''.secondJets}
    (hK : F''.IsSecondJet K.1 fun x => neckLeft (s' x / r - 1) • (w' x - b x)) :
    ∃ P : F.secondJets, F.IsSecondJet P.1 (fun y => v y - X.glue a b y) ∧
      ‖P‖ ≤ 2 * (1 + 2 * (neckSlope / r) + (neckBend / r ^ 2 + neckSlope * c / r)) *
        (‖J‖ + ‖K‖) := by
  have h1 := X.isSharedCutoff.hasHessianBound (X.hasHessianBound hc)
  have h2 := X.swap.isSharedCutoff.hasHessianBound (X.swap.hasHessianBound hc.neg)
  have h3 := X.isSharedCutoff.symm.isSecondJet_cutSecondJets h1 hF'.symm hJ
  have h4 := X.swap.isSharedCutoff.symm.isSecondJet_cutSecondJets h2 hF''.symm hK
  rw [funext (X.smul_smul_sub hv)] at h3
  rw [funext (X.swap.smul_smul_sub hv')] at h4
  have h5 : (fun y => v y - X.glue a b y) = fun y => X.weight y • (v y - a (X.left.symm y)) +
      X.swap.weight y • (v y - b (X.swap.left.symm y)) := funext fun y => by
    have h5 := congrArg (· • v y) (X.weight_add y)
    simp only [add_smul, one_smul] at h5
    rw [glue, smul_sub, smul_sub]
    nth_rewrite 1 [← h5]
    exact add_sub_add_comm _ _ _ _
  rw [h5]
  exact ⟨_, h3.add h4, (norm_add_le _ _).trans ((add_le_add
    (X.isSharedCutoff.symm.norm_cutSecondJets_le h1 hF'.symm J)
    (X.swap.isSharedCutoff.symm.norm_cutSecondJets_le h2 hF''.symm K)).trans_eq
      (mul_add _ _ _).symm)⟩

end FurtherProofs.InstantonKnot.LongNeck
