/-
Constants on orbifolds with a long neck which do not depend on its length.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.IdentifiedBound
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.TwoParts

/-!
# Constants on long necks

An orbifold with a long neck looks near each point like one of its halves, which are parts of
orbifolds that do not depend on the length of the neck.  So constants of local estimates serve all
lengths.

## Main results

* `FurtherProofs.Orbifold.LongNeck.isSobolevPiece`: the inequality of Sobolev.
* `FurtherProofs.Orbifold.LongNeck.isCurvatureBound`: bounds of the curvature.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold
open FurtherProofs.PropertyP (twoPartsConst)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I' L] {E'' : Type*} [NormedAddCommGroup E'']
  [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [OrbifoldSpace I'' R] {n : ℕ}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {T : MetricFrame I M n} {T' : MetricFrame I' L n}
  {T'' : MetricFrame I'' R n}

variable [I'.Boundaryless] [I''.Boundaryless]

section Curvature

variable [T2Space L] [T2Space R] {T₁ : MetricFrame I M n}
  {T₁' : MetricFrame I' L n} {T₁'' : MetricFrame I'' R n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T₁ V} {F' : MetricBundle T₁' V}
  {F'' : MetricBundle T₁'' V} {N : ℝ}

/-- **The curvature on long necks** is that on the halves, also for other metrics. -/
theorem LongNeck.isCurvatureBound (X : LongNeck T' s T'' s' T r)
    (hF' : F'.IsIdentification F X.left) (hF'' : F''.IsIdentification F X.right)
    (h' : F'.IsCurvatureBound N) (h'' : F''.IsCurvatureBound N) : F.IsCurvatureBound N where
  nonneg := h'.nonneg
  norm_extDeriv_le u hu i m y := by
    rcases lt_or_ge (X.time y) r with h | h
    · exact hF'.norm_extDeriv_le h' hu i m (X.isNeckHalf_left.target_eq ▸ h)
    · refine hF''.norm_extDeriv_le h'' hu i m (X.isNeckHalf_right.target_eq ▸ ?_)
      exact (neg_nonpos.2 (X.pos.le.trans h)).trans_lt X.pos

end Curvature

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace L] [BorelSpace L] [T2Space L] [MeasurableSpace E'']
  [BorelSpace E''] [MeasurableSpace R] [BorelSpace R] [T2Space R]

/-- **The inequality of Sobolev on long necks**: one constant for all lengths. -/
theorem LongNeck.isSobolevPiece (X : LongNeck T' s T'' s' T r) (hr : 1 < r) {C : ℝ≥0}
    (hL : T'.IsSobolevPiece univ C) (hR : T''.IsSobolevPiece univ C) :
    T.IsSobolevPiece univ (twoPartsConst n 1 C) := by
  refine .of_two_parts X.isNeckTime.contMDiff (D := 1) (fun x i => ?_) ?_ ?_
  · exact (sq_le_one_iff_abs_le_one _).1 ((Finset.single_le_sum
      (fun i _ => sq_nonneg (T.frameDeriv i X.time x)) (Finset.mem_univ i)).trans
        (X.isNeckTime.sum_sq_frameDeriv_le x))
  · refine (X.isNeckHalf_left.toIsIdentification.symm.isSobolevPiece hL).mono (fun x hx => ?_)
      le_rfl
    rw [preimage_univ, inter_univ, OpenPartialHomeomorph.symm_source, X.isNeckHalf_left.target_eq]
    exact lt_of_le_of_lt hx hr
  · refine (X.isNeckHalf_right.toIsIdentification.symm.isSobolevPiece hR).mono (fun x hx => ?_)
      le_rfl
    rw [preimage_univ, inter_univ, OpenPartialHomeomorph.symm_source, X.isNeckHalf_right.target_eq]
    exact lt_of_le_of_lt (neg_le.1 hx) hr

end FurtherProofs.Orbifold
