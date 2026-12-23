/-
Linear maps of the fibres over a manifold with a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Glue

/-!
# Linear maps of the fibres over a manifold with a long neck

Two manifolds are joined along a long neck.  A linear map of the fibres which does not depend on the
point carries smooth sections to smooth sections if it does so on both halves.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.isSmooth_apply`
-/

open scoped Manifold ContDiff
open Manifold

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H'' R] [IsManifold I'' ∞ R] {n : ℕ} {T : MetricFrame I M n}
  {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}
  (X : LongNeck T' s T'' s' T r) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V} {F'' : MetricBundle T'' V}
  {A : V →L[ℝ] V} {u : M → V}

private theorem isSmooth_weight_smul_apply (hF' : F'.IsIdentification F X.left)
    (hA : ∀ u, F'.IsSmooth u → F'.IsSmooth fun x => A (u x)) (hu : F.IsSmooth u) :
    F.IsSmooth fun y => X.weight y • A (u y) := by
  have h := X.isSharedCutoff.symm.isSmooth_smul_comp hF'.symm
    (hA _ (X.isSharedCutoff.isSmooth_smul_comp hF' hu))
  convert h using 2 with y
  by_cases hy : y ∈ X.left.target
  · have h1 := X.isSharedCutoff.apply_eq _ (X.left.map_target hy)
    rw [X.left.right_inv hy] at h1 ⊢
    rw [← h1, map_smul, smul_smul, weight, sq]
  · rw [weight, X.isSharedCutoff.symm.eq_zero hy, sq, zero_mul, zero_smul, zero_smul]

/-- **Linear maps of the fibres** keep smooth sections if they do so on both halves. -/
theorem isSmooth_apply (hF' : F'.IsIdentification F X.left) (hF'' : F''.IsIdentification F X.right)
    (hA' : ∀ u, F'.IsSmooth u → F'.IsSmooth fun x => A (u x))
    (hA'' : ∀ u, F''.IsSmooth u → F''.IsSmooth fun x => A (u x)) (hu : F.IsSmooth u) :
    F.IsSmooth fun y => A (u y) := by
  refine (congrArg F.IsSmooth (funext fun y => ?_)).mpr
    ((X.isSmooth_weight_smul_apply hF' hA' hu).add
      (X.swap.isSmooth_weight_smul_apply hF'' hA'' hu))
  show A (u y) = X.weight y • A (u y) + X.swap.weight y • A (u y)
  rw [← add_smul, X.weight_add, one_smul]

end FurtherProofs.InstantonKnot.LongNeck
