/-
The curvature does not depend on the reference connection.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Recentre

/-!
# The curvature for another reference connection

A connection `A` may be taken as the reference connection of a bundle.  The connection `A + a` is
then given by the one-form `a`.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.curvature_recentre`: it has the same curvature.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace MeasureTheory Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A)
include hA

/-- The potentials of another reference connection. -/
theorem potential_recentre (k : T.Index) (i : Fin n) (x : M) :
    (F.recentre hA.1).potential k i x = F.potential k i x + F.turn k x (A x i) := by
  refine sub_eq_zero.1 (eq_zero_of_forall_lie (by simp [hA.2]) fun p => ?_)
  have h1 : (F.recentre hA.1).form k i x p =
      F.form k i x p + F.turn k x ⁅A x i, (F.turn k x).symm p⁆ := rfl
  rw [form_apply, form_apply, turn_lie, LinearIsometryEquiv.apply_symm_apply] at h1
  refine Eq.trans ?_ (sub_eq_zero.2 h1)
  simp only [Ring.lie_def]
  noncomm_ring

/-- **The curvature** does not depend on the reference connection. -/
theorem curvature_recentre (a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    (F.recentre hA.1).curvature a = F.curvature (A + a) := by
  have h1 (k : T.Index) : (F.recentre hA.1).localForm k a = F.localForm k (A + a) := by
    funext i x
    refine Finset.sum_congr rfl fun j _ => congrArg (T.turn k x i j • ·) ?_
    rw [potential_recentre hA, Pi.add_apply, PiLp.add_apply, map_add, add_assoc]
    rfl
  funext i m x
  have h2 : (F.recentre hA.1).curvature a i m x = (F.turn (T.index x) x).symm (∑ b, ∑ c,
    (T.turn (T.index x) x b i * T.turn (T.index x) x c m) • PropertyP.curvature
      (T.isLocalFrameOn_gaugeFrame (T.index x)) ((F.recentre hA.1).localForm (T.index x) a) b c
        ⟨x, T.mem_source_index x⟩) := rfl
  rw [h2, h1]
  rfl

end FurtherProofs.InstantonKnot.QuaternionBundle
