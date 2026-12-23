import Canon.Bridge.Proofs.Manifold.IntervalOrientation
import Canon.Lemmas.Port.Compare.SmoothOrientation

/-!
# The orientations of the ported lemmas

The ported lemmas orient a manifold by positive frames that are locally constant in charts, the
official library by rays of top forms.  `Manifold.Orientation.toPort` is a bijection between the two
kinds of orientations of a finite-dimensional manifold.  It takes the standard orientations of
Euclidean space and of a segment to those of the ported lemmas, and it keeps the maps that reverse
orientation.

## Main results

All in the namespace `Published3.Links.PortedOrientation`.

* `bijective_toPort`: the two kinds of orientations.
* `toPort_euclidean`, `toPort_icc`: Euclidean space and segments.
* `isSmoothlyOrientable_iff_isOrientableB`: orientability.
* `isOrientationReversing_toPort_iff`: maps that reverse orientation.
-/

open Function Module Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.PortedOrientation

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- Every orientation by positive frames is that of exactly one official orientation. -/
theorem bijective_toPort : Bijective (Orientation.toPort : Orientation I M → _) := by
  refine ⟨fun o o' h => ?_, fun o => ⟨⟨fun x => o.orient x, fun x => ?_⟩, rfl⟩⟩
  · obtain ⟨f, hf⟩ := o
    obtain ⟨f', hf'⟩ := o'
    obtain rfl : f = f' := congrArg Port.ManifoldOrientation.orient h
    rfl
  · filter_upwards [o.eventually_preserves x] with y hy
    exact (Port.preservesOrientation_self_iff_exists_linearEquiv (E := E) _ _ _).1 hy

/-- Orientability by positive frames is the official orientability. -/
theorem isSmoothlyOrientable_iff_isOrientableB :
    Port.IsSmoothlyOrientable I M ↔ IsOrientableB I M :=
  (Equiv.ofBijective _ bijective_toPort).nonempty_congr.symm

/-- The maps that reverse orientation are the same for the two kinds of orientations. -/
theorem isOrientationReversing_toPort_iff (o : Orientation I M) (o' : Orientation I' M')
    (f : M → M') : Port.IsOrientationReversing o.toPort o'.toPort f ↔ o.Reverses o' f :=
  o.preserves_toPort_iff (-o') f

/-- The standard orientation of Euclidean space is the same for the two kinds of orientations. -/
theorem toPort_euclidean (n : ℕ) :
    (Orientation.euclidean n).toPort = Port.standardOrientation n := by
  ext1
  funext x
  exact (Basis.orientation_reindex _ _).symm

/-- The orientation of a segment by increasing parameter is the same for the two kinds of
orientations. -/
theorem toPort_icc (a b : ℝ) [Fact (a < b)] :
    (Orientation.icc a b).toPort = Port.ManifoldOrientation.Icc a b := by
  obtain ⟨o, ho⟩ := bijective_toPort.surjective (Port.ManifoldOrientation.Icc a b)
  have h : (Orientation.icc a b).Preserves
      (Orientation.ofOther Canon.ManifoldOrientation.real) (Subtype.val : Icc a b → ℝ) := by
    rw [← Orientation.preserves_toOther_iff, Orientation.toOther_icc]
    exact Canon.ManifoldOrientation.real.isOrientationPreserving_comap _ _ _
  have h' : o.Preserves
      (Orientation.ofOther Canon.ManifoldOrientation.real) (Subtype.val : Icc a b → ℝ) := by
    rw [← Orientation.preserves_toPort_iff, ho]
    exact Port.ManifoldOrientation.real.isOrientationPreserving_comap _ _ _
  rw [← ho, h.eq_left h']

end Published3.Links.PortedOrientation

end
