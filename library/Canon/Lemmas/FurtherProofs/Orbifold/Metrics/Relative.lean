/-
One Riemannian metric on an orbifold relative to another one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Relative
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Identification
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Family

/-!
# Relative metrics on orbifolds

Two metrics on an orbifold with frames are given by fields of matrices.  The second one may also be
described by a field of matrices with respect to the frames of the first one.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.Stretch.relative G G'`: the metric `G'` with respect to the
  frames of the metric `G`.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.Stretch.relative_components`: components of one-forms.
* `FurtherProofs.Orbifold.MetricBundle.isIdentification_relative`: bundles over both.
* `FurtherProofs.Orbifold.MetricFrame.IsSmoothFamily.relative`: smooth families of metrics.
-/

open scoped Matrix
open Set

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

namespace MetricFrame.Stretch

variable (G G' : T.Stretch)

/-- The metric `G'` with respect to the frames of the metric `G`. -/
def relative : (T.stretch G).Stretch where
  toFun x := G'.toFun x * (G.toFun x)⁻¹
  det_pos x := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_pos (G'.det_pos x) (inv_pos.2 (G.det_pos x))
  contMDiffOn := (G.cover.relative G'.cover).contMDiffOn

/-- The metrics agree where they do with respect to the frames of the first one. -/
theorem relative_toFun_eq_one {x : X} (h : G'.toFun x = G.toFun x) :
    (G.relative G').toFun x = 1 := by
  show G'.toFun x * (G.toFun x)⁻¹ = 1
  rw [h, Matrix.mul_nonsing_inv _ (G.det_pos x).ne'.isUnit]

/-- The components along the frames of the second metric. -/
theorem relative_components {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a : X → PiLp 2 fun _ : Fin n => V) :
    (G.relative G').components (G.components a) = G'.components a := by
  funext x
  ext i : 1
  refine (InstantonKnot.sum_mul_smul (G'.toFun x * (G.toFun x)⁻¹) (G.toFun x) (fun j => a x j)
    i).symm.trans ?_
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (G.det_pos x).ne'.isUnit, mul_one]
  rfl

end MetricFrame.Stretch

/-- **A bundle with two metrics** is the same over both descriptions of the second metric. -/
theorem MetricBundle.isIdentification_relative {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V) (G G' : T.Stretch) :
    ((F.stretch G).stretch (G.relative G')).IsIdentification (F.stretch G')
      (OpenPartialHomeomorph.refl X) := fun x _ => by
  have h : OrbifoldSpace.IsLift (I := I) (I' := I) (OpenPartialHomeomorph.refl X) x
      (OpenPartialHomeomorph.refl _) :=
    ⟨contMDiffOn_id, contMDiffOn_id, mem_univ _, rfl, fun _ => mem_univ _, fun _ => rfl,
      fun _ => .rfl⟩
  exact ⟨_, .of_cover h (F.cover.isIdentification_relative G.cover G'.cover)⟩

/-- Smooth families of metrics are smooth with respect to one metric. -/
theorem MetricFrame.IsSmoothFamily.relative {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G' : P → T.Stretch} (h : MetricFrame.IsSmoothFamily G') (G : T.Stretch) :
    MetricFrame.IsSmoothFamily fun s => G.relative (G' s) :=
  InstantonKnot.MetricFrame.IsSmoothFamily.relative h G.cover

end FurtherProofs.Orbifold
