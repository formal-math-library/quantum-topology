/-
Identifications of bundles over orbifolds carry the values of the deformation operator.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Values
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.OrderSize
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TurnedAdjoint

/-!
# Identifications of orbifolds and sizes of sections

An identification of two orbifolds with bundles preserves the norms of all covariant derivatives of
a section.  In dimension four it is also an identification of the bundles of the values of the
deformation operator.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsIdentification.orderSize_comp`: sizes agree.
* `FurtherProofs.Orbifold.MetricBundle.IsIdentification.values`: the bundles of values are
  identified.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {j : OpenPartialHomeomorph X' X} {x : X'}

section OrderSize

variable {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n} {F : MetricBundle T V}
  {F' : MetricBundle T' V}

/-- **Identifications preserve the sizes** of smooth sections with their derivatives. -/
theorem IsIdentification.orderSize_comp [I.Boundaryless] [I'.Boundaryless]
    (h : F'.IsIdentification F j) (m : ℕ) {f : X → V} (hx : x ∈ j.source)
    (hf : F.IsSmoothAt f (j x)) : F'.orderSize m (f ∘ j) x = F.orderSize m f (j x) := by
  induction m generalizing V with
  | zero => rfl
  | succ m ih =>
    rw [orderSize_succ, orderSize_succ, ← ih h.forms hf.gradient]
    refine congrArg _ (orderSize_congr_of_eventuallyEq m ?_)
    filter_upwards [j.open_source.mem_nhds hx,
      (j.continuousAt hx).eventually hf.eventually_isDiffAt] with y hy hy'
    exact h.gradient_comp hy hy'

end OrderSize

section Values

variable {T : MetricFrame I X 4} {T' : MetricFrame I' X' 4} {F : MetricBundle T V}
  {F' : MetricBundle T' V} {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)}

theorem IsLift.values (h : F'.IsLift F j x e) : F'.values.IsLift F.values j x e where
  toFrameLift := h.toFrameLift
  isIdentification := h.isIdentification.values
  exists_transition_index := by
    have hk := T.cover.mem_source_index (lift (j x))
    have hk' : e (lift x) ∈ T.cover.source (T.cover.index (lift (j x))) := by
      rwa [h.apply_lift]
    refine h.exists_tensor (F'.cover.values_turn_apply _)
      (fun y => F.cover.values_turn_apply _ (e y))
      (B := fun y => PropertyP.valueTurn (T'.cover.pushMatrix T.cover e
        (T.cover.index (lift (j x))) (T'.cover.index (lift x)) (e y)).transpose) ?_ ?_
    · filter_upwards [(e.isOpen_inter_preimage (T.cover.isOpen_source _)).mem_nhds
        ⟨h.lift_mem_source, hk'⟩, (T'.cover.isOpen_source _).mem_nhds
          (T'.cover.mem_source_index _)] with y hy hy'
      exact PropertyP.contMDiffAt_valueTurn fun i l =>
        h.toIsLift.contMDiffAt_pushMatrix hy.1 hy.2 hy' l i
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((e.isOpen_inter_preimage
      (T.cover.isOpen_source _)).mem_nhds ⟨h.lift_mem_source, hk'⟩)] with y hy hye
    have hR := T.cover.turn_mem (T.cover.index (lift (j x))) (e y)
    have hS := T'.cover.turn_mem (T'.cover.index (lift x)) y
    have hS' : (T'.cover.turn (T'.cover.index (lift x)) y).transpose ∈
        Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
      have h1 := Matrix.mem_specialOrthogonalGroup_iff.1 hS
      Matrix.mem_specialOrthogonalGroup_iff.2
        ⟨Unitary.star_mem h1.1, (Matrix.det_transpose _).trans h1.2⟩
    rw [h.toFrameLift.pushMatrix_eq hye.1 hy hye.2, Matrix.transpose_mul,
      Matrix.transpose_transpose, ← InstantonKnot.valueTurn_mul (mul_mem hR hS') hS,
      Matrix.mul_assoc, T'.cover.transpose_mul_turn, mul_one]

/-- **Values are carried to values.** -/
theorem IsIdentification.values (h : F'.IsIdentification F j) :
    F'.values.IsIdentification F.values j := fun x hx => (h x hx).imp fun _ he => he.values

end Values

end FurtherProofs.Orbifold.MetricBundle
