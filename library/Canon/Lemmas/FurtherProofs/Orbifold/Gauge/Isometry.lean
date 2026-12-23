/-
Isometries of orbifolds identify the frames after a change of the frames.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.MeasurableMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Regauge

/-!
# Isometries of orbifolds and frames

The frame of a Riemannian orbifold is chosen at each point.  So an isometry of a part of another
orbifold carries frames to frames after a change of the frames.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsIdentification.isIsometry`: identifications are
  isometries.
* `FurtherProofs.Orbifold.MetricFrame.IsIsometry.exists_regauge`: isometries are identifications
  after a change of the frames.
-/

open scoped Manifold ContDiff MeasureTheory
open Set Manifold

namespace FurtherProofs.Orbifold.MetricFrame

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] [I'.Boundaryless] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X}

/-- Identifications are isometries. -/
theorem IsIdentification.isIsometry (h : T'.IsIdentification T j) : T'.IsIsometry T j :=
  fun x hx => by
    obtain ⟨e, he⟩ := h x hx
    refine ⟨e, he.toIsLift, he.contMDiffOn, he.contMDiffOn_symm, fun y hy =>
      ⟨_, he.toIsLift.derivMatrix_mem (T := T) (T' := T') (fun z hz hr => ?_) hy,
        InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e y⟩⟩
    have h1 : T'.cover.derivMatrix T.cover e z = 1 :=
      T.cover.eq_of_sum_smul_frame_eq (x := e z) fun i =>
        (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e z i).symm.trans
          ((he.mfderiv_frame i hz (.inr hr)).trans (by simp [Matrix.one_apply]))
    exact h1 ▸ one_mem _

/-- **After a change of the frames an isometry is an identification.** -/
theorem IsIsometry.exists_regauge (h : T'.IsIsometry T j) :
    ∃ (S : X → Matrix (Fin n) (Fin n) ℝ)
      (hS : ∀ y, S y ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
      (hm : ∀ i l, Measurable[borel X] fun y => S y i l),
      T'.IsIdentification (T.regauge S hS hm) j ∧ ∀ y ∉ j.target, S y = 1 := by
  have hU : (MetricBundle.trivial T' ℝ).IsCovered (MetricBundle.trivial T ℝ) j
      fun _ => .refl ℝ ℝ := fun x hx => by
    obtain ⟨e, he, -⟩ := h x hx
    exact ⟨e, fun _ => .refl ℝ ℝ, he, fun _ _ _ _ _ _ => (contMDiffAt_const (c :=
      ContinuousLinearMap.id ℝ ℝ)).congr_of_eventuallyEq (.of_forall fun _ => rfl), fun _ _ => rfl⟩
  obtain ⟨S, R, ⟨hS, hm⟩, -, key, -, h1⟩ := hU.exists_measurable h
  refine ⟨S, hS, hm, fun x hx => ?_, fun y hy => (h1 y hy).1⟩
  obtain ⟨e, W, he, h2⟩ := key x hx
  refine ⟨e, he.toIsLift, fun i {y} hy hy' => ?_⟩
  have h3 : T'.cover.derivMatrix T.cover e y = S (proj (e y)) := by
    rw [he.proj_apply hy]
    obtain rfl | hr := hy'
    · rw [h2, proj_lift]
    · obtain ⟨e₁, W₁, h₁, h4⟩ := key _ (he.proj_mem_source hy)
      rw [he.toIsLift.derivMatrix_eq T' T hy hr h₁.toIsLift, h4]
  rw [InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e y i, h3]
  rfl

end FurtherProofs.Orbifold.MetricFrame
