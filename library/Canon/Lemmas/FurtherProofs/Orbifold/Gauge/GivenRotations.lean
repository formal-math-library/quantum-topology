/-
Rotations of frames which are given by matrices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.RotatedFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GivenFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TurnedFrames

/-!
# Rotations of given frames

Frames of an orbifold over a manifold which are given by matrices determine the rotations.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.derivMatrix_regauge`: derivatives of maps in turned frames.
* `FurtherProofs.Orbifold.MetricFrame.IsGivenOver.regauge_eq`: **the rotations agree.**
-/

open scoped Manifold ContDiff MeasureTheory Topology
open Set Filter

namespace FurtherProofs.Orbifold.MetricFrame

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {f : X' → X} {x : X'}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold J ∞ M] {S : InstantonKnot.MetricFrame J M n} {R : M → Matrix (Fin n) (Fin n) ℝ}
  {r : X → M} {r' : X' → M} {O : Set X}

/-- The derivative of a map in turned frames. -/
theorem derivMatrix_regauge {U : X → Matrix (Fin n) (Fin n) ℝ}
    (hU : ∀ x, U x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hm : ∀ i l, Measurable[borel X] fun x => U x i l) (f : Cover I X → M) (y : Cover I X) :
    (T.regauge U hU hm).cover.derivMatrix S f y = U (proj y) * T.cover.derivMatrix S f y :=
  InstantonKnot.MetricFrame.derivMatrix_regauge (fun y => hU (proj y))
    (fun i k => (hm i k).comp continuous_proj.borel_measurable) S f y

/-- **Frames which agree with given ones near a point.** -/
theorem IsGivenOver.derivMatrix_of_agreesAt (h : T.IsGivenOver S R r O)
    (hr : ∀ y ∈ (regular : Set (Cover I X)), MDifferentiableAt I J (r ∘ proj) y)
    (hf : T'.AgreesAt T f x) (hx : lift x ∈ (regular : Set (Cover I' X'))) (hO : f x ∈ O)
    (hr' : r' =ᶠ[𝓝 x] r ∘ f) : T'.cover.derivMatrix S (r' ∘ proj) (lift x) = R (r' x) := by
  obtain ⟨j, hj, h1, h2⟩ := hf
  have h3 : proj (lift x : Cover I' X') = x := proj_lift x
  have h4 := h.of_isIdentification hr h2 (r' := r ∘ j) (fun _ _ => rfl) (lift x) hx (by
    rw [h3]
    exact ⟨hj, (congrArg (· ∈ O) h1.eq_of_nhds).mpr hO⟩)
  have h5 : r' =ᶠ[𝓝 x] r ∘ j := by
    filter_upwards [h1, hr'] with z hz hz'
    rw [hz', Function.comp_apply, Function.comp_apply, hz]
  have h6 : r' ∘ proj =ᶠ[𝓝 (lift x)] (r ∘ j) ∘ (proj : Cover I' X' → X') :=
    h5.comp_tendsto (continuous_proj.tendsto' _ _ h3)
  rw [InstantonKnot.MetricFrame.derivMatrix_congr h6, h4, h3, h5.eq_of_nhds]

variable {R' : M → Matrix (Fin n) (Fin n) ℝ} {O' : Set X'} {U' : X' → Matrix (Fin n) (Fin n) ℝ}
  {hU' : ∀ x, U' x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ}
  {hm' : ∀ i l, Measurable[borel X'] fun x => U' x i l}
  (h' : (T'.regauge U' hU' hm').IsGivenOver S R' r' O')
  (hx : lift x ∈ (regular : Set (Cover I' X'))) (hx' : x ∈ O') (hR' : IsUnit (R' (r' x)))
include h' hx hx' hR'

/-- The rotation of given frames is determined. -/
private theorem eq_of_mul_eq {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B * T'.cover.derivMatrix S (r' ∘ proj) (lift x) = R' (r' x)) : U' x = B := by
  have h1 := h' _ hx (by rwa [proj_lift])
  rw [derivMatrix_regauge, proj_lift] at h1
  rw [← hB, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hR'
  exact ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right hR')).mul_right_cancel
    (h1.trans hB.symm)

variable (hr : ∀ y ∈ (regular : Set (Cover I X)), MDifferentiableAt I J (r ∘ proj) y)
  (hf : T'.AgreesAt T f x) (hO : f x ∈ O) (hr' : r' =ᶠ[𝓝 x] r ∘ f) (hRR : R' (r' x) = R (r' x))
include hr hf hO hr' hRR

/-- **The rotations agree** at a point, if the frames agree near the point and are given by the same
matrices after the rotations. -/
theorem IsGivenOver.regauge_eq {U : X → Matrix (Fin n) (Fin n) ℝ}
    {hU : ∀ x, U x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ}
    {hm : ∀ i l, Measurable[borel X] fun x => U x i l}
    (h : (T.regauge U hU hm).IsGivenOver S R r O)
    (hUf : ∀ i l, Measurable[borel X'] fun x => U (f x) i l) : U' x = U (f x) :=
  eq_of_mul_eq h' hx hx' hR' (by
    have h1 := h.derivMatrix_of_agreesAt hr (hf.regauge (fun x => hU (f x)) hUf hU hm
      (.of_forall fun _ => rfl)) hx hO hr'
    rwa [derivMatrix_regauge, proj_lift, ← hRR] at h1)

/-- **The frames are not turned** at a point where they agree with given ones. -/
theorem IsGivenOver.regauge_eq_one (h : T.IsGivenOver S R r O) : U' x = 1 :=
  eq_of_mul_eq h' hx hx' hR' (by
    rw [one_mul, hRR]
    exact h.derivMatrix_of_agreesAt hr hf hx hO hr')

end FurtherProofs.Orbifold.MetricFrame
