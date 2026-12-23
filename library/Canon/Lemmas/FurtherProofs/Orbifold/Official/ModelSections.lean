/-
Sections over bifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsModel

/-!
# Sections on the ends of a bifold

A bifold with cylindrical ends is an orbifold with cylindrical ends, after a change of the fibres.
On the ends its sections and its bundle are those of the slices, in the times of the bifold.

## Main definition

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.readSection`: sections on the bifold as
  sections on the orbifold.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.readSection_collar`: sections on the ends.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.agreesAlong_collar`: the bundle on the ends.
-/

open scoped Manifold Quaternion
open Set InstantonWeb

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldEnds.Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [LindelofSpace W] [T2Space W] {R : Set W} {A : BifoldAtlas 4 I W R} {κ : Type*}
  {g : BifoldMetric A} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
  {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ}

/-- Sections on the bifold as sections on the orbifold with its ends. -/
def readSection (m : D.Model ho hA S δ) (γ : FrameZeroForm A) (x : Bifold A) : ℍ[ℝ] :=
  (m.turn x).symm (toSection γ x)

variable (m : D.Model ho hA S δ) (e : κ)

/-- **Sections on the ends**, in the times of the bifold. -/
theorem readSection_collar {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ) {p : ℝ × (N e).Slice}
    (hp : ρ e + δ < ε e * p.1) : m.readSection γ (D.collar e p) =
      toSection (fun i x => γ (D.index e i) (timeCons p.1 x)) p.2 := by
  obtain ⟨t, h1, h2⟩ := D.exists_time_eq δ e p.1
  have h3 : 0 < ε e * t := by linarith
  have h4 : (m.ends.endAt e).map (t, p.2) = D.collar e p :=
    (m.map_eq e (t, p.2) h3).trans (congrArg (fun t => D.collar e (t, p.2)) h1)
  exact (congrArg (m.readSection γ) h4.symm).trans ((m.turn_toSection e (t, p.2) hγ h3).trans
    (congrArg (fun t => toSection (fun i x => γ (D.index e i) (timeCons t x)) p.2) h1))

/-- **The bundle on the ends**, in the times of the bifold. -/
theorem agreesAlong_collar {i : OpenPartialHomeomorph (ℝ × (N e).Slice) (Bifold A)}
    (hi : ∀ p ∈ i.source, ρ e + δ < ε e * p.1 ∧ (i p : W) = D.collar e p) :
    (N e).quaternions.toMetricBundle.cylinder.AgreesAlong m.bundle.toMetricBundle i := by
  have h1 := ((N e).quaternions.toMetricBundle.isIdentification_translate
    (-(ε e * (ρ e + δ)))).trans (m.ends.endAt e).isIdentification
  have h2 {t : ℝ} (ht : ρ e + δ < ε e * t) : 0 < ε e * (t + -(ε e * (ρ e + δ))) := by
    rw [← sub_eq_add_neg, mul_sub, ← mul_assoc, D.sign_mul_self, one_mul]
    linarith
  refine MetricBundle.AgreesAlong.of_eqOn ⟨h1.toIsIdentification.isPositive, h1.isCovered⟩
    (fun p hp => ⟨mem_univ _, ((m.ends.endAt e).mem_source_map _).2 (h2 (hi p hp).1)⟩)
      fun p hp => (hi p hp).2.trans ((m.map_eq e _ (h2 (hi p hp).1)).trans ?_).symm
  exact congrArg (fun t => D.collar e (t, p.2)) (by
    show p.1 + -(ε e * (ρ e + δ)) + ε e * (ρ e + δ) = p.1
    ring)

end FurtherProofs.Orbifold.Official.BifoldEnds.Model
