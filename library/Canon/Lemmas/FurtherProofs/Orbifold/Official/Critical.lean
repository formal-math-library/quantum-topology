/-
The critical connections of a perturbed Chern-Simons function on a marked bundle.
-/
import Canon.Lemmas.GaugeAnalysis.WebGradientExists
import Canon.Lemmas.GaugeAnalysis.WebHessianLinearisation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Critical
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Field
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Calculus
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularFrame

/-!
# Critical connections

The gradient of the perturbed Chern-Simons function on the connections of a marked bundle is that
of the quaternion bundle.

## Main definition

* `IsTermOf`: a slice term is the gradient of an official perturbation.

## Main results

* `isTwoForm_curvature`: the curvature is a two-form with values in the adjoint bundle.
* `toForm_vectorField`: the gradient of the perturbed Chern-Simons function.
* `isCritical_toForm_iff`: critical connections.
-/

open scoped ContDiff Quaternion
open Set InstantonWeb InstantonWeb.FlatModel GaugeAnalysis
open FurtherProofs.InstantonKnot.Official (quaternionTurn skewOf_quaternionTurn)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [LindelofSpace M] [T2Space M]

section Curvature

variable {n : ℕ} {K : Set M} {A : BifoldAtlas n I M K} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}

include g ho hA in
/-- The sections of the adjoint bundle take all values at a free point. -/
theorem exists_isZeroForm_apply_eq (hB : P.IsConnection B) {i : A.Index} {r : Coord n}
    (hr : r ∈ A.domain i) (hf : IsFree (A.axes i) r) (q : ℍ[ℝ]) :
    ∃ γ, P.IsZeroForm γ ∧ γ i r = skewOf q := by
  let T := (metricFrame g ho hA).cover
  let F := quaternionBundle g ho hA hB
  let x : Bifold A := A.chart i r
  let y : Over A := OrbifoldSpace.lift x
  have hy : y ∈ (OrbifoldSpace.regular : Set (Over A)) :=
    (lift_mem_regular_iff_notMem _).2 fun h => (A.chart_mem_iff i r hr).1 h hf
  obtain ⟨V, t, ht, hV, -, htr⟩ := exists_isFrameChange_toChosen P hr
  have hT : IsRotation (turnChosen P i r) := htr ▸ ht.isRotation hV
  obtain ⟨u, hu, h⟩ := F.exists_read_eventuallyEq hy (T.mem_source_index y)
    (F.cover.turn (T.index y) y (quaternionTurn (turnChosen P i r) q))
  refine ⟨_, isZeroForm_ofSection g ho hA hB hu, ?_⟩
  have h1 : u x = quaternionTurn (turnChosen P i r) q :=
    (congrArg u (OrbifoldSpace.proj_lift x)).symm.trans
      ((F.cover.turn (T.index y) y).injective h.self_of_nhds)
  rw [ofSection, if_pos hr, h1, mul_assoc, skewOf_quaternionTurn hT, ← mul_assoc, hT.1, one_mul]

include g ho hA in
/-- **The curvature is a two-form.** -/
theorem isTwoForm_curvature (hB : P.IsConnection B) :
    P.IsTwoForm fun i => (A.domain i).indicator (curvature B i) :=
  InstantonKnot.Official.isTwoForm_curvature_of_forall hB fun _ _ =>
    exists_isZeroForm_apply_eq g ho hA hB

/-- A one-form with values in the adjoint bundle is a form with imaginary values. -/
theorem isConnection_toForm (hB : P.IsConnection B) {b : FrameOneForm A} (hb : P.IsOneForm b) :
    (quaternionBundle g ho hA hB).IsConnection (toForm g hA b) :=
  ⟨isSmooth_toForm g ho hA hB hb, fun _ _ => spin_re _⟩

end Curvature

variable [MeasurableSpace M] [BorelSpace M] {K : Set M} {A : BifoldAtlas 3 I M K}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B B' : FrameOneForm A} {U w : Set M} (π : Perturbation A U w) (L : SpinLift P (U \ (K ∪ w)))

omit [MeasurableSpace M] [BorelSpace M] in
include ho hA in
/-- The gradient of the perturbed Chern-Simons function is a one-form. -/
theorem isOneForm_vectorField [IsManifold I ∞ M] (hB : P.IsConnection B) :
    P.IsOneForm fun i => (A.domain i).indicator (vectorField g π L B i) := by
  have h := isOneForm_gradient π g L hB
  convert isOneForm_add (isOneForm_starTwo g ho (isTwoForm_curvature g ho hA hB)) h using 1
  funext i x μ
  by_cases hx : x ∈ A.domain i
  · simp [indicator_of_mem hx, vectorField, starTwo]
  · simp [indicator_of_notMem hx, h.2.1 i x hx]

/-- The slice term `S` is the gradient of the perturbation `π`. -/
def IsTermOf (hB : P.IsConnection B) (S : SliceTerm (quaternionBundle g ho hA hB)) : Prop :=
  ∀ B', P.IsConnection B' → S.toFun (toForm g hA (B' - B)) = toForm g hA (π.gradient g L B')

variable {π L}

/-- **The gradient of the perturbed Chern-Simons function.** -/
theorem toForm_vectorField (hB : P.IsConnection B)
    {S : SliceTerm (quaternionBundle g ho hA hB)} (hS : IsTermOf g ho hA π L hB S)
    (hB' : P.IsConnection B') (i : Fin 3) (p : Bifold A) :
    toForm g hA (vectorField g π L B') p i =
      (quaternionBundle g ho hA hB).curvature (toForm g hA (B' - B)) (i + 1)
        (i + 2) p + S.toFun (toForm g hA (B' - B)) p i := by
  have h (i : A.Index) (x : Coord 3) (μ ν : Fin 3) :
      curvature B' i x ν μ = -curvature B' i x μ ν := by
    simp only [curvature]
    abel
  rw [vectorField, toForm_add, hS B' hB', curvature_toForm g ho hA hB hB', ← toForm_starTwo _ _ h]
  rfl

/-- **Critical connections.** -/
theorem isCritical_toForm_iff [IsManifold I ∞ M] (hB : P.IsConnection B)
    {S : SliceTerm (quaternionBundle g ho hA hB)} (hS : IsTermOf g ho hA π L hB S)
    (hB' : P.IsConnection B') :
    S.IsCritical (toForm g hA (B' - B)) ↔ B' ∈ criticalForms g π L := by
  set W : FrameOneForm A := fun i => (A.domain i).indicator (vectorField g π L B' i)
  have h0 : toForm g hA (0 : FrameOneForm A) = 0 := by
    simpa using toForm_add g hA (0 : FrameOneForm A) 0
  have h1 : toForm g hA (vectorField g π L B') = toForm g hA W :=
    (toForm_indicator g hA _).symm
  have h2 : W = 0 ↔ ∀ i, ∀ x ∈ A.domain i, vectorField g π L B' i x = 0 := by
    refine ⟨fun h i x hx => ?_, fun h => funext fun i => funext fun x => ?_⟩
    · exact (indicator_of_mem hx _).symm.trans (congrFun (congrFun h i) x)
    · by_cases hx : x ∈ A.domain i
      · exact (indicator_of_mem hx _).trans (h i x hx)
      · exact indicator_of_notMem hx _
  have h3 : toForm g hA W = 0 ↔ W = 0 := by
    refine ⟨fun h => ?_, fun h => h ▸ h0⟩
    have h5 : P.IsOneForm W := isOneForm_vectorField g ho hA π L hB'
    rw [← ofForm_toForm g hA h5, h, ← h0, ofForm_toForm g hA isOneForm_zero]
  have h4 : S.IsCritical (toForm g hA (B' - B)) ↔
      toForm g hA (vectorField g π L B') = 0 := by
    refine ⟨fun h => funext fun p => PiLp.ext fun i => ?_, fun h =>
      ⟨isConnection_toForm g ho hA hB (isOneForm_sub hB' hB), fun i p => ?_⟩⟩
    · exact (toForm_vectorField g ho hA hB hS hB' i p).trans (h.2 i p)
    · rw [← toForm_vectorField g ho hA hB hS hB', h]
      rfl
  rw [h4, h1, h3, h2]
  exact (and_iff_right hB').symm

end FurtherProofs.Orbifold.Official
