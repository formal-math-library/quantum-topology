/-
Smooth sections and forms do not depend on the reference connection.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SmoothCongr
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Recentre

/-!
# Smooth sections and the reference connection

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.isSmooth_recentre`,
  `FurtherProofs.Orbifold.QuaternionBundle.isSmooth_forms_recentre`: the smooth sections and the
  smooth one-forms are the same for each reference connection.
-/

open scoped Manifold ContDiff Quaternion

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {A a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- The smooth sections are the same for each reference connection. -/
theorem isSmooth_recentre (hA : F.forms.IsSmooth A) {f : X → ℍ[ℝ]} :
    (F.recentre hA).IsSmooth f ↔ F.IsSmooth f :=
  InstantonKnot.MetricBundle.isSmooth_iff_of_turn_eq (F := (F.recentre hA).cover)
    (F' := F.cover) rfl

/-- The smooth one-forms are the same for each reference connection. -/
theorem isSmooth_forms_recentre (hA : F.forms.IsSmooth A) :
    (F.recentre hA).forms.IsSmooth a ↔ F.forms.IsSmooth a :=
  InstantonKnot.MetricBundle.isSmooth_iff_of_turn_eq (F := (F.recentre hA).forms.cover)
    (F' := F.forms.cover) rfl

end FurtherProofs.Orbifold.QuaternionBundle
