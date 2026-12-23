/-
Sections of norm one over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.LocalDegree
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt

/-!
# Normalised sections over orbifolds

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.isSmoothAt_normalize`: smooth sections divided by their
  norms are smooth away from the zeros.
-/

open scoped Quaternion

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {w : M → ℍ[ℝ]} {x : M}

/-- Normalised sections are smooth away from the zeros. -/
theorem isSmoothAt_normalize (hw : F.IsSmoothAt w x) (h0 : w x ≠ 0) :
    F.IsSmoothAt (fun y => ‖w y‖⁻¹ • w y) x :=
  InstantonKnot.QuaternionBundle.isSmoothAt_normalize (F := F.onCover) (w := w ∘ proj)
    (x := lift x) hw (by rwa [Function.comp_apply, proj_lift])

end FurtherProofs.Orbifold.QuaternionBundle
