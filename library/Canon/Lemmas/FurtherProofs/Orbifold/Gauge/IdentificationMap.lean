/-
Identifications of bundles over orbifolds are maps of bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExistsBundleMap

/-!
# Identifications as maps of bundles

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.isBundleMap_of_isIdentification`: an identification of
  two bundles is a map of bundles, with the same frames and the same connection.
-/

open scoped Manifold Quaternion
open Set

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X}

/-- **Identifications** are maps of bundles. -/
theorem isBundleMap_of_isIdentification [I'.Boundaryless]
    {F : QuaternionBundle T} {F' : QuaternionBundle T'}
    (h : F'.toMetricBundle.IsIdentification F.toMetricBundle j) :
    F'.IsBundleMap F j (fun _ => .refl ℝ ℍ[ℝ]) (fun _ => 1) 0 := by
  obtain ⟨B, b, h1, h2⟩ := exists_isBundleMap h.toIsIdentification.isPositive
    (fun _ _ _ => rfl) h.isCovered
  have h3 {x : X'} (hx : x ∈ j.source) : B x = 1 ∧ b x = 0 :=
    h2 univ isOpen_univ (h.restrOpen _) (fun _ _ => rfl) x ⟨hx, mem_univ x⟩
  refine ⟨fun {x} hx => ?_, fun _ _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨e, W, C, c, he⟩ := h1.exists_lift hx
  refine ⟨e, W, C, c, he.toIsLift, he.isBundleMap, fun {y} hy hy' => ?_⟩
  have h4 := he.apply_eq hy hy'
  rwa [(h3 (he.proj_mem_source hy)).1, (h3 (he.proj_mem_source hy)).2] at h4

end FurtherProofs.Orbifold.QuaternionBundle
