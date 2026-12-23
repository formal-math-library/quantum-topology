/-
Definitions and first lemmas: gauges along families of curves.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Product
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.Value

/-!
# Gauges along families of curves: definitions and first lemmas
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {Y : Type*} [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- The velocity of the curves `q (·, y)`. -/
def velocity (I : ModelWithCorners ℝ E H) (q : ℝ × Y → N) (p : ℝ × Y) : TangentSpace I (q p) :=
  mfderiv 𝓘(ℝ, ℝ × Y) I q p (1, 0)

/-- The velocity is a smooth field along the map. -/
theorem contMDiff_velocity {q : ℝ × Y → N} (hq : ContMDiff 𝓘(ℝ, ℝ × Y) I ∞ q) :
    ContMDiff 𝓘(ℝ, ℝ × Y) (I.prod 𝓘(ℝ, E)) ∞
      fun p => (⟨q p, velocity I q p⟩ : TangentBundle I N) := fun p =>
  ((hq.contMDiff_tangentMap (m := ∞) (by simp)) _).comp p (f := fun p =>
    (⟨p, ((1 : ℝ), (0 : Y))⟩ : TangentBundle 𝓘(ℝ, ℝ × Y) (ℝ × Y)))
      (contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const)

/-- The coefficients of the velocity in a gauge are smooth. -/
theorem contDiffAt_coeff_velocity [FiniteDimensional ℝ E] {q : ℝ × Y → N}
    (hq : ContMDiff 𝓘(ℝ, ℝ × Y) I ∞ q) {k : T.Index} {p : ℝ × Y} (hk : q p ∈ T.source k)
    (i : Fin n) :
    ContDiffAt ℝ ∞ (fun p => (T.isLocalFrameOn k).coeff i (q p) (velocity I q p)) p :=
  (contMDiffAt_coeff_comp (T.isLocalFrameOn k) (T.isOpen_source k) hk
    (contMDiff_velocity hq).contMDiffAt i).contDiffAt

end FurtherProofs.InstantonKnot
