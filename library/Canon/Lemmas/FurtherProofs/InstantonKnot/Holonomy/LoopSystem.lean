/-
Solid tori whose loops begin together, with gauges parallel along them.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.Transport

/-!
# Systems of loops

A function of holonomies on a three-manifold belongs to finitely many immersed solid tori, families
of loops with parameters in the plane, which agree near the time zero.  With gauges which are
parallel along the loops the connections become paths of imaginary quaternions, and the holonomies
are the transports along them, times those of the reference connection.

## Main definitions

* `FurtherProofs.InstantonKnot.LoopSystem F ι`: loops with parallel gauges.
* `FurtherProofs.InstantonKnot.LoopSystem.form`: a one-form along the loops.
* `FurtherProofs.InstantonKnot.LoopSystem.holonomy`: the holonomies of a connection.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The plane of the parameters of solid tori. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n}

/-- Immersed solid tori whose loops agree near the time zero, with gauges of the bundle which are
parallel along the loops, over a neighbourhood of the times from zero to two periods and of the
parameters in the core. -/
structure LoopSystem (F : QuaternionBundle T) (ι : Type) where
  /-- The loops. -/
  loop : ι → ℝ × Plane → N
  contMDiff_loop (j : ι) : ContMDiff 𝓘(ℝ, ℝ × Plane) I ∞ (loop j)
  injective_mfderiv (j : ι) {p : ℝ × Plane} : ‖p.2‖ ≤ 1 →
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × Plane) I (loop j) p)
  loop_add (j : ι) (t : ℝ) (y : Plane) : loop j (t + 2 * Real.pi, y) = loop j (t, y)
  /-- The times and parameters over which there are gauges. -/
  domain : Set (ℝ × Plane)
  isOpen_domain : IsOpen domain
  /-- The gauges along the loops. -/
  gauge (j : ι) : LoopGauge F (loop j) domain
  /-- The parameters that are used. -/
  core : Set Plane
  norm_lt {y : Plane} : y ∈ core → ‖y‖ < 1
  /-- The loops agree up to this time. -/
  width : ℝ
  width_pos : 0 < width
  width_le : width ≤ Real.pi
  /-- A function which is one at the times and parameters that are used. -/
  bump : ℝ × Plane → ℝ
  contDiff_bump : ContDiff ℝ ∞ bump
  hasCompactSupport_bump : HasCompactSupport bump
  tsupport_bump : tsupport bump ⊆ domain
  bump_eq_one {t : ℝ} {y : Plane} : t ∈ Icc (-width) (4 * Real.pi + width) → y ∈ core →
    bump (t, y) = 1
  /-- The holonomies of the reference connection. -/
  monodromy : ι → Plane → ℍ[ℝ]
  contDiff_monodromy (j : ι) : ContDiff ℝ ∞ (monodromy j)
  hasCompactSupport_monodromy (j : ι) : HasCompactSupport (monodromy j)
  norm_monodromy (j : ι) {y : Plane} : y ∈ core → ‖monodromy j y‖ = 1
  turn_add (j : ι) {t : ℝ} {y : Plane} (v : ℍ[ℝ]) : t ∈ Icc (-width) (2 * Real.pi + width) →
    y ∈ core → (gauge j).turn (t + 2 * Real.pi, y) v =
      star (monodromy j y) * (gauge j).turn (t, y) v * monodromy j y
  loop_eq (j k : ι) {t : ℝ} {y : Plane} : t ∈ Icc (-width) width → y ∈ core →
    loop j (t, y) = loop k (t, y)
  turn_eq (j k : ι) {t : ℝ} {y : Plane} : t ∈ Icc (-width) width → y ∈ core →
    (gauge j).turn (t, y) = (gauge k).turn (t, y)

namespace LoopSystem

variable {F : QuaternionBundle T} {ι : Type} (S : LoopSystem F ι)

/-- A one-form along the loops, cut off. -/
def form (j : ι) (a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (p : ℝ × Plane) : ℍ[ℝ] :=
  S.bump p • (S.gauge j).along a p

/-- The holonomies of a connection around the loops. -/
def holonomy (A : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (y : Plane) (j : ι) : ℍ[ℝ] :=
  S.monodromy j y * PropertyP.transport (fun s => S.form j A (s, y)) (2 * Real.pi)

end LoopSystem

end FurtherProofs.InstantonKnot
