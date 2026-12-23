/-
The curvature of connections of a bundle of quaternion algebras over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.CurvatureForm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Push
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Torsion
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Bundle

/-!
# The curvature over orbifolds

The curvature of a connection over an orbifold is computed on the manifold, where the connection is
a one-form for the bundle over the manifold.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.curvature`: the curvature on two vectors of the frame.
* `FurtherProofs.Orbifold.QuaternionBundle.selfDualCurvature`: its self-dual part.
* `FurtherProofs.Orbifold.QuaternionBundle.energyDensity`,
  `FurtherProofs.Orbifold.QuaternionBundle.chargeDensity`: the densities of the energy and of the
  second Chern number.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.curvature_proj`: the curvature at all points of the
  manifold.
* `FurtherProofs.Orbifold.QuaternionBundle.curvature_eq`: the curvature in terms of the reference
  connection.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

section Curvature

variable {n : ℕ} {T : MetricFrame I X n} (F : QuaternionBundle T)
  (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ])

/-- The curvature on the vectors `i` and `j` of the frame. -/
def curvature (i j : Fin n) (x : X) : ℍ[ℝ] := F.onCover.curvature (A ∘ proj) i j (lift x)

/-- The curvature is antisymmetric. -/
theorem curvature_swap (i j : Fin n) (x : X) : F.curvature A i j x = -F.curvature A j i x :=
  F.onCover.curvature_swap _ _ _ _

variable [I.Boundaryless] {F A}

/-- The curvature of the reference connection is the same at all points over a point. -/
private theorem curvature_zero_lift (i j : Fin n) (y : Cover I X) :
    F.onCover.curvature 0 i j (lift (proj y)) = F.onCover.curvature 0 i j y := by
  have h0 := InstantonKnot.MetricBundle.isSmooth_zero (F := F.onCover.forms)
  have h1 := InstantonKnot.QuaternionBundle.isSmooth_curvatureForm h0
  have h2 (m : Move I X) {u : Cover I X} (hu : u ∈ (move m).source) (hr : u ∈ regular) :
      F.onCover.curvatureForm 0 (move m u) = F.onCover.curvatureForm 0 u :=
    PiLp.ext fun i => PiLp.ext fun j => (InstantonKnot.QuaternionBundle.curvature_comp
      (F' := F.onCover) (F := F.onCover) (F.toMetricBundle.isIdentification_move m) ⟨hu, hr⟩
        (h0.isDiffAt (move m u)) i j).symm
  have h3 {u : Cover I X} (hu : u ∈ regular) : F.onCover.curvatureForm 0 u =
      F.onCover.curvatureForm 0 (lift (proj u)) := by
    have h4 := h2 (base u) (lift_mem_source u)
      ((move_mem_regular_iff _ (lift_mem_source u)).1 (by rwa [move_base]))
    rwa [move_base] at h4
  have h5 := F.toMetricBundle.forms.forms.eq_of_proj_eq isOpen_univ (fun w _ => h1.isSmoothAt w)
    (fun w hw z _ hwz => ?_) (mem_univ (lift (proj y))) (mem_univ y) (proj_lift _)
  · exact congrArg (fun p : PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℍ[ℝ] => p i j) h5
  · have hz : z ∈ (regular : Set (Cover I X)) := by
      rw [← lift_mem_regular_iff, ← hwz, lift_mem_regular_iff]
      exact hw.2
    rw [h3 hw.2, hwz, ← h3 hz]

/-- **The curvature** in terms of the difference from the reference connection. -/
theorem curvature_eq {x : X} (hA : F.forms.IsDiffAt A x) (i j : Fin n) :
    F.curvature A i j x = F.curvature 0 i j x + F.extDeriv A i j x + ⁅A x i, A x j⁆ := by
  have h := InstantonKnot.QuaternionBundle.curvature_eq (F := F.onCover) hA.lift i j
  rwa [Function.comp_apply, proj_lift] at h

/-- **The curvature on the manifold over the orbifold.** -/
theorem curvature_proj {y : Cover I X} (hA : F.forms.IsDiffAt A (proj y)) (i j : Fin n) :
    F.onCover.curvature (A ∘ proj) i j y = F.curvature A i j (proj y) := by
  refine (InstantonKnot.QuaternionBundle.curvature_eq (F := F.onCover) hA.cover i j).trans
    (Eq.trans ?_ (curvature_eq hA i j).symm)
  have h1 : F.onCover.extDeriv (A ∘ proj) i j y = F.extDeriv A i j (proj y) :=
    congrArg₂ (fun a b : PiLp 2 fun _ : Fin n => ℍ[ℝ] => a j - b i) (hA.deriv_proj i)
      (hA.deriv_proj j)
  rw [h1, ← curvature_zero_lift]
  rfl

end Curvature

variable {T : MetricFrame I X 4} (F : QuaternionBundle T) (A : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ])
  (x : X)

/-- The self-dual part of the curvature. -/
def selfDualCurvature (i : Fin 3) (x : X) : ℍ[ℝ] :=
  PropertyP.selfDual (fun j k => F.curvature A j k x) i

/-- The density of the energy, the square of the curvature. -/
def energyDensity : ℝ :=
  ∑ i : Fin 3, (‖F.curvature A 0 i.succ x‖ ^ 2 +
    ‖F.curvature A (i + 1).succ (i + 2).succ x‖ ^ 2)

/-- The density of the second Chern number, up to a factor: minus the pairing of the components of
the curvature on complementary planes. -/
def chargeDensity : ℝ :=
  -∑ i : Fin 3, ⟪F.curvature A 0 i.succ x, F.curvature A (i + 1).succ (i + 2).succ x⟫

theorem energyDensity_nonneg : 0 ≤ F.energyDensity A x := F.onCover.energyDensity_nonneg _ _

/-- **The energy is the norm of the self-dual part plus twice the charge.** -/
theorem energyDensity_eq : F.energyDensity A x =
    ∑ i, ‖F.selfDualCurvature A i x‖ ^ 2 + 2 * F.chargeDensity A x :=
  F.onCover.energyDensity_eq _ _

theorem abs_chargeDensity_le : |F.chargeDensity A x| ≤ F.energyDensity A x :=
  F.onCover.abs_chargeDensity_le _ _

variable [I.Boundaryless] {F A} {y : Cover I X} (hA : F.forms.IsDiffAt A (proj y))
include hA

theorem selfDualCurvature_proj (i : Fin 3) :
    F.onCover.selfDualCurvature (A ∘ proj) i y = F.selfDualCurvature A i (proj y) := by
  simp only [selfDualCurvature, InstantonKnot.QuaternionBundle.selfDualCurvature,
    curvature_proj hA]

theorem energyDensity_proj :
    F.onCover.energyDensity (A ∘ proj) y = F.energyDensity A (proj y) := by
  simp only [energyDensity, InstantonKnot.QuaternionBundle.energyDensity, curvature_proj hA]

theorem chargeDensity_proj :
    F.onCover.chargeDensity (A ∘ proj) y = F.chargeDensity A (proj y) := by
  simp only [chargeDensity, InstantonKnot.QuaternionBundle.chargeDensity, curvature_proj hA]

end FurtherProofs.Orbifold.QuaternionBundle
