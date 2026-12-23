/-
Slice terms which are gradients of perturbations of the Chern-Simons function.
-/
import Canon.InstantonFloer.Closed.Trajectory
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SliceTerm

/-!
# Slice terms and perturbations

A slice term which is on the twisted connections the gradient of a perturbation of the Chern-Simons
function has the same critical points, and the derivatives of the two gradients agree.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.vectorField_eq_zero_iff`: the critical points.
* `FurtherProofs.PropertyP.SliceTerm.gradientDeriv_eq`: the derivatives.
-/

open scoped Manifold ContDiff Quaternion
open Manifold
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily vectorField)

namespace FurtherProofs.PropertyP.SliceTerm

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {S : SliceTerm e.isFrame q}
  (hS : ∀ A, IsConnection (𝓡 3) q A → P.gradient π A = S.toFun A) {A b : Form M}
  (hA : IsConnection (𝓡 3) q A)

include hS hA

/-- **The critical points of the term** are those of the perturbed Chern-Simons function. -/
theorem vectorField_eq_zero_iff : vectorField P π A = 0 ↔ S.IsCritical A := by
  rw [vectorField, hS A hA]
  exact ⟨fun h => ⟨hA, fun i y => congrFun (congrFun h i) y⟩,
    fun h => funext fun i => funext (h.2 i)⟩

/-- The derivative of the gradient. -/
theorem gradientDeriv_eq (hb : IsConnection (𝓡 3) q b) : P.gradientDeriv π A b = S.deriv A b := by
  funext i y
  have h := S.hasDerivAt 0 i y (hA.line hb)
  have h1 : (fun j z => _root_.deriv (fun s : ℝ => (A + s • b) j z) 0) = b :=
    funext fun j => funext fun z => by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (b j z)).const_add (A j z)).deriv
  rw [h1, zero_smul, add_zero] at h
  rw [PerturbationFamily.gradientDeriv, ← h.deriv]
  congr 1
  funext s
  rw [hS _ ((hA.line hb).isConnection s)]

end FurtherProofs.PropertyP.SliceTerm
