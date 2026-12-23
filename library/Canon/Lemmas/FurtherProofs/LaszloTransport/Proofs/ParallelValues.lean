/-
The values of flat sections of the projectivised Verlinde bundle at two points.
-/
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Proofs.Exists

/-!
# Values of flat sections at two points

Parallel transport along a path of Teichmüller space gives the values of all flat sections at one
point by a linear isomorphism from those at another, up to scalars.

## Main results

* `LaszloTransport.exists_transport`.
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open scoped MatrixGroups

noncomputable section

namespace LaszloTransport

variable {g n m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}

/-- **The values of flat sections at two points** correspond under a linear isomorphism, up to
scalars. -/
theorem exists_transport (hu : Q.IsConnectionForm k u)
    (hJ : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t m X,
      DifferentiableAt ℝ (fun τ => Q.complexStructure (c τ) (hc.1 τ) m X) t)
    (hCJ : ∀ h h', ∀ e : SameMarkedStructure h h', ∀ m,
      Q.complexStructure h e.1 m = Q.complexStructure h' e.2.1 m)
    (hfr : HasSmoothFrames Q k) (C : TeichmullerCoordinates g m)
    {h h' : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    (hh' : IsTeichmullerPoint h') :
    ∃ P : Q.verlindeFibre k h hh ≃ₗ[ℂ] Q.verlindeFibre k h' hh',
      ∀ S (hS : Q.IsFlatSection k u S), ∃ a : ℂ, S h' = a • (P ⟨S h, (hS.1 h hh).1⟩).1 := by
  set y₀ := C.coord h
  set y₁ := C.coord h'
  set c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ) := fun r => C.lift (y₀ + r • (y₁ - y₀))
  have hc : IsSmoothMarkingCurve c := C.isSmoothMarkingCurve_line y₀ (y₁ - y₀)
  have e₀ : SameMarkedStructure (c 0) h := by
    rw [show c 0 = C.lift y₀ by simp [c]]
    exact C.same_lift_coord h hh
  have e₁ : SameMarkedStructure (c 1) h' := by
    rw [show c 1 = C.lift y₁ by simp [c]]
    exact C.same_lift_coord _ hh'
  have hV₀ := verlindeFibre_congr (k := k) hh (hc.1 0) fun m => (hCJ _ _ e₀ m).symm
  have hV₁ := verlindeFibre_congr (k := k) (hc.1 1) hh' (hCJ _ _ e₁)
  obtain ⟨P, hP⟩ := exists_parallelTransport hu hJ hfr hc
  refine ⟨LinearEquiv.ofEq _ _ hV₀ ≪≫ₗ P ≪≫ₗ LinearEquiv.ofEq _ _ hV₁, fun S hS => ?_⟩
  obtain ⟨R, hR0, hR⟩ := exists_isParallelAlong hu hJ hfr hc (hS.1 _ (hc.1 0)).1
  obtain ⟨b, hb⟩ := exists_eq_smul_of_isFlatSection hu hJ hfr hc hS hR hR0
  obtain ⟨a₀, ha₀⟩ := hS.2.1 _ _ e₀.1 hh e₀
  obtain ⟨a₁, ha₁⟩ := hS.2.1 _ _ e₁.1 hh' e₁
  have hne : a₀ ≠ 0 := fun h0 => (hS.1 h hh).2 (by rw [ha₀, h0, zero_smul])
  have e : LinearEquiv.ofEq _ _ hV₀ ⟨S h, (hS.1 h hh).1⟩ =
      a₀ • (⟨S (c 0), (hS.1 _ (hc.1 0)).1⟩ : Q.verlindeFibre k (c 0) (hc.1 0)) := Subtype.ext ha₀
  refine ⟨a₁ * b * a₀⁻¹, ?_⟩
  change _ = _ • (P (LinearEquiv.ofEq _ _ hV₀ ⟨S h, (hS.1 h hh).1⟩)).1
  rw [e, map_smul, Submodule.coe_smul, hP _ R hR hR0, smul_smul, inv_mul_cancel_right₀ hne, ha₁, hb,
    smul_smul]

end LaszloTransport

end
