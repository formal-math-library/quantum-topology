/-
The values of sections of the half plane with marked points.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Area
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Representative
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.TestMaps

/-!
# The values of sections

A section of the half plane with marked points is equal almost everywhere to one map that is
continuous off these points.  Its value at a point is a continuous linear function of the section,
bounded by the inverse of the weight at the point, up to a constant that does not depend on the
position of the marked points.

## Main results

* `ScaledHalfPlane.eqOn_of_ae_eq`: the continuous map is unique.
* `ScaledHalfPlane.exists_evaluation`: the value at a point.
-/

open MeasureTheory Set Filter Topology
open KnotContact (upperHalf)

noncomputable section

namespace ScaledHalfPlane

/-- A map that is continuous off the marked points is determined there by its values almost
everywhere. -/
theorem eqOn_of_ae_eq {E : Type*} [TopologicalSpace E] [T2Space E] {X : Finset ℂ} {C : ℝ}
    {w : ℂ → ℝ} (hX : IsMarking X) (hw : IsWeight X C w) {v v' : ℂ → E}
    (hv : ContinuousOn v (upperHalf \ X)) (hv' : ContinuousOn v' (upperHalf \ X))
    (h : v =ᵐ[area X w] v') : EqOn v v' (upperHalf \ X) := by
  have h1 := (ae_area_iff hX hw).1 h
  rw [← restrict_upperHalf_diff X] at h1
  refine Measure.eqOn_of_ae_eq h1 hv hv' fun z hz => ?_
  have hXo : IsOpen (X : Set ℂ)ᶜ := X.finite_toSet.isClosed.isOpen_compl
  have h2 : z ∈ closure (interior upperHalf) := by
    rw [convex_upperHalf.closure_interior_eq_closure_of_nonempty_interior
      ⟨Complex.I, by simp [interior_upperHalf]⟩]
    exact subset_closure hz.1
  rw [sdiff_eq, interior_inter, hXo.interior_eq]
  exact hXo.closure_inter ⟨h2, hz.2⟩

/-- **The value** of sections at a point off the marked points. -/
theorem exists_evaluation (d N : ℕ) (M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Finset ℂ) (w : ℂ → ℝ),
    IsMarking X → X.card ≤ N → IsWeight X M w → ∀ (F : ℝ → Submodule ℝ (Fin d → ℂ)),
      ∀ z ∈ upperHalf \ X, ∃ E : sections X w F →L[ℝ] Fin d → ℂ, w z * ‖E‖ ≤ C ∧
        ∀ (ξ : sections X w F) (v : ℂ → Fin d → ℂ), ContinuousOn v (upperHalf \ X) →
          (fun z => (ξ.1 z).1) =ᵐ[area X w] v → E ξ = v z := by
  obtain ⟨C, hC, hrep⟩ := exists_representative d N M
  refine ⟨C, hC, fun X w hX hN hw F z hz => ?_⟩
  choose v hv hvF hvξ hvc _ using fun ξ => hrep X w hX hN hw F ξ
  have huniq (ξ : sections X w F) {u : ℂ → Fin d → ℂ} (hu : ContinuousOn u (upperHalf \ X))
      (h : (fun z => (ξ.1 z).1) =ᵐ[area X w] u) : v ξ z = u z :=
    eqOn_of_ae_eq hX hw (hv ξ) hu ((hvξ ξ).symm.trans h) hz
  let E : sections X w F →ₗ[ℝ] Fin d → ℂ :=
    { toFun ξ := v ξ z
      map_add' ξ η := huniq (ξ + η) (u := v ξ + v η) ((hv ξ).add (hv η)) (by
        filter_upwards [Lp.coeFn_add ξ.1 η.1, hvξ ξ, hvξ η] with z h h₁ h₂
        rw [Submodule.coe_add, h, Pi.add_apply, Pi.add_apply, Prod.fst_add, h₁, h₂])
      map_smul' a ξ := huniq (a • ξ) (u := a • v ξ) ((hv ξ).const_smul a) (by
        filter_upwards [Lp.coeFn_smul a ξ.1, hvξ ξ] with z h h₁
        rw [Submodule.coe_smul, h, Pi.smul_apply, Pi.smul_apply, Prod.smul_fst, h₁]) }
  have hE (ξ) : ‖E ξ‖ ≤ C / w z * ‖ξ‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (hw.pos z hz), mul_comm]
    exact hvc ξ z hz
  refine ⟨E.mkContinuous _ hE, ?_, fun ξ u => huniq ξ⟩
  rw [mul_comm, ← le_div_iff₀ (hw.pos z hz)]
  exact E.mkContinuous_norm_le (div_nonneg hC (hw.pos z hz).le) hE

end ScaledHalfPlane

end
