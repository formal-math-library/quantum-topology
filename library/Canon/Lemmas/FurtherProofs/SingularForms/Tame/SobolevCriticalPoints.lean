/-
Critical points of class `L²_k` of the Chern-Simons functional with a tame perturbation.
-/
import Canon.Lemmas.FurtherProofs.SingularForms.SobolevCriticalPoints
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.BanachSpace

/-!
# Critical points of class `L²_k` of tame perturbations

Kronheimer and Mrowka take the critical points of the perturbed Chern-Simons functional among the
connections of class `L²_k`.  For `k ≥ 3` and a tame perturbation these are the smooth critical
points, up to gauge transformations.  They are non-degenerate and irreducible exactly if the smooth
ones are.

## Main results

* `SingularInstanton.IsTame.forall_mem_criticalSet_iff`: **non-degenerate and irreducible critical
  points.**
* `SingularInstanton.IsTame.criticalSet_subset_sobolevCriticalSet`,
  `SingularInstanton.IsTame.exists_gaugeTransform_eq`: smooth critical points.
-/

open scoped Quaternion ContDiff

namespace SingularInstanton

open FurtherProofs.Orbifold

variable {V : Set ℍ[ℝ]} {G : Gram} {A₀ B : Form} {f : Form → ℝ} {k : ℕ}

/-- **Non-degenerate and irreducible critical points.** All critical points of class `L²_k` are
non-degenerate and irreducible exactly if all smooth ones are. -/
theorem IsTame.forall_mem_criticalSet_iff (h : IsTame V G A₀ f) (hk : 3 ≤ k) :
    (∀ β ∈ criticalSet V G A₀ f, HasInjectiveHessian V G A₀ f β ∧ IsIrreducible V β) ↔
      ∀ B ∈ sobolevCriticalSet V G A₀ f k,
        IsSobolevNondegenerate V G A₀ f k B ∧ IsSobolevIrreducible V B := by
  obtain ⟨ζ, T, E, R, _, _, P, hs, -, hf⟩ := h.exists_isSphere
  exact hs.forall_mem_criticalSet_iff (hs.isTermOf hf) hk

/-- **Smooth critical points** are critical points of class `L²_k`. -/
theorem IsTame.criticalSet_subset_sobolevCriticalSet (h : IsTame V G A₀ f) (hk : 3 ≤ k) :
    criticalSet V G A₀ f ⊆ sobolevCriticalSet V G A₀ f k := by
  obtain ⟨ζ, T, E, R, _, _, P, hs, -, hf⟩ := h.exists_isSphere
  exact hs.criticalSet_subset_sobolevCriticalSet (hs.isTermOf hf) hk

/-- **Critical points of class `L²_k`** are smooth after gauge transformations. -/
theorem IsTame.exists_gaugeTransform_eq (h : IsTame V G A₀ f) (hk : 3 ≤ k)
    (hB : B ∈ sobolevCriticalSet V G A₀ f k) : ∃ u : ℍ[ℝ] → ℍ[ℝ],
      ContDiffOn ℝ 1 (fun x => u (‖x‖⁻¹ • x)) {x | ‖x‖⁻¹ • x ∈ V} ∧ (∀ x ∈ V, ‖u x‖ = 1) ∧
        ∃ β ∈ criticalSet V G A₀ f, ∀ᵐ p ∂cylinderMeasure, toQuaternion p.2 ∈ V →
          ∀ a, gaugeTransform u B a (toQuaternion p.2) = β a (toQuaternion p.2) := by
  obtain ⟨ζ, T, E, R, _, _, P, hs, -, hf⟩ := h.exists_isSphere
  obtain ⟨A, -, hA, u, hu, hu1, β, hβ, huA⟩ :=
    hs.exists_gaugeTransform_mem_criticalSet (hs.isTermOf hf) hk hB
  refine ⟨u, hu, hu1, β, hβ, ?_⟩
  filter_upwards [hA] with p hp hV a
  rw [← huA a _ hV, gaugeTransform, gaugeTransform, hp hV]

end SingularInstanton
