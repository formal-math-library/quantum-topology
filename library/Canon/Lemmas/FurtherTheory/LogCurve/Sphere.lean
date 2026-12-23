/-
Symplectic bases of the sphere.
-/
import Canon.Lemmas.FurtherTheory.SphereForms
import Mathlib.Analysis.Complex.Liouville

/-!
# The sphere has no cycles

A holomorphic form on the sphere is zero, so that a symplectic basis of cycles is empty.

## Main results

* `FurtherTheory.Sphere.eq_zero_of_isHolomorphicForm`: holomorphic forms are zero.
* `FurtherTheory.Sphere.isMarking`: the empty families are a symplectic basis.
* `FurtherTheory.Sphere.eq_zero_of_isMarking`: there is no other.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Manifold OnePoint

namespace FurtherTheory.Sphere

open Canon.Models.RiemannSphereOnePoint SphereForms

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- A holomorphic form on the sphere is zero. -/
theorem eq_zero_of_isHolomorphicForm {f : OnePoint ℂ → ℂ} (hf : IsHolomorphicForm f) : f = 0 := by
  have hd : Differentiable ℂ fun z : ℂ => f z := fun a => by
    have h := hf (a : OnePoint ℂ)
    rw [funext (chartCoeff_coe f a), extChartAt_coe] at h
    exact h.differentiableAt
  have h0 := hf ∞
  rw [extChartAt_infty] at h0
  have hlim : Tendsto (fun z : ℂ => f z) (cocompact ℂ) (𝓝 0) := by
    have h1 : Tendsto (fun w : ℂ => -chartCoeff f ∞ w * w ^ 2) (𝓝 0) (𝓝 0) := by
      have : ContinuousAt (fun w : ℂ => -chartCoeff f ∞ w * w ^ 2) 0 :=
        h0.continuousAt.neg.mul (by fun_prop)
      simpa [ContinuousAt] using this
    have h2 : Tendsto (fun z : ℂ => -chartCoeff f ∞ z⁻¹ * z⁻¹ ^ 2) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact h1.comp tendsto_inv₀_cobounded
    refine h2.congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z (hz : z ≠ 0)
    rw [chartCoeff_infty f (inv_ne_zero hz), inv_inv]
    field_simp
  have hz : ∀ z : ℂ, f z = 0 := fun z => hd.apply_eq_of_tendsto_cocompact z hlim
  funext p
  induction p using OnePoint.rec with
  | coe z => exact hz z
  | infty =>
    have h1 : ∀ᶠ w : ℂ in 𝓝[≠] 0, chartCoeff f ∞ w = 0 := by
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
      rw [chartCoeff_infty f hw, hz, neg_zero, zero_div]
    have h2 := tendsto_nhds_unique (h0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (h1.mono fun w hw => hw.symm))
    rwa [chartCoeff_infty_zero] at h2

/-- Families without members are a symplectic basis. -/
theorem isMarking (A B : Fin 0 → ℝ → OnePoint ℂ) : IsMarking A B where
  contMDiff i := i.elim0
  periodic i := i.elim0
  injOn i := i.elim0
  disjoint i := i.elim0
  meet i := i.elim0
  crossing i := i.elim0
  genus := ⟨Fin.elim0, fun i => i.elim0, fun f hf =>
    ⟨Fin.elim0, by simpa using eq_zero_of_isHolomorphicForm hf, fun _ _ => Subsingleton.elim _ _⟩⟩

/-- A symplectic basis has no members. -/
theorem eq_zero_of_isMarking {g : ℕ} {A B : Fin g → ℝ → OnePoint ℂ} (h : IsMarking A B) :
    g = 0 := by
  obtain ⟨η, hη, hb⟩ := h.genus
  by_contra hg
  obtain ⟨i⟩ : Nonempty (Fin g) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hg)
  obtain ⟨c, -, hc⟩ := hb (η i) (hη i)
  have h0 : ∀ c : Fin g → ℂ, η i = ∑ j, c j • η j := fun c => by
    simp [eq_zero_of_isHolomorphicForm (hη _)]
  have := congrFun ((hc 0 (h0 0)).trans (hc 1 (h0 1)).symm) i
  simp at this

end FurtherTheory.Sphere

end
