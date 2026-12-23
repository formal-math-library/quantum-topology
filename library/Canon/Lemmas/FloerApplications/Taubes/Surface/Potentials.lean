/-
Potentials on a punctured surface as parts of order zero of bounded operators.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.WeightedSolution

/-!
# Bounded potentials on a punctured surface

A potential that has limits at the punctures is bounded, so it is the part of order zero of an
operator between Banach spaces.

## Main definition

* `FarFloer.Taubes.IsSurfacePotential.toPotential hX hT`: the part of order zero.

## Main result

* `FarFloer.Taubes.IsSurfacePotential.exists_norm_le`: potentials are bounded.
-/

universe u

open Complex EmbeddedContact Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes.IsSurfacePotential

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
  [CompactSpace v.Domain] [T1Space v.Domain]

/-- Potentials are bounded functions. -/
theorem exists_norm_le (hT : IsSurfacePotential v σ l T A) : ∃ C : ℝ, ∀ z, ‖T z‖ ≤ C := by
  refine exists_norm_le_of_punctures hT.contMDiffOn.continuousOn fun p hp => ?_
  have hA := hT.isSymmetricLoop p hp
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    (hA.periodic.isBounded_of_continuous one_ne_zero hA.contDiff.continuous)
  refine ⟨1 + C, ?_⟩
  filter_upwards [(hT.tendsto p hp).norm.eventually_le_const (by simp : ‖(0 : ℂ →L[ℝ] ℂ)‖ < 1)]
    with z hz
  have h1 := norm_le_norm_sub_add (endTurn v p (σ p) (l p) z • T z)
    (A p (endCoordinate v p (σ p) z).im)
  rw [norm_smul, norm_endTurn, one_mul] at h1
  exact h1.trans (add_le_add hz (hC _ (mem_range_self _)))

/-- A potential as the part of order zero of an operator. -/
def toPotential [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X)
    (hT : IsSurfacePotential v σ l T A) : (testSpace hX).potentials :=
  ⟨.mk T hT.exists_norm_le, TestSpace.mem_potentials fun f hf =>
    ⟨hT.contMDiffOn.clm_apply hf.1, fun p hp => (hf.2 p hp).mono fun z hz => by
      simp only [BoundedMap.mk_apply, hz, Pi.zero_apply, map_zero]⟩⟩

end FarFloer.Taubes.IsSurfacePotential
