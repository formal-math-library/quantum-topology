/-
The gauge group as the group of automorphisms of the trivial bundle.
-/
import Canon.InstantonFloer.Closed.Connection
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Automorphisms of the trivial bundle

The group `SU(2)` of unit quaternions acts on `M × SU(2)` from the right.  The automorphisms of this
principal bundle over the identity of `M` are the maps `(x, u) ↦ (x, g x u)` for the elements `g` of
the gauge group.

## Main results

* `InstantonFloer.Closed.exists_gaugeGroup_iff_isAutomorphism`
-/

open Metric
open scoped Manifold ContDiff Quaternion

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **The gauge group is the group of automorphisms of the principal bundle `M × SU(2)`**: a map of
this bundle to itself is smooth, lies over the identity of `M` and commutes with the action of
`SU(2)` from the right exactly if it is `(x, u) ↦ (x, g x u)` for an element `g` of the gauge
group. -/
theorem exists_gaugeGroup_iff_isAutomorphism [Fact (Module.finrank ℝ ℍ[ℝ] = 3 + 1)]
    {Φ : M × sphere (0 : ℍ[ℝ]) 1 → M × sphere (0 : ℍ[ℝ]) 1} :
    (∃ g ∈ gaugeGroup M, ∀ x u, (Φ (x, u)).1 = x ∧ ((Φ (x, u)).2 : ℍ[ℝ]) = g x * u) ↔
      ContMDiff ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞ Φ ∧
        (∀ p, (Φ p).1 = p.1) ∧ ∀ x u v, (Φ (x, u * v)).2 = (Φ (x, u)).2 * v := by
  constructor
  · rintro ⟨g, hg, h⟩
    have h₂ : ∀ p : M × sphere (0 : ℍ[ℝ]) 1, g p.1 * p.2 ∈ sphere (0 : ℍ[ℝ]) 1 := fun p =>
      (h p.1 p.2).2 ▸ (Φ p).2.2
    have hs : ContMDiff ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun p : M × sphere (0 : ℍ[ℝ]) 1 => g p.1 * (p.2 : ℍ[ℝ]) :=
      contDiff_mul.comp_contMDiff ((hg.1.comp contMDiff_fst).prodMk_space
        (contMDiff_coe_sphere.comp contMDiff_snd))
    refine ⟨(contMDiff_fst.prodMk (hs.codRestrict_sphere h₂)).congr fun p =>
      Prod.ext (h p.1 p.2).1 (Subtype.ext (h p.1 p.2).2), fun p => (h p.1 p.2).1, fun x u v => ?_⟩
    exact Subtype.ext (by simp [(h x _).2, mul_assoc])
  · rintro ⟨hs, h₁, h₂⟩
    refine ⟨fun x => (Φ (x, 1)).2, ⟨contMDiff_coe_sphere.comp (contMDiff_snd.comp
      (hs.comp (contMDiff_id.prodMk contMDiff_const))), fun x => norm_eq_of_mem_sphere _⟩,
      fun x u => ⟨h₁ _, ?_⟩⟩
    rw [← one_mul u, h₂, one_mul]
    rfl

end InstantonFloer.Closed
