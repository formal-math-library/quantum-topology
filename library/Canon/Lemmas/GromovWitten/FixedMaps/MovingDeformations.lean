/-
The deformations of a curve that a torus moves.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.FreeEnds

/-!
# Moving deformations

A torus acts on the domain of a fixed stable map by a vector field that turns the covers and is zero
on the contracted curves.  Here we determine the infinitesimal deformations of the domain on which
it acts with a weight `w ≠ 0`: they smooth the nodes at which the weights of the two tangent lines
have the sum `w`.

## Main results

* `GromovWitten.FixedMaps.IsRotation.lieQuadratic_eq_zero`.
* `GromovWitten.FixedMaps.IsRotation.mem_eigenspace_deformationAction`,
  `GromovWitten.FixedMaps.IsRotation.mem_range_deformationAction`.
-/

open Filter Function Set Topology RiemannSurface Canon.Models.RiemannSphereOnePoint OnePoint
  StableMappingClass.Moduli
open scoped Manifold TensorProduct

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

namespace IsRotation

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {S : Set X}
  {ι : Type*} {j : ι → OnePoint ℂ → X} {u : ι → ℂ} {ξ : atlas ℂ X → ℂ → ℂ}

/-- Off the spheres the field vanishes near every point. -/
theorem eventuallyEq_zero [Finite ι] (h : IsRotation S j u ξ) {e : atlas ℂ X} {z : ℂ}
    (hze : z ∈ e.1.target) (hz : ∀ k, e.1.symm z ∉ range (j k)) : ξ e =ᶠ[𝓝 z] fun _ => 0 := by
  have hc : IsClosed (⋃ k, range (j k)) := isClosed_iUnion_of_finite fun k =>
    (isCompact_range (h.mdifferentiable k).continuous).isClosed
  filter_upwards [(e.1.continuousAt_symm hze).preimage_mem_nhds (hc.isOpen_compl.mem_nhds
    (by simpa using hz))] with w hw
  exact h.eq_zero e w (by simpa using hw)

/-- **A rotation of spheres does not move the quadratic differentials**: these are zero on the
spheres, and elsewhere the field is. -/
theorem lieQuadratic_eq_zero [Finite ι] (h : IsRotation S j u ξ) (hS : S.Finite) :
    lieQuadratic hS ⟨ξ, h.mem⟩ = 0 := by
  refine LinearMap.ext fun q => Subtype.ext (funext fun e => funext fun z => ?_)
  change ξ e z * deriv (q.1 e) z + (2 : ℤ) * deriv (ξ e) z * q.1 e z = 0
  by_cases hz : ∃ k, e.1.symm z ∈ range (j k)
  · obtain ⟨k, hk⟩ := hz
    have hq {w : ℂ} (hw : e.1.symm w ∈ range (j k)) : q.1 e w = 0 :=
      quadraticDifferential_cover (h.mdifferentiable k) (h.isOpenEmbedding k) hS.isClosed
        (h.preimage_subset k) q.2 hw
    by_cases hze : z ∈ e.1.target
    · have h1 : q.1 e =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(e.1.continuousAt_symm hze).preimage_mem_nhds
          ((h.isOpenEmbedding k).isOpen_range.mem_nhds hk)] with w hw using hq hw
      rw [h1.deriv_eq, deriv_const, hq hk, mul_zero, mul_zero, add_zero]
    · rw [(h.mem.1 e e).2.1 hze, Pi.zero_apply, zero_mul, hq hk, mul_zero, add_zero]
  · rw [h.eq_zero e z (not_exists.1 hz), zero_mul, zero_add]
    by_cases hze : z ∈ e.1.target
    · rw [(h.eventuallyEq_zero hze (not_exists.1 hz)).deriv_eq, deriv_const, mul_zero, zero_mul]
    · rw [(q.2.1 e e).2.1 fun h' => hze h'.1, Pi.zero_apply, mul_zero]

variable {n : ℕ} {C : NodalCurve n} {j : ι → OnePoint ℂ → C.carrier}
  {ξ : atlas ℂ C.carrier → ℂ → ℂ} {w : ℂ}

/-- **The deformations of a curve that a torus moves.**  The torus turns some spheres of the curve.
For a weight `w ≠ 0`, the deformations on which it acts with this weight are those that smooth the
nodes at which the weights of the two tangent lines have the sum `w`. -/
theorem mem_eigenspace_deformationAction [Finite ι] (h : IsRotation C.specialSet j u ξ)
    (hw : w ≠ 0) {x : Deformations C} :
    x ∈ (deformationAction ⟨ξ, h.mem⟩).eigenspace w ↔ x.1 = 0 ∧
      ∀ k, zeroWeight ξ (C.node k).1 + zeroWeight ξ (C.node k).2 ≠ w → x.2 k = 0 := by
  rw [Module.End.mem_eigenspace_iff, Prod.ext_iff, funext_iff]
  refine and_congr ?_ (forall_congr' fun k => ?_)
  · change x.1 ∘ₗ lieQuadratic C.finite_specialSet ⟨ξ, h.mem⟩ = w • x.1 ↔ _
    rw [h.lieQuadratic_eq_zero, LinearMap.comp_zero, eq_comm, smul_eq_zero, or_iff_right hw]
  · change (zeroWeight ξ (C.node k).1 + zeroWeight ξ (C.node k).2) • x.2 k = w • x.2 k ↔ _
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero, or_iff_not_imp_left]

/-- The part of the deformations that the torus moves consists of those that smooth only nodes at
which the weights of the two tangent lines do not cancel. -/
theorem mem_range_deformationAction [Finite ι] (h : IsRotation C.specialSet j u ξ)
    {x : Deformations C} : x ∈ LinearMap.range (deformationAction ⟨ξ, h.mem⟩) ↔ x.1 = 0 ∧
      ∀ k, zeroWeight ξ (C.node k).1 + zeroWeight ξ (C.node k).2 = 0 → x.2 k = 0 := by
  have h1 (y : Deformations C) : (deformationAction ⟨ξ, h.mem⟩ y).1 = 0 := by
    change y.1 ∘ₗ lieQuadratic C.finite_specialSet ⟨ξ, h.mem⟩ = 0
    rw [h.lieQuadratic_eq_zero, LinearMap.comp_zero]
  have h2 (y : Deformations C) (k) : (deformationAction ⟨ξ, h.mem⟩ y).2 k =
      (zeroWeight ξ (C.node k).1 + zeroWeight ξ (C.node k).2) • y.2 k := rfl
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨h1 y, fun k hk => by rw [h2, hk, zero_smul]⟩
  · refine fun hx => ⟨(0, fun k =>
      (zeroWeight ξ (C.node k).1 + zeroWeight ξ (C.node k).2)⁻¹ • x.2 k),
      Prod.ext ((h1 _).trans hx.1.symm) (funext fun k => ?_)⟩
    rw [h2]
    by_cases hk : zeroWeight ξ (C.node k).1 + zeroWeight ξ (C.node k).2 = 0
    · rw [hk, zero_smul, hx.2 k hk]
    · exact smul_inv_smul₀ hk _

end IsRotation

end GromovWitten.FixedMaps
