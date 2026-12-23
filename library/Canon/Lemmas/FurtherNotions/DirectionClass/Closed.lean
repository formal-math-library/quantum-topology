/-
The degree of a map to the circle and a vector field on a closed three-manifold.
-/
import Canon.Lemmas.AlgebraicTopology.CapClass
import Canon.Lemmas.Manifold.Integral.FundamentalCycleModels
import Canon.Lemmas.FurtherNotions.DirectionClass.Degree

/-!
# The degree on a closed three-manifold

Let `u` be a vector field without zeros on a closed oriented three-manifold `M` with a frame, with
direction `n`, let `θ` be a map to the circle, and let `μ` be the generator of the second cohomology
of the sphere.

## Main results

* `FurtherNotions.DirectionClass.degree_eq_capChain`: the degree of the pair of `θ` and `u` is the value
  of the class of `θ` on the dual of `n^* μ`.
* `FurtherNotions.DirectionClass.degree_eq_cochainCup`: it is the value on the fundamental class of the
  product of the class of `θ` and `n^* μ`.
* `FurtherNotions.DirectionClass.degree_eq_linearCombination_capChain`: it is the value of `n^* μ` on
  the dual of the class of `θ`.
-/

open AlgebraicTopology Manifold Module Set SpinorCocycle
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.DirectionClass

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M]

section SmoothCycle

variable [IsManifold I ∞ M]

/-- The chain is homologous to a smooth cycle over which the forms of top degree have the integrals
over the manifold. -/
def HasSmoothCycle (o : Manifold.Orientation I M) (z : singularChain M 3) : Prop :=
  ∃ c : SmoothSimplex I M 3 →₀ ℤ, chainBoundary 2 c = 0 ∧
    (∃ w, singularChainBoundary M 4 w = toSingularChain 3 c - z) ∧
    ∀ η : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ, IsSmoothForm I η →
      Manifold.integral I o η = chainIntegral I η c

end SmoothCycle

/-- The fundamental cycles of a closed three-manifold are homologous to smooth ones. -/
theorem hasSmoothCycle {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [BoundarylessManifold I M] {o : Manifold.Orientation I M}
    {z : singularChain M 3} (hz : IsFundamentalCycle o z) : HasSmoothCycle o z := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨⟨c, hc⟩, hint⟩ := exists_smoothFundamentalCycle_integral_eq (m := 2)
    finrank_euclideanSpace_fin o
  refine ⟨c, toSingularChain_injective 2 ?_, hz.exists_boundary_eq_sub hc, hint⟩
  rw [← singularChainBoundary_toSingularChain, map_zero, hc.boundary_eq_zero]

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M} {z : singularChain M 3}
  {e : Fin 3 → (x : M) → TangentSpace I x}
  (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {u : (x : M) → TangentSpace I x}
  (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    fun x => (⟨x, u x⟩ : TangentBundle I M)) (hu0 : ∀ x, u x ≠ 0)

include hu hu0 in
/-- **The degree is a value on the dual of the class of the direction.** -/
theorem degree_eq_capChain (hz : HasSmoothCycle o z) (hz0 : singularChainBoundary M 3 z = 0)
    {φ : singularCocyclesB ℤ S2 ℤ 2} (hφ : IsSphereGenerator (Submodule.Quotient.mk φ))
    {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ)
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ ℤ} (hα : IsWindingHom θ α) :
    SeibergWitten.IsTuraevClass.degree o he θ u =
      α (cycleClass ℤ (singularChainComplexB ℤ M) 1 ((singularChainLinearEquivFinsupp ℤ M 1).symm
        (capChain 1 2 3 (singularCochainMap ℤ ℤ 2 (directionMap he hu.continuous hu0)
          (φ : singularCochain S2 ℤ 2)) z))) := by
  obtain ⟨c, hc, hw, hint⟩ := hz
  rw [degree_eq he hu hu0 o hc hint hφ hθ hα]
  have h0 : singularCoboundary ℤ M ℤ 2 (singularCochainMap ℤ ℤ 2 (directionMap he hu.continuous hu0)
      (φ : singularCochain S2 ℤ 2)) = 0 := by
    rw [← singularCochainMap_singularCoboundary, mem_singularCocycles.1 φ.2, map_zero]
  refine congrArg (fun y => (α y : ℝ)) (cycleClass_capChain_eq (p := 1) (q := 2) h0 h0 ?_ ?_ hz0 hw)
  · rw [sub_self]
    exact Submodule.zero_mem _
  · show singularChainBoundary M 3 (toSingularChain 3 c) = 0
    rw [singularChainBoundary_toSingularChain, hc, map_zero]

include hu hu0 in
/-- **The degree is the value of a cup product** on the fundamental class. -/
theorem degree_eq_cochainCup (hz : HasSmoothCycle o z) (hz0 : singularChainBoundary M 3 z = 0)
    {φ : singularCocyclesB ℤ S2 ℤ 2} (hφ : IsSphereGenerator (Submodule.Quotient.mk φ))
    {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (h1 : ∀ x, ‖θ x‖ = 1) :
    SeibergWitten.IsTuraevClass.degree o he θ u =
      (Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 2 (factorCochain θ)
        (singularCochainMap ℤ ℤ 2 (directionMap he hu.continuous hu0)
          (φ : singularCochain S2 ℤ 2))) z : ℤ) := by
  have h0 : singularCoboundary ℤ M ℤ 2 (singularCochainMap ℤ ℤ 2 (directionMap he hu.continuous hu0)
      (φ : singularCochain S2 ℤ 2)) = 0 := by
    rw [← singularCochainMap_singularCoboundary, mem_singularCocycles.1 φ.2, map_zero]
  obtain ⟨α, hα⟩ := exists_isWindingHom hθ.continuous h1
  rw [degree_eq_capChain he hu hu0 hz hz0 hφ hθ hα]
  refine congrArg Int.cast ((singularCocycleEval_turnCocycle hα _).symm.trans
    ((kronecker_mk_cycleClass_symm (turnCocycle hα.1 hα.2.1) _
      (singularChainBoundary_capChain_eq_zero 1 2 3 rfl _ h0 z hz0)).trans ?_))
  exact linearCombination_capChain_eq_cochainCupAux 1 2 3 _ _ z

include hu hu0 in
/-- **The degree is the value of the class of the direction** on the dual of the class of the map to
the circle. -/
theorem degree_eq_linearCombination_capChain (hz : HasSmoothCycle o z)
    (hz0 : singularChainBoundary M 3 z = 0)
    {φ : singularCocyclesB ℤ S2 ℤ 2} (hφ : IsSphereGenerator (Submodule.Quotient.mk φ))
    {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (h1 : ∀ x, ‖θ x‖ = 1) {b : singularCochain M ℤ 1}
    (hb : b - factorCochain θ ∈ singularCoboundariesB ℤ M ℤ 1) :
    SeibergWitten.IsTuraevClass.degree o he θ u =
      (Finsupp.linearCombination ℤ (singularCochainMap ℤ ℤ 2 (directionMap he hu.continuous hu0)
        (φ : singularCochain S2 ℤ 2)) (capChain 2 1 3 b z) : ℤ) := by
  set ψ := singularCochainMap ℤ ℤ 2 (directionMap he hu.continuous hu0) (φ : singularCochain S2 ℤ 2)
  have h0 : singularCoboundary ℤ M ℤ 2 ψ = 0 := by
    rw [← singularCochainMap_singularCoboundary, mem_singularCocycles.1 φ.2, map_zero]
  have hb0 : b ∈ singularCocyclesB ℤ M ℤ 1 := by
    rw [← sub_add_cancel b (factorCochain θ)]
    exact add_mem (singularCoboundaries_le_singularCocycles _ hb)
      (turnCocycle hθ.continuous h1).2
  have e1 := linearCombination_eq_zero_of_mem_singularCoboundaries
    (cochainCupAux_mem_singularCoboundaries_left (LinearMap.mul ℤ ℤ) hb
      (mem_singularCocycles.2 h0) 3 rfl) z hz0
  have e2 := linearCombination_eq_zero_of_mem_singularCoboundaries (n := 2)
    (cochainCupAux_sub_mem_singularCoboundaries (p := 1) (q := 2) (LinearMap.mul ℤ ℤ) hb0
      (mem_singularCocycles.2 h0)) z hz0
  have hflip : (LinearMap.mul ℤ ℤ).flip = LinearMap.mul ℤ ℤ := by
    ext
    simp
  rw [map_sub, LinearMap.sub_apply, linearCombination_sub_fun, sub_eq_zero] at e1
  rw [hflip, linearCombination_sub_fun, sub_eq_zero] at e2
  rw [degree_eq_cochainCup he hu hu0 hz hz0 hφ hθ h1, linearCombination_capChain_eq_cochainCupAux]
  refine congrArg Int.cast (e1.symm.trans (e2.trans ?_))
  norm_num

end FurtherNotions.DirectionClass
