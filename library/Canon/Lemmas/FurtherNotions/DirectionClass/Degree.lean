/-
The degree of a map to the circle and a vector field as the value of a cup product.
-/
import Canon.Lemmas.FurtherNotions.DirectionClass.Basic
import Canon.Lemmas.FurtherNotions.DirectionClass.CupIntegral
import Canon.Lemmas.FurtherNotions.DirectionClass.SmoothCycle
import Canon.SeibergWitten.TuraevClass

/-!
# The degree as the value of a cup product

Let `u` be a vector field without zeros on a closed oriented three-manifold with a frame, with
direction `n`, and let `θ` be a map to the circle.

## Main results

* `FurtherNotions.DirectionClass.degree_eq`: the degree of the pair of `θ` and `u`, an integral over the
  manifold, is the value of the class of `θ` on the dual of the pull-back by `n` of the generator of
  the second cohomology of the sphere.
-/

open AlgebraicTopology Manifold Module Set SpinorCocycle
open SeibergWitten.IsHalfChernClass (halfChernForm)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.DirectionClass

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}
  (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {u : (x : M) → TangentSpace I x}
  (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    fun x => (⟨x, u x⟩ : TangentBundle I M)) (hu0 : ∀ x, u x ≠ 0)

/-- The value of a generator of the second cohomology of the sphere on fundamental cycles. -/
theorem IsSphereGenerator.linearCombination_eq_one {φ : singularCocyclesB ℤ S2 ℤ 2}
    (hφ : IsSphereGenerator (Submodule.Quotient.mk φ)) {z : singularChain S2 2}
    (hz : IsFundamentalCycle (sphereOrientation 2) z) :
    Finsupp.linearCombination ℤ (φ : singularCochain S2 ℤ 2) z = 1 := by
  rw [← hφ z hz]
  exact (kronecker_mk_cycleClass_symm φ z hz.boundary_eq_zero).symm

/-- The integral of the half Chern form over a smooth cycle is the value of the class of the
direction. -/
theorem chainIntegral_halfChernForm {φ : singularCocyclesB ℤ S2 ℤ 2}
    (hφ : IsSphereGenerator (Submodule.Quotient.mk φ)) {z : SmoothSimplex I M 2 →₀ ℤ}
    (hz : chainBoundary 1 z = 0) :
    chainIntegral I (halfChernForm he u) z = (Finsupp.linearCombination ℤ
      (singularCochainMap ℤ ℤ 2 (directionMap he hu.continuous hu0) (φ : singularCochain S2 ℤ 2))
        (toSingularChain 2 z) : ℤ) := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hn := contMDiff_directionMap he hu hu0
  have h1 := chainIntegral_eq_mul_integral (sphereOrientation 2) (mem_singularCocycles.1 φ.2)
    (fun μ hμ => hφ.linearCombination_eq_one hμ)
    (SeibergWitten.isSmoothForm_solidAngle.pullback CircleLattice.contMDiff_ofLp_coe)
    (z := pushChain hn 2 z) (by rw [chainBoundary_pushChain, hz, map_zero])
  have h2 : Manifold.integral (𝓡 2) (sphereOrientation 2) (pullback (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ)
      (fun v : S2 => (v : EuclideanSpace ℝ (Fin 3)).ofLp) SeibergWitten.solidAngle) = 4 * Real.pi :=
    CircleLattice.integral_areaForm
  rw [h2, chainIntegral_pushChain, toSingularChain_pushChain,
    ← linearCombination_singularCochainMap_eq (R := ℤ)] at h1
  rw [halfChernForm_eq he hu hu0, chainIntegral_const_smul, inv_mul_eq_iff_eq_mul₀ (by positivity),
    mul_comm (4 * Real.pi)]
  exact h1

/-- Capping by front faces is adjoint to capping by back faces. -/
theorem linearCombination_frontCapChain {X : Type} [TopologicalSpace X] (p q n : ℕ)
    (α : singularCochain X ℤ p) (φ : singularCochain X ℤ q) (μ : singularChain X n) :
    Finsupp.linearCombination ℤ φ (frontCapChain p q n α μ) =
      Finsupp.linearCombination ℤ α (capChain p q n φ μ) := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single s k =>
    simp only [frontCapChain, capChain, Finsupp.linearCombination_single, map_zsmul, smul_eq_mul]
    ring

variable [T2Space M] [SigmaCompactSpace M]

include hu hu0 in
/-- **The degree is the value on the dual of the class of the direction.**  For a smooth cycle `c`
over which the forms of top degree have the integrals over the manifold, the degree of a map `θ` to
the circle and a vector field is the value of the class of `θ` on the cap product of `c` and the
pull-back of a generator of the second cohomology of the sphere by the direction of the field. -/
theorem degree_eq (o : Manifold.Orientation I M) {c : SmoothSimplex I M 3 →₀ ℤ}
    (hc : chainBoundary 2 c = 0)
    (hint : ∀ η : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ, IsSmoothForm I η →
      Manifold.integral I o η = chainIntegral I η c)
    {φ : singularCocyclesB ℤ S2 ℤ 2} (hφ : IsSphereGenerator (Submodule.Quotient.mk φ))
    {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ)
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ ℤ} (hα : IsWindingHom θ α) :
    SeibergWitten.IsTuraevClass.degree o he θ u =
      α (cycleClass ℤ (singularChainComplexB ℤ M) 1 ((singularChainLinearEquivFinsupp ℤ M 1).symm
        (capChain 1 2 3 (singularCochainMap ℤ ℤ 2 (directionMap he hu.continuous hu0)
          (φ : singularCochain S2 ℤ 2)) (toSingularChain 3 c)))) := by
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  have hs := SeibergWitten.isSmoothForm_halfChernForm he u hn
  have hd := SeibergWitten.extDeriv_halfChernForm he u hu0 hn
  have h0 : ∀ x, θ x ≠ 0 := fun x => norm_ne_zero_iff.1 (by rw [hα.2.1]; exact one_ne_zero)
  rw [SeibergWitten.IsTuraevClass.degree,
    hint _ ((CircleLattice.smooth_closed_angularForm hθ hα.2.1).1.wedgeOne _ hs),
    chainIntegral_wedgeOne_angularForm hθ hα.2.1 hs hd hc,
    chainIntegral_halfChernForm he hu hu0 hφ (chainBoundary_turnCap hθ.continuous h0 hc),
    toSingularChain_turnCap, linearCombination_frontCapChain]
  have hz := singularChainBoundary_capChain_eq_zero 1 2 3 rfl
    (singularCochainMap ℤ ℤ 2 (directionMap he hu.continuous hu0) (φ : singularCochain S2 ℤ 2))
    (by
      rw [← singularCochainMap_singularCoboundary, mem_singularCocycles.1 φ.2, map_zero])
    (toSingularChain 3 c) (by rw [singularChainBoundary_toSingularChain, hc, map_zero])
  exact congrArg Int.cast ((kronecker_mk_cycleClass_symm (turnCocycle hα.1 hα.2.1) _ hz).symm.trans
    (singularCocycleEval_turnCocycle hα _))

end FurtherNotions.DirectionClass
