/-
The squares of the classes of degree two of the complex projective plane.
-/
import Canon.Lemmas.FurtherTheory.CraneYetter.CupSquareSum
import Canon.Lemmas.FloerTheory.NegativeDefinite.BlowUp.Plane
import Canon.Lemmas.FundamentalGroup.OpenCover
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.RelativeCohomology.IntegralDetection
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Topology.ConvexPuncture

/-!
# Squares on the complex projective plane with any coefficients

For an abelian group `A` the value on a line identifies `H²(ℂP²; A)` with `A`, and the square of
a class of value `a`, read through a bilinear pairing `m`, takes the value `m a a` on every
fundamental cycle of the complex orientation.

## Main results

* `FurtherTheory.ProjectivePlaneSquare.exists_lineValue`: the identification and the squares.
-/

universe u

open AlgebraicTopology Set Kirby Kirby.ProjectivePlane FloerTheory.NegativeDefinite.BlowUp
open scoped Manifold

namespace FurtherTheory.ProjectivePlaneSquare

/-- The complex projective plane is simply connected: it is the union of an affine chart and the
complement of a point of it, which is homotopy equivalent to the line at infinity. -/
theorem simplyConnectedSpace : SimplyConnectedSpace ProjectivePlane := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Metric.simplyConnectedSpace_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num)
  let e : ContinuousMap.HomotopyEquiv ↥({origin}ᶜ : Set ProjectivePlane)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    { toFun := sphereProj
      invFun := infinityLine
      left_inv := homotopic_infinityLine_sphereProj
      right_inv := by rw [sphereProj_infinityLine] }
  have hi := isOpenEmbedding_chartInv 2
  have h₁ : IsSimplyConnected ({origin}ᶜ : Set ProjectivePlane) := e.simplyConnectedSpace
  have h₂ : IsSimplyConnected (range (chartInv 2)) := by
    rw [← image_univ, hi.isEmbedding.isSimplyConnected_image]
    have : ContractibleSpace ↥(univ : Set (EuclideanSpace ℝ (Fin 4))) :=
      convex_univ.contractibleSpace univ_nonempty
    exact SimplyConnectedSpace.ofContractible _
  refine SimplyConnectedSpace.of_isOpen_union isOpen_compl_singleton hi.isOpen_range
    (eq_univ_of_forall fun x => (em (x = origin)).symm.imp id fun h => ⟨0, h.symm⟩) h₁ h₂ ?_
  have h : ({origin}ᶜ : Set ProjectivePlane) ∩ range (chartInv 2) = chartInv 2 '' (univ \ {0}) := by
    rw [image_sdiff hi.injective, image_univ, image_singleton, inter_comm]
    rfl
  rw [h]
  exact (convex_univ.isSimplyConnected_diff_singleton
    (by rw [finrank_euclideanSpace_fin]; norm_num) isOpen_univ (mem_univ _)).isPathConnected.image
    hi.continuous

/-- A cochain of the plane that vanishes on the cycles is a coboundary. -/
theorem exists_coboundary_of_forall_cycle {A : Type} [AddCommGroup A]
    {φ : singularCochain ProjectivePlane A 2}
    (h : ∀ z, singularChainBoundary ProjectivePlane 2 z = 0 → Finsupp.linearCombination ℤ φ z = 0) :
    ∃ η, singularCoboundary ℤ ProjectivePlane A 1 η = φ := by
  have := simplyConnectedSpace
  have : Subsingleton ((singularChainComplexB ℤ ProjectivePlane).homology 1) :=
    Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace (R := ℤ) ULift.moduleEquiv
  exact exists_singularCoboundary_eq_of_forall_intCycle h

/-- The value of the multiple of a group element by an integral cochain. -/
theorem linearCombination_smul_const {A : Type*} [AddCommGroup A] {S : Type*} (α : S → ℤ) (a : A)
    (c : S →₀ ℤ) :
    Finsupp.linearCombination ℤ (fun σ => α σ • a) c = Finsupp.linearCombination ℤ α c • a := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_smul, mul_smul]

/-- The multiple of a group element by an integral cocycle is a cocycle. -/
theorem smul_const_mem_singularCocycles {A : Type*} [AddCommGroup A]
    {α : singularCochain ProjectivePlane ℤ 2} (hα : singularCoboundary ℤ ProjectivePlane ℤ 2 α = 0)
    (a : A) : (fun σ => α σ • a) ∈ singularCocyclesB ℤ ProjectivePlane A 2 := by
  refine mem_singularCocycles_iff.2 (funext fun σ => ?_)
  have h := congrFun hα σ
  simp only [singularCoboundary_apply_eq_sum, Pi.zero_apply] at h ⊢
  simp only [← smul_assoc, ← Finset.sum_smul, h, zero_smul]

/-- The square of the integral cocycle of value one on a line takes the value one on every
fundamental cycle of the complex orientation. -/
theorem linearCombination_cochainCup_eq_one
    {o : Manifold.Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (ho : ∀ c, (Manifold.Orientation.euclidean 2).PreservesAt o planeParam c)
    {μ : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2}
    (hμ : Manifold.IsFundamentalCycle o μ)
    {α : singularCochain ProjectivePlane ℤ 2} (hα : singularCoboundary ℤ ProjectivePlane ℤ 2 α = 0)
    (hαμ : Finsupp.linearCombination ℤ α (singularChainPush 2 (line isLinePair_infinity) μ) = 1)
    {z : singularChain ProjectivePlane 4}
    (hz : Manifold.IsFundamentalCycle ProjectivePlane.orientation z) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 α α) z = 1 := by
  have hr : singularCoboundary ℝ ProjectivePlane ℝ 2 (fun σ => α σ • (1 : ℝ)) = 0 :=
    (mem_singularCocycles_iff.1 (smul_const_mem_singularCocycles hα (1 : ℝ)) :)
  have h1 := cup_self_eq_one hμ ho hz hr
    ((linearCombination_smul_const α (1 : ℝ) _).trans (by rw [hαμ, one_smul]))
  have h2 : cochainCup (LinearMap.mul ℝ ℝ) 2 2 (fun σ => α σ • (1 : ℝ)) (fun σ => α σ • (1 : ℝ)) =
      fun σ => cochainCup (LinearMap.mul ℤ ℤ) 2 2 α α σ • (1 : ℝ) := funext fun σ => by
    change (α _ • (1 : ℝ)) * (α _ • (1 : ℝ)) = (α _ * α _) • (1 : ℝ)
    rw [smul_mul_smul_comm, one_mul]
  rw [h2, linearCombination_smul_const, zsmul_eq_mul, mul_one] at h1
  exact_mod_cast h1

/-- **Squares on the complex projective plane.**  The second cohomology with coefficients in an
abelian group `A` is `A`, and the square of the class of `a` through a pairing `m` takes the value
`m a a` on every fundamental cycle of the complex orientation. -/
theorem exists_lineValue (A : Type) [AddCommGroup A] :
    ∃ v : singularCohomologyB ℤ ProjectivePlane A 2 ≃ A,
      ∀ z, Manifold.IsFundamentalCycle ProjectivePlane.orientation z →
        ∀ {C : Type u} [AddCommGroup C] (m : A →ₗ[ℤ] A →ₗ[ℤ] C)
          (φ : singularCocyclesB ℤ ProjectivePlane A 2),
          Finsupp.linearCombination ℤ (cochainCup m 2 2 φ.1 φ.1) z =
            m (v (Submodule.Quotient.mk φ)) (v (Submodule.Quotient.mk φ)) := by
  obtain ⟨o, ho⟩ := exists_preservesAt_planeParam
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace o (n := 2)
    finrank_euclideanSpace_fin
  obtain ⟨α, hα, hαμ⟩ := exists_int_cocycle_line_eq_one hμ
  let β : A → singularCocyclesB ℤ ProjectivePlane A 2 := fun a =>
    ⟨fun σ => α σ • a, smul_const_mem_singularCocycles hα a⟩
  let g := singularChainPush 2 (line isLinePair_infinity) μ
  have hg : singularChainBoundary ProjectivePlane 2 g = 0 := by
    rw [singularChainBoundary_singularChainPush, hμ.boundary_eq_zero, map_zero]
  have hβ : ∀ a, cochainEval ℤ A g (β a).1 = a := fun a =>
    (linearCombination_smul_const α a g).trans (by rw [hαμ, one_smul])
  let F : A → singularCohomologyB ℤ ProjectivePlane A 2 := fun a => Submodule.Quotient.mk (β a)
  have hbij : Function.Bijective F := by
    constructor
    · intro a b h
      obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_mk_iff.1 h)
      have h' := congrArg (cochainEval ℤ A g) hη
      rw [cochainEval_apply, linearCombination_singularCoboundary_eq (R := ℤ), hg, map_zero,
        map_sub, hβ, hβ] at h'
      exact sub_eq_zero.1 h'.symm
    · intro x
      obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq x
      refine ⟨cochainEval ℤ A g φ.1, singularCohomologyB.mk_eq_mk_iff.2
        (mem_singularCoboundaries_succ_iff.2 (exists_coboundary_of_forall_cycle fun z hz => ?_))⟩
      obtain ⟨n, w, hw⟩ := exists_boundary_eq_sub_zsmul_line hμ hz
      have hψ := mem_singularCocycles_iff.1
        (Submodule.sub_mem _ (β (cochainEval ℤ A g φ.1)).2 φ.2)
      have h := congrArg (Finsupp.linearCombination ℤ
        ((β (cochainEval ℤ A g φ.1)).1 - φ.1)) hw
      rw [← linearCombination_singularCoboundary_eq (R := ℤ), hψ, Finsupp.linearCombination_zero,
        LinearMap.zero_apply, map_sub, map_zsmul] at h
      have h0 : Finsupp.linearCombination ℤ ((β (cochainEval ℤ A g φ.1)).1 - φ.1) g = 0 := by
        rw [← cochainEval_apply (R := ℤ), map_sub, hβ, sub_self]
      rw [h0, smul_zero, sub_zero] at h
      exact h.symm
  refine ⟨(Equiv.ofBijective _ hbij).symm, fun z hz C _ m φ => ?_⟩
  obtain ⟨a, ha⟩ := hbij.2 (Submodule.Quotient.mk φ)
  have hc : cochainCup m 2 2 (β a).1 (β a).1 =
      fun σ => cochainCup (LinearMap.mul ℤ ℤ) 2 2 α α σ • m a a := funext fun σ => by
    change m (α _ • a) (α _ • a) = (α _ * α _) • m a a
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
  refine Eq.trans ?_ (congrArg (fun b => m b b) ((Equiv.symm_apply_eq
    (Equiv.ofBijective F hbij)).2 ha.symm)).symm
  rw [← LineStateSum.square_eq_of_mk_eq m hz.boundary_eq_zero ha, hc,
    linearCombination_smul_const, linearCombination_cochainCup_eq_one ho hμ hα hαμ hz, one_smul]

end FurtherTheory.ProjectivePlaneSquare
