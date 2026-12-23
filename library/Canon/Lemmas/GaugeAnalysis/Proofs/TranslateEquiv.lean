/-
The Euler structures of a closed oriented three-manifold are read in its first homology.
-/
import Canon.Lemmas.EulerStructure.DifferenceClass.Proofs.Surjective
import Canon.Lemmas.EulerStructure.DifferenceClass.Proofs.TwistClass
import Canon.Lemmas.EulerStructure.TranslateTwist
import Canon.Lemmas.EulerStructure.TubeTwist
import Canon.Lemmas.FurtherTheory.ChargeChern.Proofs.KnotClass
import Canon.Lemmas.InstantonFloer.Closed.Proofs.FrameExists

/-!
# Euler structures and first homology

On a closed connected oriented three-manifold the cap product of the fundamental cycle with the
cochain of a vector field classifies the Euler structures by first homology, and a translate by a
class adds the class.

## Main results

* `GaugeAnalysis.exists_equiv_isTranslate`: the bijection with first homology.
-/

open scoped Manifold ContDiff
open Set AlgebraicTopology SmoothEulerStructure SpinorCocycle

noncomputable section

namespace GaugeAnalysis

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- Euler structures are read in first homology so that a translate by `h` adds `h`. -/
theorem exists_equiv_isTranslate (o : Manifold.Orientation (𝓡 3) M) :
    ∃ δ : SmoothEulerStructure (𝓡 3) M ≃ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)),
      ∀ h s t, IsTranslate h s t ↔ δ t = δ s + h := by
  obtain ⟨F⟩ := InstantonFloer.Closed.nonempty_orientedFrame o
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace o (n := 3)
    finrank_euclideanSpace_fin
  -- the cap product of a field and its class
  let z : ∀ u : ∀ x : M, TangentSpace (𝓡 3) x, IsRelativeVectorField (𝓡 3) u → singularChain M 1 :=
    fun u hu => capChain 1 2 3 (cochain (fieldMap F.isFrame u hu)) μ
  have hz : ∀ u hu, singularChainBoundary M 1 (z u hu) = 0 := fun u hu =>
    singularChainBoundary_capChain_eq_zero 1 2 3 rfl _
      (singularCoboundary_cochain_fieldMap F.isFrame hu) μ hμ.boundary_eq_zero
  let cl : singularChain M 1 → (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) := fun c =>
    cycleClass ℤ (singularChainComplexB ℤ M) 1 ((singularChainLinearEquivFinsupp ℤ M 1).symm c)
  have hcl : ∀ u hu v hv, cl (z u hu) = cl (z v hv) ↔ mk u hu = mk v hv := fun u hu v hv =>
    (cycleClass_symm_eq_iff _ _ (hz u hu) (hz v hv)).trans
      ⟨fun h => mk_eq_mk_of_capChain_sub_mem F.isFrame hu hv hμ h, fun h =>
        capChain_sub_mem_of_homologous F.isFrame hu hv (Quotient.exact h) hμ.boundary_eq_zero⟩
  have hsurj : ∀ h, ∃ u hu, cl (z u hu) = h := fun h => by
    obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ 1 h
    obtain ⟨c, rfl⟩ := (singularChainLinearEquivFinsupp ℤ M 1).symm.surjective x
    have hc : singularChainBoundary M 1 c = 0 := by
      have h1 := LinearMap.congr_fun (singularChainBoundary_comp_singularChainLinearEquivFinsupp
        (X := M) 0) ((singularChainLinearEquivFinsupp ℤ M 1).symm c)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
      rw [h1, (isCycle_succ_iff ℤ 0 _).1 hx, map_zero]
    obtain ⟨u, hu, h1⟩ := exists_capChain_sub_mem F.isFrame hμ hc
    exact ⟨u, hu, (cycleClass_symm_eq_iff _ _ (hz u hu) hc).2 h1⟩
  let δ : SmoothEulerStructure (𝓡 3) M ≃ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) :=
    Equiv.ofBijective (Quotient.lift (fun u => cl (z u.1 u.2)) fun u v huv =>
      (hcl _ _ _ _).2 (Quotient.sound huv)) ⟨fun s t => by
        induction s using Quotient.ind with | _ u
        induction t using Quotient.ind with | _ v
        exact (hcl _ _ _ _).1, fun h => by
        obtain ⟨u, hu, h⟩ := hsurj h
        exact ⟨mk u hu, h⟩⟩
  -- a twist adds the knot
  have hadd : ∀ h s t, IsTranslate h s t → δ t = δ s + h := fun h s t hst => by
    obtain ⟨V, γ, u, v, hu, hv, huv, hγ, rfl, rfl, rfl⟩ := (isTranslate_iff_exists_isTwist o).1 hst
    have h1 := capChain_sub_sub_mem_of_isTwist F hμ hu hv huv
    rw [show tubeLoop ⟨V, huv.1.continuous⟩ 0 = SingularSimplex.ofMap γ from
      congrArg SingularSimplex.ofMap (ContinuousMap.ext fun x => (hγ x).symm)] at h1
    have h2 : singularChainBoundary M 1 (Finsupp.single (SingularSimplex.ofMap γ) 1) = 0 := by
      obtain ⟨a, ha⟩ := h1
      have h3 := congrArg (singularChainBoundary M 1) ha
      rwa [singularChainBoundary_singularChainBoundary_succ 1 a, map_sub, map_sub, hz v hv, hz u hu,
        sub_self, zero_sub, eq_comm, neg_eq_zero] at h3
    refine ((cycleClass_symm_eq_iff (z v hv) (z u hu + Finsupp.single (SingularSimplex.ofMap γ) 1)
      (hz v hv) (by rw [map_add, hz u hu, h2, add_zero])).2 (by rwa [sub_sub] at h1)).trans ?_
    rw [map_add, cycleClass_add ℤ 1 _ _ (isCycle_singularChainLinearEquivFinsupp_symm _ (hz u hu))
      (isCycle_singularChainLinearEquivFinsupp_symm _ h2)]
    have h3 : cl (Finsupp.single (SingularSimplex.ofMap γ) 1) = cycleClass ℤ
        (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 γ) :=
      congrArg (cycleClass ℤ (singularChainComplexB ℤ M) 1)
        ((LinearEquiv.symm_apply_eq _).2 (singularChainLinearEquivFinsupp_ofSimplex ℤ 1 γ).symm)
    exact congrArg (cl (z u hu) + ·) h3
  refine ⟨δ, fun h s t => ⟨hadd h s t, fun ht => ?_⟩⟩
  obtain ⟨K, V, γ, hγ, hh⟩ := FurtherTheory.ChargeChern.exists_knot_of_class o h
  obtain ⟨u, v, hu, hv, rfl, huv⟩ := Manifold3.ZeroSurgery.exists_twist V s
  have h1 := IsTranslate.of_isTwistOn V hu hv hγ hh huv
  rwa [δ.injective (ht.trans (hadd _ _ _ h1).symm)]

end GaugeAnalysis
