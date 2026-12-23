/-
Homomorphisms from fundamental groups lift to central extensions when they lift on maps that
generate the second homology.
-/
import Canon.Lemmas.FundamentalGroup.CentralExtensionLift
import Canon.Lemmas.FundamentalGroup.TorusHom
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.SingularHomology.Basic

/-!
# Central lifting and generators of the second homology

Let `X` be a path-connected space with projective first homology and `g i : Y i → X` maps from
path-connected spaces whose images in the second homology of `X` generate it.  A homomorphism
from `π₁(X, x)` to a group `Q` lifts to a central extension of `Q` as soon as its composite with
each `g i` does.  For tori the condition says that preimages of the images of the two generators
commute.

## Main results

* `AlgebraicTopology.exists_singularCoboundary_eq_of_generators`: a two-cocycle whose pull-backs
  along generators of the second homology are coboundaries is a coboundary.
* `FundamentalGroup.exists_lift_of_central_of_generators`: the lift.
* `FundamentalGroup.exists_lift_of_central_of_tori`: the lift when tori generate.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
  {A : Type v} [AddCommGroup A] [Module R A]

/-- In a path-connected space with projective first homology, a two-cocycle whose pull-backs
along maps that generate the second homology are coboundaries is a coboundary. -/
theorem exists_singularCoboundary_eq_of_generators
    [Module.Projective R ((singularChainsOver R X).homology 1)] {ι : Type*} (Y : ι → Type u)
    [∀ i, TopologicalSpace (Y i)] (g : ∀ i, C(Y i, X))
    (hspan : ⨆ i, LinearMap.range (((singularHomologyFunctor (ModuleCat.{max u w} R) 2).obj
      (ModuleCat.of R (ULift.{u} R))).map (TopCat.ofHom (g i))).hom = ⊤)
    {φ : singularCochain X A 2} (hφ : singularCoboundary R X A 2 φ = 0)
    (hpull : ∀ i, ∃ b, singularCoboundary R (Y i) A 1 b = singularCochainMap R A 2 (g i) φ) :
    ∃ ψ : singularCochain X A 1, singularCoboundary R X A 1 ψ = φ := by
  obtain ⟨k, hk⟩ := exists_filling_of_projective_homology_one R X
  obtain ⟨ψ, hψ⟩ := (singularChainEval_bijective (X := X) (A := A) R 1).2
    ((singularChainEval R 2 φ).comp k)
  refine ⟨ψ, (singularChainEval_bijective R 2).1 (LinearMap.ext fun c => ?_)⟩
  obtain ⟨z, hz⟩ := exists_iCycles_eq_of_d_eq_zero R
    (c - k (((singularChainsOver R X).d 2 1).hom c)) (by rw [map_sub, hk, sub_self])
  let a : singularCohomologyB R X A 2 :=
    Submodule.Quotient.mk ⟨φ, mem_singularCocycles_iff.2 hφ⟩
  have ha : ∀ i, singularCohomologyB.map R A 2 (g i) a = 0 := fun i => by
    obtain ⟨b, hb⟩ := hpull i
    rw [singularCohomologyB.map_mk]
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨b, hb⟩
  have hker : (⊤ : Submodule R _) ≤ LinearMap.ker (singularCohomologyB.kronecker R X A 2 a) := by
    rw [← hspan, iSup_le_iff]
    rintro i _ ⟨h, rfl⟩
    rw [LinearMap.mem_ker, ← singularCohomologyB.kronecker_map, ha, map_zero,
      LinearMap.zero_apply]
  have h0 : singularChainEval R 2 φ (((singularChainsOver R X).iCycles 2).hom z) = 0 := by
    have h := singularCohomologyB.kronecker_mk_homologyπ R
      ⟨φ, mem_singularCocycles_iff.2 hφ⟩ z
    rw [← h]
    exact hker trivial
  rw [hz, map_sub, sub_eq_zero] at h0
  rw [← singularChainEval_d, hψ, LinearMap.comp_apply]
  exact h0.symm

end AlgebraicTopology

namespace FundamentalGroup

/-- **Lifting along generators of the second homology**: over a path-connected space with
projective first homology, a homomorphism from the fundamental group lifts to a central extension
if it lifts along maps whose images generate the second homology. -/
theorem exists_lift_of_central_of_generators {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] {E Q : Type v} [Group E] [Group Q]
    [Module.Projective ℤ ((AlgebraicTopology.singularChainsOver ℤ X).homology 1)]
    (x : X) (p : E →* Q) (hp : Function.Surjective p) (hc : p.ker ≤ Subgroup.center E)
    {ι : Type*} (Y : ι → Type u) [∀ i, TopologicalSpace (Y i)] [∀ i, PathConnectedSpace (Y i)]
    (g : ∀ i, C(Y i, X)) (y : ∀ i, Y i) (d : ∀ i, Path (g i (y i)) x)
    (hspan : ⨆ i, LinearMap.range (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{u} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom (g i))).hom = ⊤)
    (ψ : FundamentalGroup X x →* Q)
    (hlift : ∀ i, ∃ θ : FundamentalGroup (Y i) (y i) →* E, ∀ h,
      p (θ h) = ψ (fundamentalGroupMulEquivOfPath (d i) (map (g i) (y i) h))) :
    ∃ ψ' : FundamentalGroup X x →* E, ∀ g', p (ψ' g') = ψ g' :=
  exists_lift_of_central_of_pullback x p hp hc Y g y d
    (fun _ _ _ hφ hpull =>
      AlgebraicTopology.exists_singularCoboundary_eq_of_generators ℤ Y g hspan hφ hpull)
    ψ hlift

/-- **Lifting along tori**: if tori generate the second homology of a path-connected space with
projective first homology, a homomorphism from the fundamental group lifts to a central extension
as soon as, for each torus, the images of its two generators have commuting preimages. -/
theorem exists_lift_of_central_of_tori {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    {E Q : Type v} [Group E] [Group Q]
    [Module.Projective ℤ ((AlgebraicTopology.singularChainsOver ℤ X).homology 1)]
    (x : X) (p : E →* Q) (hp : Function.Surjective p) (hc : p.ker ≤ Subgroup.center E)
    {ι : Type*} (g : ι → C(Circle × Circle, X)) (z w : ι → Circle)
    (d : ∀ i, Path (g i (z i, w i)) x)
    (hspan : ⨆ i, LinearMap.range (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (g i))).hom = ⊤)
    (ψ : FundamentalGroup X x →* Q)
    (hcomm : ∀ i, ∃ u v : E, Commute u v ∧
      p u = ψ (fundamentalGroupMulEquivOfPath (d i) (map (g i) (z i, w i)
        ((torusEquiv (z i) (w i)).symm (Multiplicative.ofAdd 1, 1)))) ∧
      p v = ψ (fundamentalGroupMulEquivOfPath (d i) (map (g i) (z i, w i)
        ((torusEquiv (z i) (w i)).symm (1, Multiplicative.ofAdd 1))))) :
    ∃ ψ' : FundamentalGroup X x →* E, ∀ g', p (ψ' g') = ψ g' := by
  refine exists_lift_of_central_of_generators x p hp hc (fun _ => Circle × Circle) g
    (fun i => (z i, w i)) d hspan ψ fun i => ?_
  obtain ⟨u, v, huv, hu, hv⟩ := hcomm i
  refine ⟨torusHom u v huv (z i, w i), fun h => ?_⟩
  let T := (ψ.comp ((fundamentalGroupMulEquivOfPath (d i)).toMonoidHom.comp
    (map (g i) (z i, w i)))).comp (torusEquiv (z i) (w i)).symm.toMonoidHom
  have hT : ∀ ab : Multiplicative ℤ × Multiplicative ℤ,
      p u ^ ab.1.toAdd * p v ^ ab.2.toAdd = T ab := by
    intro ab
    rw [hu, hv]
    change T _ ^ _ * T _ ^ _ = _
    rw [← map_zpow, ← map_zpow, ← map_mul]
    congr 1
    ext
    · simp [← ofAdd_zsmul]
    · simp [← ofAdd_zsmul]
  rw [torusHom_apply, map_mul, map_zpow, map_zpow, hT]
  change ψ (fundamentalGroupMulEquivOfPath (d i) (map (g i) (z i, w i)
    ((torusEquiv (z i) (w i)).symm (torusEquiv (z i) (w i) h)))) = _
  rw [MulEquiv.symm_apply_apply]

end FundamentalGroup
