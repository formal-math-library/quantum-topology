/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rho.Solution.BoundaryTorsion
import Canon.Lemmas.FurtherTheory.RhoInvariant.CoreCocycles

/-!
# Twisted cocycles of degree one on an exterior

Let a loop of a compact manifold `O` give its first homology and that of a space `N` which
contains it, as the meridian does for the exterior of a knot and its zero surgery.  Then every
twisted cocycle of degree one on `O` is, up to a nonzero factor and a coboundary, one of `N`:
either the coefficient system of `O` is trivial, or all cocycles of `O` are torsion.

## Main results

* `FurtherTheory.RhoInvariant.exists_extension_of_exterior`: the extension to `N`.
-/

open CategoryTheory AlgebraicTopology MulOpposite SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank
open FarTopology.Rho FarTopology.Rank FarTopology.Rank.Linking
open Multiplicative (ofAdd toAdd)

noncomputable section

namespace FurtherTheory.RhoInvariant

variable {O N : Type} [TopologicalSpace O] [TopologicalSpace N] {Γ : Type} [Group Γ]

/-- A loop that gives the first homology identifies the abelianised fundamental group with the
integers. -/
theorem nonempty_abelianization_mulEquiv [PathConnectedSpace O] (c : C(Circle, O))
    (hc : Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c))) :
    Nonempty (Abelianization (FundamentalGroup O (c 1)) ≃* Multiplicative ℤ) := by
  obtain ⟨d, hd, hdc⟩ := InfectionModule.exists_degree c hc
  refine ⟨MulEquiv.ofBijective (Abelianization.lift d) ⟨?_, fun n => ⟨Abelianization.of
    (loopClass c ^ toAdd n), ?_⟩⟩⟩
  · refine (injective_iff_map_eq_one _).2 fun x => QuotientGroup.induction_on x fun g hg => ?_
    have h := hdc g
    rw [show d g = 1 from hg, toAdd_one, zpow_zero, inv_one, mul_one] at h
    exact (QuotientGroup.eq_one_iff g).2 h
  · rw [Abelianization.lift_apply_of, map_zpow, hd, ← ofAdd_zsmul, smul_eq_mul, mul_one,
      ofAdd_toAdd]

/-- If a loop gives the first homology and a coefficient system is trivial on it, a twisted
cocycle which is a coboundary on the loop is a coboundary. -/
theorem exists_coboundary_eq_of_trivial_loop [PathConnectedSpace O]
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) {b : singularCochain O Γ 1} (hb : IsGroupCocycle b)
    {c : C(Circle, O)} (hc : Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c)))
    (h1 : cocycleHom hb (c 1) (loopClass c) = 1) {y : singularCochain O (MonoidAlgebra ℂ Γ) 1}
    (hy : equivariantCoboundary b y = 0)
    (hyc : ∃ v, equivariantCoboundary (pullCochain c b) v = pullCochain c y) :
    ∃ v, equivariantCoboundary b v = y := by
  obtain ⟨d, -, hdc⟩ := InfectionModule.exists_degree c hc
  have hb1 := eq_one_of_generates hΓ (cocycleHom hb (c 1)) h1 fun g => ⟨-toAdd (d g), by
    rw [zpow_neg]
    exact hdc g⟩
  let φ := cocycleHom (isGroupCocycle_affineCochain hb hy) (c 1)
  have hright : ∀ g, (φ g).right = 1 := fun g => by
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
    exact DFunLike.congr_fun hb1 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  have hcomm : ∀ g g', Commute (φ g) (φ g') := fun g g' => SemidirectProduct.ext (by
    simp only [SemidirectProduct.mul_left, hright, map_one, MulAut.one_apply, mul_comm]) (by
    simp only [SemidirectProduct.mul_right, hright])
  have hφc : φ (loopClass c) = 1 := by
    obtain ⟨κ, hκ⟩ := Path.Homotopic.Quotient.mk_surjective
      (FundamentalGroup.toPath InfectionModule.circleClass)
    have h2 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (κ.map c.continuous)) =
        loopClass c := congrArg (FundamentalGroup.map c 1) (congrArg FundamentalGroup.fromPath hκ)
    obtain ⟨v, hv⟩ := hyc
    have h3 := equivariantCoboundary_ofPath (pullCochain c b) κ v
    rw [← h2, cocycleHom_mk, inv_eq_one] at h1
    rw [pullCochain_ofPath, h1, ← MonoidAlgebra.one_def, sub_self, zero_mul, hv,
      pullCochain_ofPath] at h3
    rw [← h2, cocycleHom_mk, inv_eq_one]
    exact SemidirectProduct.ext (toAdd.injective h3) h1
  refine exists_coboundary_eq_of_loops hb hy (c 1) fun γ => ?_
  have h4 := InfectionModule.map_eq_one_of_mem_commutator hcomm
    (hdc (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
  rw [map_mul, map_inv, map_zpow, hφc, one_zpow, inv_one, mul_one, cocycleHom_mk, inv_eq_one] at h4
  exact congrArg (fun w : AffineGroup Γ => toAdd w.left) h4

/-- **Extension from an exterior.**  Let a loop give the first homology of the compact manifold
`O` and of `N`.  Then every twisted cocycle of `O` is, up to a nonzero factor and a coboundary,
one of `N`. -/
theorem exists_extension_of_exterior [CompactSpace O] [PathConnectedSpace O] [PathConnectedSpace N]
    {m : ℕ} (hO : IsTopologicalManifold m O) (hΓ : Group.IsPolyTorsionFreeAbelian Γ) (i : C(O, N))
    {a : singularCochain N Γ 1} (ha : IsGroupCocycle a) (c : C(Circle, O))
    (hc : Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c)))
    (hic : Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (i.comp c))))
    {y : singularCochain O (MonoidAlgebra ℂ Γ) 1}
    (hy : equivariantCoboundary (pullCochain i a) y = 0) :
    ∃ t : MonoidAlgebra ℂ Γ, t ≠ 0 ∧ ∃ f : singularCochain N (MonoidAlgebra ℂ Γ) 1,
      equivariantCoboundary a f = 0 ∧
        ∃ v, equivariantCoboundary (pullCochain i a) v = op t • y - pullCochain i f := by
  have hb : IsGroupCocycle (pullCochain i a) := isGroupCocycle_pullCochain ha i
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  by_cases h1 : cocycleHom hb (c 1) (loopClass c) = 1
  · obtain ⟨t, ht, f, hf, v, hv⟩ := exists_extension_of_core hΓ (i.comp c) ha
      (ContinuousMap.id Circle) (fun g => by
        obtain ⟨n, hn⟩ := InfectionModule.exists_eq_zpow g
        exact ⟨n, hn.symm⟩) hic (y := pullCochain c y) (by
        rw [← pullCochain_pullCochain, equivariantCoboundary_pullCochain, hy]
        rfl)
    obtain ⟨u, hu⟩ := exists_coboundary_eq_of_trivial_loop hΓ hb hc h1
      (y := op t • y - pullCochain i f) (by
        rw [← twistedCoboundary_apply, map_sub, map_smul, twistedCoboundary_apply,
          twistedCoboundary_apply, hy, equivariantCoboundary_pullCochain, hf, smul_zero]
        exact sub_zero _) ⟨v, hv⟩
    exact ⟨t, ht, f, hf, u, hu⟩
  · have := hO.t2Space
    have := hO.1
    let _ := TopologicalSpace.metrizableSpaceMetric O
    obtain ⟨E⟩ := nonempty_abelianization_mulEquiv c hc
    obtain ⟨κ, hκ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath (loopClass c))
    have hκc : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk κ) = loopClass c :=
      congrArg FundamentalGroup.fromPath hκ
    obtain ⟨γ, hγ, hdet⟩ := exists_detecting_loop E hb ⟨κ, fun h => h1 (by
      rw [← hκc, cocycleHom_mk, h, inv_one])⟩
    obtain ⟨s, hs, v, hv⟩ := exists_mul_eq_coboundary_one hO hΓ hb γ hγ hdet hy
    exact ⟨s, hs, 0, (twistedCoboundary a 1).map_zero, v, hv.trans (sub_zero _).symm⟩

end FurtherTheory.RhoInvariant

end
