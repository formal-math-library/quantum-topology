/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.RhoInvariant.ExteriorCocycles
import Canon.Lemmas.FurtherTheory.RhoInvariant.InfectionCocycles
import Canon.Lemmas.FurtherTheory.RhoInvariant.SpliceCycle

/-!
# Cocycles near the solid torus of a splice

Two closed 3-manifolds `M` and `N` meet in the boundaries of two 4-manifolds in a solid torus, and
the circle of the solid torus gives the first homology of `N` and of its complement, as for the
zero surgery on a knot.  Then a relative cocycle of the glued 4-manifold that pairs to zero with
the cocycles of `N` is zero on both 3-manifolds, up to a nonzero factor and a relative coboundary.

## Main results

* `FurtherTheory.RhoInvariant.exists_coboundary_of_splice`
-/

open CategoryTheory AlgebraicTopology MulOpposite SingularSimplex Set Metric Topology
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank
open FarTopology.Rho GroupRing

noncomputable section

namespace FurtherTheory.RhoInvariant

variable {X M N : Type} [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace N]
  {Γ : Type} [Group Γ]

/-- The closed solid torus as a set. -/
theorem range_solid (η : C(Circle × ℂ, M)) : range (solid η) = η '' {u | ‖u.2‖ ≤ 1} :=
  Subset.antisymm (range_subset_iff.2 fun p => ⟨(p.1, p.2), mem_closedBall_zero_iff.1 p.2.2, rfl⟩)
    (image_subset_iff.2 fun u hu => ⟨(u.1, ⟨u.2, mem_closedBall_zero_iff.2 hu⟩), rfl⟩)

/-- The closed solid torus is embedded. -/
theorem isEmbedding_solid {η : C(Circle × ℂ, M)} (hη : IsOpenEmbedding η) : IsEmbedding (solid η) :=
  hη.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)

/-- The complement of the open solid torus can be pushed onto itself from a neighbourhood, keeping
the solid torus. -/
theorem exists_collapse_outside [T2Space M] {η : C(Circle × ℂ, M)} (hη : IsOpenEmbedding η) :
    ∃ c : Collapse (range (outsideIncl η)) (range (solid η)),
      ∀ x ∈ range (solid η), ∀ t, c.H (t, x) ∈ range (solid η) := by
  rw [show range (outsideIncl η) = (η '' {u | ‖u.2‖ < 1})ᶜ from Subtype.range_coe, range_solid]
  exact ⟨(torusSeam hη).collapseA, fun x hx t => (torusSeam hη).push_mem_B Seam.continuous_stepA
    (fun s hs => (le_abs.1 hs).elim (fun h => Seam.stepA_of_nonneg (by linarith)) fun h =>
      Seam.stepA_of_le (by linarith)) (fun _ => Seam.stepA_nonpos) t hx⟩

/-- **Cocycles near the solid torus of a splice.**  Let the closed 3-manifolds `M` and `N` meet in
`X` in a solid torus, with a curve that gives the first homology of `N` and of its complement.  A
cocycle of `X` that vanishes off the open solid torus and pairs to zero with the cocycles of `N`
is zero on both manifolds, up to a nonzero factor and a coboundary of a cochain of the same kind.
-/
theorem exists_coboundary_of_splice [T2Space M] [T2Space N] [CompactSpace N] [PathConnectedSpace N]
    {m : C(M, X)} {n : C(N, X)} (hm : IsEmbedding m) (hn : IsEmbedding n)
    {η : C(Circle × ℂ, M)} {ν : C(Circle × ℂ, N)} (hη : IsOpenEmbedding η) (hν : IsOpenEmbedding ν)
    (hi : m.comp (solid η) = n.comp (solid ν))
    (hinter : range m ∩ range n ⊆ range (m.comp (solid η))) {R : Set X}
    (hRm : m ⁻¹' R = (η '' {u | ‖u.2‖ < 1})ᶜ) (hRn : n ⁻¹' R = (ν '' {u | ‖u.2‖ < 1})ᶜ)
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) {a : singularCochain X Γ 1} (ha : IsGroupCocycle a)
    {zN : singularChain N 3} (hzN : IsSeamNondegenerate (pullCochain n a) zN) {d : ℕ}
    (hO : IsTopologicalManifold d (Outside ν)) (c : C(Circle, Outside ν))
    (hc : Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c)))
    (hic : Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ((outsideIncl ν).comp c))))
    {y : singularCochain X (MonoidAlgebra ℂ Γ) 2} (hy : y ∈ twistedCocycles a R)
    (hyN : ∀ θ, equivariantCoboundary (pullCochain n a) θ = 0 →
      cupValue (pullCochain n a) 1 2 3 zN θ (pullCochain n y) = 0) :
    ∃ t : MonoidAlgebra ℂ Γ, t ≠ 0 ∧ ∃ w ∈ vanishingCochains R 1,
      pullCochain m (op t • y - equivariantCoboundary a w) = 0 ∧
        pullCochain n (op t • y - equivariantCoboundary a w) = 0 := by
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  have haN := isGroupCocycle_pullCochain ha n
  have : CompactSpace (Outside ν) := by
    have h := (torusSeam hν).isClosed_A
    exact isCompact_iff_compactSpace.1 h.isCompact
  have := pathConnectedSpace_outside hν
  have hir : range (outsideIncl ν) = n ⁻¹' R := Subtype.range_coe.trans hRn.symm
  have hie : IsEmbedding (outsideIncl ν) := IsEmbedding.subtypeVal
  obtain ⟨k, hk⟩ : ∃ k : Collapse (m ⁻¹' R) (range (solid η)),
      ∀ x ∈ range (solid η), ∀ t, k.H (t, x) ∈ range (solid η) := by
    rw [show m ⁻¹' R = range (outsideIncl η) from hRm.trans Subtype.range_coe.symm]
    exact exists_collapse_outside hη
  -- a primitive on the second manifold
  obtain ⟨t₁, ht₁, v₁, hv₁⟩ := hzN (pullCochain n y) (by
    rw [equivariantCoboundary_pullCochain, hy.2]
    rfl) hyN
  have hy0 : pullCochain (outsideIncl ν) (pullCochain n y) = 0 :=
    (mem_vanishingCochains_range_iff hie).1
      (pullCochain_mem_vanishingCochains n (fun x hx => hir.subset hx) hy.1)
  -- it can be chosen to vanish in the exterior
  obtain ⟨t₂, ht₂, f, hf, v', hv'⟩ := exists_extension_of_exterior hO hΓ (outsideIncl ν) haN c hc
    hic (y := pullCochain (outsideIncl ν) v₁) (by
      rw [equivariantCoboundary_pullCochain, hv₁]
      exact congrArg (op t₁ • ·) hy0 |>.trans (smul_zero _))
  set v := op t₂ • v₁ - f -
    equivariantCoboundary (pullCochain n a) (extendCochain (outsideIncl ν) v') with hv
  have hvR : v ∈ vanishingCochains (n ⁻¹' R) 1 := by
    rw [← hir, mem_vanishingCochains_range_iff hie]
    show op t₂ • pullCochain (outsideIncl ν) v₁ - pullCochain (outsideIncl ν) f -
      pullCochain (outsideIncl ν) (equivariantCoboundary _ _) = 0
    rw [← equivariantCoboundary_pullCochain, pullCochain_extendCochain hie, hv', sub_self]
  have hvy : equivariantCoboundary (pullCochain n a) v = pullCochain n (op (t₁ * t₂) • y) := by
    rw [hv, ← twistedCoboundary_apply, map_sub, map_sub, map_smul, twistedCoboundary_apply,
      twistedCoboundary_apply, twistedCoboundary_apply, hf, twistedCoboundary_twistedCoboundary haN,
      hv₁, sub_zero, sub_zero, smul_smul, ← op_mul]
    rfl
  obtain ⟨w, hw, h₁, h₂⟩ := exists_common_primitive ha hm hn (isEmbedding_solid hη) hi hinter k hk
    (φ := op (t₁ * t₂) • y) (by
      rw [← twistedCoboundary_apply, map_smul, twistedCoboundary_apply, hy.2, smul_zero])
    ((twistedCocycles a R).smul_mem _ hy).1 hvR hvy
  exact ⟨t₁ * t₂, mul_ne_zero ht₁ ht₂, w, hw, h₁, h₂⟩

end FurtherTheory.RhoInvariant

end
