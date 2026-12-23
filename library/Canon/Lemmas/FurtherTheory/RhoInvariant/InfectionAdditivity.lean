/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.RhoInvariant.CompactSignature
import Canon.Lemmas.FurtherTheory.RhoInvariant.Filling
import Canon.Lemmas.FurtherTheory.RhoInvariant.SpliceOrientation
import Canon.Lemmas.FurtherTheory.RhoInvariant.SpliceSignature
import Canon.Lemmas.FurtherTheory.RhoInvariant.SpliceSystem
import Canon.Lemmas.TopologicalFour.InfiniteRank.Infection.Pieces

/-!
# Additivity of the rho invariant under infection

The infection of `M` along a solid torus by a knot is the splice of `M` and the zero surgery on
the knot. The 4-manifolds bounded by these two, glued along the solid tori, form one bounded by
the infection; all signatures add up, so the rho invariants do.

## Main results

* `FurtherTheory.RhoInvariant.IsSplice.isRhoInvariant_add`: splices.
* `FurtherTheory.RhoInvariant.isRhoInvariant_infection_iff`: infection by a knot.
-/

open CategoryTheory Set Metric Topology AlgebraicTopology FarTopology.Rho
open TopManifold TopManifold.IsRhoInvariant TopManifold.IsEquivariantL2Signature TopologicalFour
open GroupRing TopologicalFour.InfiniteRank TopologicalFour.LTwo
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.RhoInvariant

variable {M N L : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [IsManifold (𝓡 3) ∞ L] {η : C(Circle × ℂ, M)} {ν : C(Circle × ℂ, N)} {f : C(Outside η, L)}
  {g : C(Outside ν, L)} {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {oL : Manifold.Orientation (𝓡 3) L} {Γ : Type} [Group Γ]

/-- **Additivity of the rho invariant under infection.** -/
theorem IsSplice.isRhoInvariant_add (h : IsSplice η ν f g) (hf : KeepsOrientation oM oL η f)
    (hg : KeepsOrientation oN oL ν g) (c : C(Circle, Outside ν))
    (hc : Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c)))
    (hic : Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ((outsideIncl ν).comp c))))
    {φL : FundamentalGroup L (f (rim h.left 1)) →* Γ}
    {φM : FundamentalGroup M (outsideIncl η (rim h.left 1)) →* Γ}
    {φN : FundamentalGroup N (outsideIncl ν (rim h.right 1)) →* Γ}
    (hφM : φL.comp (FundamentalGroup.map f (rim h.left 1)) =
      φM.comp (FundamentalGroup.map (outsideIncl η) (rim h.left 1)))
    (hφN : φL.comp (FundamentalGroup.mapOfEq g (DFunLike.congr_fun h.comp_rim 1).symm) =
      φN.comp (FundamentalGroup.map (outsideIncl ν) (rim h.right 1)))
    {r s : ℝ} (hr : IsRhoInvariant oM φM r) (hs : IsRhoInvariant oN φN s) :
    IsRhoInvariant oL φL (r + s) := by
  have hMc := hr.1
  have hNc := hs.1
  obtain ⟨V, _, iM, aV, sV, tV, hΓ, hV, _, hiM, hbV, haV, hindV, rfl, hcV⟩ := Rho.exists_filling hr
  obtain ⟨W, _, iN, aW, sW, tW, -, hW, _, hiN, hbW, haW, hindW, rfl, hcW⟩ := Rho.exists_filling hs
  have := hV.t2Space
  have := hW.t2Space
  have := hV.1
  have := hW.1
  have : T2Space M := hiM.t2Space
  have : T2Space N := hiN.t2Space
  have := compactSpace_of_range_eq_boundary (n := 3) hW hiN hbW
  have : SecondCountableTopology N := hiN.secondCountableTopology
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 hMc
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 hNc
  have := h.pathConnectedSpace
  obtain ⟨X, _, ⟨G⟩⟩ := h.exists_filling hV hW hiM hiN hbV hbW
  have hX := G.isTopologicalManifold
  have := G.compactSpace
  have := hX.t2Space
  have := hX.1
  have : T2Space L := G.isEmbedding.t2Space
  have := compactSpace_of_range_eq_boundary (n := 3) hX G.isEmbedding G.range_eq
  -- the cycles
  obtain ⟨zL, hzL⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace oL
    (finrank_euclideanSpace_fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
  obtain ⟨a, b, q, w, hw, hdM, hdN⟩ := h.exists_cycles hzL.boundary_eq_zero
  have hzM := h.isFundamentalCycle hf hzL hw hdM
  have hzN : Manifold.IsFundamentalCycle oN
      (singularChainPush 3 (outsideIncl ν) b - singularChainPush 3 (solid ν) q) := by
    rw [sub_eq_add_neg, ← map_neg] at hdN ⊢
    exact h.symm.isFundamentalCycle hg hzL (by rw [hw, sub_right_comm]) hdN
  obtain ⟨zV, hzV, hdV, hsV, htV⟩ := hcV _ hzM
  obtain ⟨zW, hzW, hdW, hsW, htW⟩ := hcW _ hzN
  have hw' : -singularChainPush 4 G.iL w ∈ singularChainsIn X (boundary 4 X) 4 :=
    neg_mem (singularChainPush_mem_singularChainsIn_of_forall 4 G.iL
      (fun m => G.range_eq ▸ mem_range_self m) w)
  have hdZ : singularChainBoundary X 4 (G.chain zV zW) =
      singularChainPush 3 G.iL zL + singularChainBoundary X 4 (-singularChainPush 4 G.iL w) := by
    have h1 := congrArg (fun i => singularChainPush 3 i a) G.comp_left
    have h2 := congrArg (fun i => singularChainPush 3 i b) G.comp_right
    have h3 := congrArg (fun i => singularChainPush 3 i q) G.comp_solid
    simp only [singularChainPush_comp] at h1 h2 h3
    have h4 := singularChainBoundary_singularChainPush 4 G.iL w
    rw [CornerGluing.chain, map_add, map_neg, singularChainBoundary_singularChainPush,
      singularChainBoundary_singularChainPush, hdV, hdW, h4, hw, map_add, map_add, map_sub, map_sub,
      map_sub, map_sub, h1, h2, h3]
    abel
  have hR : singularChainBoundary X 4 (G.chain zV zW) ∈ singularChainsIn X (boundary 4 X) 3 :=
    boundary_mem_of_eq G.range_eq hw' hdZ
  obtain ⟨α, u, hα, hαV, hαW, hindL⟩ := G.exists_system h hφM hφN hiM haV haW hindV hindW
  have hU : Group.IsPolyTorsionFreeAbelian Unit :=
    ⟨0, fun _ => ⊤, rfl, Subsingleton.elim _ _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  obtain ⟨σ, hσ⟩ := Rho.exists_isEquivariantL2Signature hX hΓ hα hR
  obtain ⟨τ, hτ⟩ := Rho.exists_isEquivariantL2Signature (Γ := Unit) (a := fun _ => 1) hX hU
    (fun _ => rfl) hR
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  have := uniqueProds_of_isPolyTorsionFreeAbelian hU
  let _ := TopologicalSpace.metrizableSpaceMetric X
  have hWz : singularChainBoundary W 4 zW ∈ singularChainsIn W (range iN) 3 := by
    rw [hdW]
    exact singularChainPush_mem_singularChainsIn_of_forall 3 iN (fun m => mem_range_self m) _
  have e₁ : σ = sV + sW := G.signature_eq_add h hiM hiN c hc hic hΓ hα hzN hdV hdW hR
    (by rwa [hαV]) (by
      rw [hαW]
      exact hasPairingSignature_gauge u (cocyclePairing_symm (isGroupCocycle_gauge haW u) hWz) hsW)
    ((isEquivariantL2Signature_iff hX hΓ hα hR (cocyclePairing_symm hα hR)).1 hσ)
  have e₂ : τ = tV + tW := G.signature_eq_add h hiM hiN c hc hic hU (a := fun _ => 1) (fun _ => rfl)
    hzN hdV hdW hR htV htW
    ((isEquivariantL2Signature_iff hX hU (fun _ => rfl) hR
      (cocyclePairing_symm (fun _ => rfl) hR)).1 hτ)
  exact ⟨inferInstance, X, inferInstance, G.iL, zL, G.chain zV zW, -singularChainPush 4 G.iL w, α,
    hX, G.compactSpace, G.isEmbedding, G.range_eq, hzL,
    G.isRelativeFundamentalCycle hzV hzW hR, hw', hdZ, hα, hindL, σ, τ, hσ, hτ, by
      rw [e₁, e₂]
      ring⟩

/-- **Additivity of the rho invariant under infection by a knot.**  Let `N` be the zero surgery on
a knot, with its new solid torus `ν`, and `L` the infection of `M` by the knot, the splice of `M`
and `N` along `η` and `ν`.  If the homomorphisms of `M` and `N` that agree with that of `L` have
rho invariants, their sum is the only rho invariant of `L`. -/
theorem isRhoInvariant_infection_iff {J : Knot.Link (𝓡 3) Knot.CappedTube.Sphere₃ 1}
    (T : Knot.Tube J) (hT : T.IsZeroFramed) (k : T.ZeroSurgerySpace ≃ₜ N)
    (hν : ∀ u v, ∀ h : ‖v‖ ≤ 1,
      ν (u, v) = k (T.newTorus (⟨v, mem_closedBall_zero_iff.2 h⟩, u)))
    (h : IsSplice η ν f g) (hf : KeepsOrientation oM oL η f) (hg : KeepsOrientation oN oL ν g)
    {φL : FundamentalGroup L (f (rim h.left 1)) →* Γ}
    {φM : FundamentalGroup M (outsideIncl η (rim h.left 1)) →* Γ}
    {φN : FundamentalGroup N (outsideIncl ν (rim h.right 1)) →* Γ}
    (hφM : φL.comp (FundamentalGroup.map f (rim h.left 1)) =
      φM.comp (FundamentalGroup.map (outsideIncl η) (rim h.left 1)))
    (hφN : φL.comp (FundamentalGroup.mapOfEq g (DFunLike.congr_fun h.comp_rim 1).symm) =
      φN.comp (FundamentalGroup.map (outsideIncl ν) (rim h.right 1)))
    {r s : ℝ} (hr : IsRhoInvariant oM φM r) (hs : IsRhoInvariant oN φN s) {ρ : ℝ} :
    IsRhoInvariant oL φL ρ ↔ ρ = r + s := by
  obtain ⟨ν₀, c₀, -, hval, -, hc₀, hH, hC⟩ :=
    TopologicalFour.InfiniteRank.Infection.exists_newTorus T hT
  have hk : ∀ u : Circle × ℂ, ‖u.2‖ ≤ 1 → ν u = k (ν₀ u) := fun u hu =>
    (hν u.1 u.2 hu).trans (congrArg k (hval u.1 u.2 hu)).symm
  have hmem : ∀ x, x ∈ (ν₀ '' {u | ‖u.2‖ < 1})ᶜ ↔ k x ∈ (ν '' {u | ‖u.2‖ < 1})ᶜ := fun x =>
    not_congr ⟨fun ⟨u, hu, e⟩ => ⟨u, hu, (hk u (le_of_lt hu)).trans (congrArg k e)⟩,
      fun ⟨u, hu, e⟩ => ⟨u, hu, k.injective ((hk u (le_of_lt hu)).symm.trans e)⟩⟩
  let e : Outside ν₀ ≃ₜ Outside ν := k.subtype hmem
  have key : IsRhoInvariant oL φL (r + s) := by
    refine h.isRhoInvariant_add hf hg ((e : C(Outside ν₀, Outside ν)).comp c₀) ?_ ?_ hφM hφN hr hs
    · rw [show TopCat.ofHom ((e : C(Outside ν₀, Outside ν)).comp c₀) = TopCat.ofHom c₀ ≫
        TopCat.ofHom e.toHomotopyEquiv.toFun from rfl, Functor.map_comp, ConcreteCategory.coe_comp]
      exact (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) 1
        e.toHomotopyEquiv).bijective.comp hC
    · rw [show TopCat.ofHom ((outsideIncl ν).comp ((e : C(Outside ν₀, Outside ν)).comp c₀)) =
        TopCat.ofHom (⟨fun u => (u, 1), by fun_prop⟩ : C(Circle, Circle × ℂ)) ≫ TopCat.ofHom ν₀ ≫
          TopCat.ofHom k.toHomotopyEquiv.toFun from
            congrArg TopCat.ofHom (ContinuousMap.ext fun u => congrArg k (hc₀ u)), Functor.map_comp,
        Functor.map_comp, ConcreteCategory.coe_comp, ConcreteCategory.coe_comp]
      exact ((singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) 1
        k.toHomotopyEquiv).bijective.comp hH).comp (bijective_homology_circle_prod_one 1)
  exact ⟨fun H => Rho.isRhoInvariant_unique H key, fun H => H ▸ key⟩

end FurtherTheory.RhoInvariant

end
