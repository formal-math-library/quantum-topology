/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.RhoInvariant.CollapseSystem
import Canon.Lemmas.FurtherTheory.RhoInvariant.Deformation

/-!
# Cocycles on two manifolds that share a solid torus

Two spaces `M` and `N` meet in `X` in a common part, and `R` is a set of `X` from which the common
part can be cut off.  A twisted cocycle of `X` that vanishes in `R` and has on `N` a primitive
that vanishes in `R` has such a primitive on both spaces, because a cocycle that vanishes on the
two sets of a collapse is the coboundary of a cochain that vanishes on them.

## Main results

* `FurtherTheory.RhoInvariant.exists_coboundary_eq_of_vanish`: excision.
* `FurtherTheory.RhoInvariant.exists_common_primitive`: the common primitive.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology MulOpposite SingularSimplex Set Topology
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank
open FarTopology.Rho

noncomputable section

namespace FurtherTheory.RhoInvariant

variable {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ] {a : singularCochain X Γ 1} {n : ℕ}

/-- The coboundary of a relative cochain is relative. -/
theorem equivariantCoboundary_mem_vanishingCochains {S : Set X}
    {φ : singularCochain X (MonoidAlgebra ℂ Γ) n} (hφ : φ ∈ vanishingCochains S n) :
    equivariantCoboundary a φ ∈ vanishingCochains S (n + 1) :=
  mem_relativeCochains_iff_forall.2 fun σ hσ => by
    have h := fun i : Fin (n + 2) => mem_relativeCochains_iff_forall.1 hφ
      ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) (forall_toMap_map_mem _ hσ)
    simp [equivariantCoboundary, h]

/-- **Excision.**  A twisted cocycle that vanishes on the two sets of a collapse is the coboundary
of a cochain that vanishes on them. -/
theorem exists_coboundary_eq_of_vanish (ha : IsGroupCocycle a) {A B : Set X} (c : Collapse A B)
    (hB : ∀ x ∈ B, ∀ t, c.H (t, x) ∈ B) {φ : singularCochain X (MonoidAlgebra ℂ Γ) (n + 1)}
    (hφ : equivariantCoboundary a φ = 0) (hφA : φ ∈ vanishingCochains A (n + 1))
    (hφB : φ ∈ vanishingCochains B (n + 1)) :
    ∃ w ∈ vanishingCochains A n, w ∈ vanishingCochains B n ∧ equivariantCoboundary a w = φ := by
  have hA := prismPull_mem_vanishingCochains (a := a) (H := c.H) (T := A)
    (fun x hx t => (c.fixed x hx t).symm ▸ hx) hφA
  have hB := prismPull_mem_vanishingCochains (a := a) hB hφB
  obtain ⟨w, hw, hw'⟩ := exists_eq_coboundary_of_small c.iUnion_interior ha hφ (-prismPull a c.H φ)
    fun σ hσ => by
      have h0 : gaugePull a c.H φ σ = 0 := by
        let τ := (TopCat.toSSet.map (TopCat.ofHom (deformationEnd c.H))).app (op ⦋n + 1⦌) σ
        obtain ⟨V, hV, hσ⟩ := hσ
        rw [range_subset_iff] at hσ
        have hτ : φ τ = 0 := by
          rcases hV with rfl | hV
          · exact mem_relativeCochains_iff_forall.1 hφA τ fun s => c.mapsU _ (hσ s)
          · obtain rfl : V = B := hV
            exact mem_relativeCochains_iff_forall.1 hφB τ fun s => c.mapsB _ (hσ s)
        rw [gaugePull, pullCochain, hτ, mul_zero]
      rw [← twistedCoboundary_apply, map_neg, twistedCoboundary_apply,
        equivariantCoboundary_prismPull ha c.zero hφ, neg_sub, Pi.sub_apply, h0, sub_zero]
  refine ⟨w, mem_relativeCochains_iff_forall.2 fun σ hσ => ?_,
    mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, hw⟩
  · rw [hw' σ (c.isSmall_of_forall_mem hσ), Pi.neg_apply,
      mem_relativeCochains_iff_forall.1 hA σ hσ, neg_zero]
  · rw [hw' σ (c.isSmall_of_forall_mem_right hσ), Pi.neg_apply,
      mem_relativeCochains_iff_forall.1 hB σ hσ, neg_zero]

/-- **A common primitive.**  Let two spaces meet in `X` in a common part.  A cocycle of `X` that
has on the second space a primitive which vanishes in `R` has on both a primitive that vanishes in
`R`. -/
theorem exists_common_primitive {M N T : Type} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace T] {m : C(M, X)} {n : C(N, X)} {η : C(T, M)} {ν : C(T, N)}
    (ha : IsGroupCocycle a) (hm : IsEmbedding m) (hn : IsEmbedding n) (hη : IsEmbedding η)
    (hi : m.comp η = n.comp ν) (hinter : range m ∩ range n ⊆ range (m.comp η)) {R : Set X}
    (c : Collapse (m ⁻¹' R) (range η)) (hc : ∀ x ∈ range η, ∀ t, c.H (t, x) ∈ range η)
    {φ : singularCochain X (MonoidAlgebra ℂ Γ) 2} (hφ : equivariantCoboundary a φ = 0)
    (hφR : φ ∈ vanishingCochains R 2) {v : singularCochain N (MonoidAlgebra ℂ Γ) 1}
    (hv : v ∈ vanishingCochains (n ⁻¹' R) 1)
    (hvφ : equivariantCoboundary (pullCochain n a) v = pullCochain n φ) :
    ∃ w ∈ vanishingCochains R 1, pullCochain m (φ - equivariantCoboundary a w) = 0 ∧
      pullCochain n (φ - equivariantCoboundary a w) = 0 := by
  have ham := isGroupCocycle_pullCochain ha m
  set u₀ := extendCochain η (pullCochain ν v) with hu₀
  have hu₀R : u₀ ∈ vanishingCochains (m ⁻¹' R) 1 := mem_relativeCochains_iff_forall.2 fun σ hσ => by
    by_cases h : ∃ τ, (TopCat.toSSet.map (TopCat.ofHom η)).app (op ⦋1⦌) τ = σ
    · obtain ⟨τ, rfl⟩ := h
      refine (congrFun (pullCochain_extendCochain hη _) τ).trans
        (mem_relativeCochains_iff_forall.1 hv _ fun t => ?_)
      show n (ν (toMap τ t)) ∈ R
      rw [← ContinuousMap.comp_apply, ← hi]
      exact hσ t
    · exact Function.extend_apply' _ _ _ h
  obtain ⟨u₁, hu₁, hu₁η, hδ⟩ := exists_coboundary_eq_of_vanish ham c hc
    (φ := pullCochain m φ - equivariantCoboundary (pullCochain m a) u₀) (by
      rw [← twistedCoboundary_apply, map_sub, twistedCoboundary_apply, twistedCoboundary_apply,
        twistedCoboundary_twistedCoboundary ham, equivariantCoboundary_pullCochain, hφ]
      exact sub_zero _)
    ((relativeCochains ℤ M (MonoidAlgebra ℂ Γ) (m ⁻¹' R) 2).sub_mem
      (pullCochain_mem_vanishingCochains m (mapsTo_preimage m R) hφR)
      (equivariantCoboundary_mem_vanishingCochains hu₀R))
    ((mem_vanishingCochains_range_iff hη).2 (by
      show pullCochain η (pullCochain m φ) - pullCochain η (equivariantCoboundary _ u₀) = 0
      rw [← equivariantCoboundary_pullCochain, pullCochain_extendCochain hη,
        pullCochain_pullCochain, pullCochain_pullCochain, hi, ← pullCochain_pullCochain,
        ← pullCochain_pullCochain, equivariantCoboundary_pullCochain, hvφ, sub_self]))
  obtain ⟨w, hwm, hwn, hw⟩ := exists_cochain_of_pieces hm hn hη hi hinter
    (u := u₀ + u₁) (v := v) (by
    show pullCochain η u₀ + pullCochain η u₁ = _
    rw [pullCochain_extendCochain hη, (mem_vanishingCochains_range_iff hη).1 hu₁η, add_zero]) 0
  refine ⟨w, mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, ?_, ?_⟩
  · by_cases h : ∀ t, toMap σ t ∈ range m
    · obtain ⟨σ, rfl⟩ := exists_push_eq hm h
      refine (congrFun hwm σ).trans (mem_relativeCochains_iff_forall.1
        ((relativeCochains ℤ M (MonoidAlgebra ℂ Γ) (m ⁻¹' R) 1).add_mem hu₀R hu₁) σ hσ)
    by_cases h' : ∀ t, toMap σ t ∈ range n
    · obtain ⟨σ, rfl⟩ := exists_push_eq hn h'
      exact (congrFun hwn σ).trans (mem_relativeCochains_iff_forall.1 hv σ hσ)
    exact hw σ h h'
  · show pullCochain m φ - pullCochain m (equivariantCoboundary a w) = 0
    rw [← equivariantCoboundary_pullCochain, hwm, ← twistedCoboundary_apply, map_add,
      twistedCoboundary_apply, twistedCoboundary_apply, hδ, add_sub_cancel, sub_self]
  · show pullCochain n φ - pullCochain n (equivariantCoboundary a w) = 0
    rw [← equivariantCoboundary_pullCochain, hwn, hvφ, sub_self]

end FurtherTheory.RhoInvariant

end
