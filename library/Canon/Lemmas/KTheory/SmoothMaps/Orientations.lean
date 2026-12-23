/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.Pushforward
import Canon.Lemmas.KTheory.SmoothMaps.Isomorphisms
import Canon.Lemmas.KTheory.SmoothMaps.OrientedSum
import Canon.Lemmas.KTheory.SmoothMaps.Tubes

/-!
# Orientations from tubular neighbourhoods

A map to a space with a logarithm near the graph, of a space with a tubular neighbourhood in a
representation, is `K`-oriented if its normal bundle is.

## Main results

* `KTheory.EquivariantVectorBundle.exists_kOrientation`: the orientation.
-/

noncomputable section

open Bundle Function Module Set Topology

namespace KTheory

namespace EquivariantVectorBundle

variable {G : Type} {X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] {f : EquivariantMap G X Y}
  {E₁ E₂ : EquivariantVectorBundle G X} {a b : ℕ} {S F : Type} [AddCommGroup S] [Module ℝ S]
  [TopologicalSpace S] [IsTopologicalAddGroup S] [ContinuousSMul ℝ S] [T2Space S] [MulAction G S]
  [ContinuousSMul G S] {q : S → ℝ} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F] [MulAction G F] [ContinuousSMul G F]
  {r : F → ℝ}

/-- **Orientations from tubular neighbourhoods.**  Let `X` have a tubular neighbourhood in a
representation with spinors and `f` a logarithm near its graph, with vectors in the bundles `E₂`
and `E₁`.  If the sum of a `K`-oriented bundle `N`, of `ℝᵃ` and of `E₂` is isomorphic to the sum of
`E₁`, of `ℝᵇ` and of a representation with spinors, `f` is `K`-oriented. -/
theorem exists_kOrientation (l : E₁.GraphLogarithm f) (p : E₂.TubularProjection F)
    (N : KOrientedBundle G X) (σ : SpinorModule G S q) (τ : SpinorModule G F r)
    (c : Iso ((E₁.sum (trivialBundle G X b)).sum (KOrientedBundle.productBundle X σ))
      ((N.toEquivariantVectorBundle.sum (trivialBundle G X a)).sum E₂)) {dX dY : ℕ}
    (hX : ∀ x : X, HasChart dX x) (hY : ∀ y : Y, HasChart dY y)
    (h₁ : ∀ x, finrank ℝ (E₁.Fibre x) = dY) (h₂ : ∀ x, finrank ℝ (E₂.Fibre x) = dX) :
    ∃ O : KOrientation f a b, O.normal = N.sum (.ofSpinors X τ) := by
  have := σ.finiteDimensional
  have := τ.finiteDimensional
  let _ : DistribMulAction G F :=
    { (inferInstance : MulAction G F) with
      smul_zero := fun g => by
        obtain ⟨L, hL⟩ := τ.exists_linearMap_smul g
        rw [← hL, map_zero]
      smul_add := fun g v w => by
        obtain ⟨L, hL⟩ := τ.exists_linearMap_smul g
        simp only [← hL, map_add] }
  obtain ⟨Ω, Φ, hΩ, hΦ, hi, hg, hs⟩ := exists_tubeCoordinates l p c.components
    c.injective_components (fun z => (c.components_proj z).1) (fun z => (c.components_proj z).2) c.components_zeroAt
  choose s hs hsf hs0 using hs
  let N' := N.sum (.ofSpinors X τ)
  let e := N.sumProduct τ.finiteDimensional τ.exists_linearMap_smul
  let j (z : Suspended G N.Total a × F) : Suspended G N'.Total a := (e.symm (z.1.1, z.2), z.1.2)
  have hj : Continuous j := by fun_prop
  have hji : Injective j := fun z w h => by
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h
    obtain ⟨h5, h6⟩ := Prod.ext_iff.1 (e.symm.injective h3)
    exact Prod.ext (Prod.ext h5 h4) h6
  have hjg (g : G) (z) : j (g • z) = g • j z :=
    Prod.ext (N.sumProduct_symm_smul _ _ g (z.1.1, z.2)) rfl
  have hb (d : ℕ) : finrank ℝ (WithTrivialAction G (EuclideanSpace ℝ (Fin d))) = d :=
    finrank_euclideanSpace_fin
  obtain ⟨t, ht, ht0⟩ := exists_isOpenEmbedding_of_injOn (N := N'.toEquivariantVectorBundle)
    (Φ := fun z => j (Φ z)) (s := s) (d := dY + b + (finrank ℝ S + finrank ℝ F)) hΩ
    (hj.comp_continuousOn hΦ) (hji.comp_injOn hi)
    (fun g z hz => ⟨(hg g z hz).1, (congrArg j (hg g z hz).2).trans (hjg g _)⟩)
    (fun x => ⟨hs x, congrArg j (hs0 x)⟩)
    (fun z => by
      have h := ((hY z.1.1).prod (.of_finiteDimensional z.1.2)).prod
        ((HasChart.of_finiteDimensional z.2.1).prod (.of_finiteDimensional z.2.2))
      rwa [hb] at h) (fun v => by
      have h := (N'.hasChart v.1 (hX _)).prod (.of_finiteDimensional v.2)
      rw [hb] at h
      have h3 := c.finrank_eq v.1.1
      rw [finrank_sum, finrank_sum, finrank_sum, finrank_sum, h₁, h₂] at h3
      have h4 := N.finrank_sum (KOrientedBundle.productBundle X τ) v.1.1
      have h5 : finrank ℝ ((KOrientedBundle.productBundle X σ).Fibre v.1.1) = finrank ℝ S := rfl
      have h6 : finrank ℝ ((KOrientedBundle.productBundle X τ).Fibre v.1.1) = finrank ℝ F := rfl
      have h7 (d : ℕ) : finrank ℝ ((trivialBundle G X d).Fibre v.1.1) = d := hb d
      rw [h5, h7, h7] at h3
      rw [h6] at h4
      convert h using 1
      refine Eq.trans ?_ (congrArg (dX + · + a) h4.symm)
      omega)
  exact ⟨{ normal := N'
           Thickening := S × F
           form := _
           spinors := σ.prod τ
           tube := t
           isOpenEmbedding_tube := ht
           tube_zeroAt := fun x => (congrArg (fun z => z.1.1) (ht0 x)).trans (hsf x) }, rfl⟩

end EquivariantVectorBundle

end KTheory
