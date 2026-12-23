/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.RibbonGraph
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Paths in the parallel copy of a stratum

The parallel copy of an arc or a coupon of a ribbon graph is a square, so that a path in it is
determined by its ends.

## Main results

* `RibbonGraph.copyPath_trans`: straight paths in the parallel copy are composed.
* `RibbonGraph.exists_path_eq_copyPath`: a path in the image of the parallel copy.
-/

open Set Topology RibbonGraphB
open scoped unitInterval

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {V W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph V) {Γ' : RibbonGraph W}

/-- A path in the parallel copy of a stratum is homotopic to the straight one. -/
theorem mk_map_copyPoint (e : Γ.Stratum) {a b : unitSquare} (γ : Path a b) :
    Path.Homotopic.Quotient.mk (γ.map (Γ.continuous_copyPoint e)) = .mk (Γ.copyPath e a b) := by
  have hc : Convex ℝ unitSquare := (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  have : ContractibleSpace unitSquare := hc.contractibleSpace ⟨a.1, a.2⟩
  let δ : Path a b := ⟨⟨fun s => ⟨AffineMap.lineMap a.1 b.1 (s : ℝ),
    hc.lineMap_mem a.2 b.2 s.2⟩, by fun_prop⟩, by simp, by simp⟩
  exact Path.Homotopic.Quotient.eq.2
    ((SimplyConnectedSpace.paths_homotopic γ δ).map ⟨_, Γ.continuous_copyPoint e⟩)

/-- Straight paths in the parallel copy of a stratum are composed. -/
theorem copyPath_trans (e : Γ.Stratum) (a b c : unitSquare) :
    Path.Homotopic.Quotient.trans (.mk (Γ.copyPath e a b)) (.mk (Γ.copyPath e b c)) =
      .mk (Γ.copyPath e a c) := by
  have hc : Convex ℝ unitSquare := (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  have : PathConnectedSpace unitSquare :=
    isPathConnected_iff_pathConnectedSpace.1 (hc.isPathConnected ⟨a.1, a.2⟩)
  let α : Path a b := PathConnectedSpace.somePath a b
  let β : Path b c := PathConnectedSpace.somePath b c
  rw [← Γ.mk_map_copyPoint e α, ← Γ.mk_map_copyPoint e β, ← Γ.mk_map_copyPoint e (α.trans β),
    Path.map_trans]
  rfl

variable {Γ}

/-- A path in the image of the parallel copy of a stratum under an embedding is the image of a path
that is homotopic to the straight one. -/
theorem exists_path_eq_copyPath {j : V.W → W.W} (hj : Continuous j) (hji : Function.Injective j)
    (e : Γ.Stratum) {a b : unitSquare} {w v : ↥Γ'.supportᶜ} (δ' : Path w v)
    (hδ : ∀ s, ∃ c, (δ' s : W.W) = j (Γ.copyPoint e c)) (hw : (w : W.W) = j (Γ.copyPoint e a))
    (hv : (v : W.W) = j (Γ.copyPoint e b)) :
    ∃ δ : Path (Γ.copyPoint e a) (Γ.copyPoint e b),
      Path.Homotopic.Quotient.mk δ = .mk (Γ.copyPath e a b) ∧ ∀ s, (δ' s : W.W) = j (δ s) := by
  have hc : CompactSpace unitSquare :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have hl : IsClosedEmbedding fun c => j (Γ.copyPoint e c) := by
    refine Continuous.isClosedEmbedding (hj.comp (continuous_subtype_val.comp
      (Γ.continuous_copyPoint e))) fun c c' h => Subtype.ext ?_
    have hb : ∀ c : unitSquare, ((c.1.1, c.1.2, 1) : ℝ × ℝ × ℝ) ∈ FieldTheoryResults.SurgeryHQFT.box :=
      fun c => ⟨c.2.1, c.2.2, by norm_num⟩
    have h := Γ.injOn_thick e (hb c) (hb c') (hji h)
    exact Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) h)
      (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h)
  choose u hu using hδ
  have hu' : Continuous u := by
    refine hl.isInducing.continuous_iff.2 ?_
    rw [show (fun c => j (Γ.copyPoint e c)) ∘ u = fun s => (δ' s : W.W) from
      funext fun s => (hu s).symm]
    fun_prop
  let p : Path a b := ⟨⟨u, hu'⟩,
    hl.injective ((hu 0).symm.trans ((congrArg Subtype.val δ'.source).trans hw)),
    hl.injective ((hu 1).symm.trans ((congrArg Subtype.val δ'.target).trans hv))⟩
  exact ⟨p.map (Γ.continuous_copyPoint e), Γ.mk_map_copyPoint e p, hu⟩

end FurtherTheory.GraphHQFT.RibbonGraph
