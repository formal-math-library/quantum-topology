/-
A split bordered diagram gives an analytic diagram that represents the manifold.
-/
import Canon.Lemmas.BorderedFloer.ClosedDiagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.ModelCode
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.Proofs.Represents

/-!
# The analytic diagram of a split bordered diagram

The analytic model of a bordered diagram with a code and a topological splitting represents the
bordered manifold, has its ends in the diagonal directions and has the same code, read with the
chart at the puncture; it is nice if the diagram is.

## Main results

* `FloerTheory.BorderedUniqueness.exists_analytic_of_isBorderedCode`: the diagram.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric BorderedFloer BorderedFloer.PointedMatchedCircle HeegaardFloer
open BorderedFloer.AnalyticDiagramTest (torusCircle directions)
open BorderedFloer.AnalyticDiagramTest renaming rotation → eighthTurn

noncomputable section

namespace FloerTheory.BorderedUniqueness

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- **A bordered diagram with a code and a topological splitting gives an analytic diagram** that
represents the manifold, with ends in the diagonal directions, with the same code read with the
chart at the puncture, and nice if the diagram is. -/
theorem exists_analytic_of_isBorderedCode {φ : ℝ × ℝ → M} {o : Manifold.Orientation (𝓡∂ 3) M}
    (ho : IsBorderedManifold torusCircle o (torusParametrisation φ))
    {g : ℕ} {C U : Set M} {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M}
    {l : Fin 2 → Circle → M} (hd : IsBorderedDiagramOf ((𝓡∂ 3).boundary M) φ g C U a b l)
    {m : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
    {pt : Fin m → M} {c : Fin m → OpenPartialHomeomorph (C ∩ U : Set M) ℂ} {w : M}
    (hcode : IsBorderedCodeAt (C ∩ U) a b l p₀ edge low up P pt c w)
    {e : (C ∩ U : Set M) → M} {Hα Hβ : Set M}
    (hs : IsTopologicalSplitting φ (C ∩ U) a b l (c p₀) e Hα Hβ) :
    ∃ (H : AnalyticBorderedDiagram torusCircle) (hg : H.alphaCount = g)
      (γ : Fin 2 → Circle → H.Surface),
      H.Represents o (torusParametrisation φ) ∧ H.angle = directions ∧ IsLoopPair H γ ∧
      IsBorderedCode univ (fun i => H.alpha (i.cast hg.symm))
        (fun j => H.beta (j.cast (by omega))) γ p₀ edge low up P ∧
      (∃ (pt' : Fin m → H.Surface)
          (c' : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ) (w' : H.Surface) (ρ : ℝ),
        IsBorderedCodeAt univ (fun i => H.alpha (i.cast hg.symm))
          (fun j => H.beta (j.cast (by omega))) γ p₀ edge low up P pt' c' w' ∧
        ρ ∈ Ioo (0 : ℝ) 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, H.endChart.symm z =
          ((c' p₀).symm ((ρ : ℂ) * eighthTurn.symm z) : (univ : Set H.Surface))) ∧
      (IsNiceBorderedDiagram (C ∩ U) a b l →
        IsNiceBorderedDiagram univ (fun i => H.alpha (i.cast hg.symm))
          (fun j => H.beta (j.cast (by omega))) γ) := by
  obtain ⟨H, hg, Φ, ρ, hM⟩ := exists_analyticDiagram hd.isBorderedDiagram.nonempty_homeomorph
    hd.lower_isEmbedding.1 hd.upper_isEmbedding hd.lower_isEmbedding.2 hd.upper_disjoint
    hd.lower_disjoint.1 hd.lower_disjoint.2.1 hd.lower_disjoint.2.2 hs.lower_connected
    hd.upper_connected hcode
  have hlS : ∀ s v, l s v ∈ C ∩ U := fun s v => (hd.lower_isEmbedding.2 s).2 ⟨v, rfl⟩
  have hS : (⋃ i, range (a i)) ∪ (⋃ s, range (l s)) ∪ (⋃ j, range (b j)) ⊆ C ∩ U :=
    union_subset (union_subset (iUnion_subset fun i => (hd.lower_isEmbedding.1 i).2)
      (iUnion_subset fun s => (hd.lower_isEmbedding.2 s).2))
      (iUnion_subset fun j => (hd.upper_isEmbedding j).2)
  obtain ⟨pt', w', -, -, h'⟩ := isBorderedCodeAt_pullback
    (a' := fun i => H.alpha (i.cast hg.symm)) (b' := fun j => H.beta (j.cast (by omega)))
    (l' := pulledLoop Φ l hlS) Φ hM.mem_alpha hM.mem_beta (coe_pulledLoop Φ hlS) hS hcode
  exact ⟨H, hg, pulledLoop Φ l hlS, hM.represents ho hd.parametrisation.2.1 hs, hM.angle_eq,
    hM.isLoopPair (fun s => (hd.lower_isEmbedding.2 s).1) hd.lower_disjoint.2.2.2 hlS hcode,
    ⟨pt', _, w', h'⟩,
    ⟨pt', _, w', ρ, h', hM.factor_mem, fun z hz => by
      rw [coe_pullbackChart_symm, ← hM.chart_eq z hz, Φ.symm_apply_apply]⟩,
    hM.isNiceBorderedDiagram hlS hS⟩

end FloerTheory.BorderedUniqueness

end
