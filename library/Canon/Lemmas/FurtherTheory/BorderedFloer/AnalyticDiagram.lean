/-
Analytic diagrams of the torus are bordered Heegaard diagrams.
-/
import Canon.Lemmas.FurtherTheory.BorderedFloer.DiagramCode
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.AnalyticSurface

/-!
# Analytic diagrams are bordered Heegaard diagrams

An analytic diagram whose boundary is the torus circle lies on a surface with a puncture.  With two
loops that close up its arcs through the puncture it is a bordered Heegaard diagram.

## Main results

* `FurtherTheory.BorderedCode.exists_isBorderedDiagram`: the circles and the loops are a bordered
  diagram.
-/

open Set Topology BorderedFloer FloerTheory.BorderedUniqueness
open FloerTheory.BorderedUniqueness.Stabilised
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FurtherTheory.BorderedCode

/-- **An analytic diagram is a bordered Heegaard diagram**, once loops close up its arcs. -/
theorem exists_isBorderedDiagram (H : AnalyticBorderedDiagram torusCircle)
    {γ : Fin 2 → Circle → H.Surface} (hγ : IsLoopPair H γ) :
    ∃ e z, IsBorderedDiagram (univ : Set H.Surface) H.alpha (upperCircles H) γ e z := by
  obtain ⟨m, p₀, edge, low, up, P, pt, c, w, h, -⟩ := exists_isBorderedCodeAt H hγ
  have hsys := isCurveSystem_of_isLoopPair hγ
  have hl : γ 1 1 = γ 0 1 := (hγ 1).2.2.1.trans (hγ 0).2.2.1.symm
  obtain ⟨f⟩ := H.genus_spec
  refine BorderedFloer.exists_isBorderedDiagram
    ⟨(Homeomorph.Set.univ _).trans (f.trans (Homeomorph.setCongr (by rw [add_comm])))⟩
    (fun j => ⟨hsys.beta j, subset_univ _⟩) hsys.beta_disjoint ?_
    ⟨fun i => ⟨hsys.alpha i, subset_univ _⟩, fun s => ⟨hsys.loop s, subset_univ _⟩⟩
    ⟨hsys.alpha_disjoint, hsys.alpha_loop, ?_, hl⟩ ?_ (transverse_of_isBorderedCodeAt h)
  · rw [iUnion_range_upperCircles]
    exact ⟨⟨H.puncture, trivial, (puncture_notMem_betaSet H hγ h).2⟩,
      isPreconnected_compl_betaSet H hγ h⟩
  · exact hsys.loop_inter.antisymm (singleton_subset_iff.2 ⟨⟨1, rfl⟩, 1, hl⟩)
  · rw [hγ.union_eq, ← compl_eq_univ_sdiff]
    exact H.connected.1

end FurtherTheory.BorderedCode
