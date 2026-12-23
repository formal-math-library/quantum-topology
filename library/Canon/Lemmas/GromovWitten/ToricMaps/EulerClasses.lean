/-
The Euler classes of the bundles of the normalisation sequence.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.MarkBundle
import Canon.Lemmas.GromovWitten.FixedMaps.ObstructionBundle
import Canon.Lemmas.GromovWitten.ToricMaps.Bundles

/-!
# The Euler classes of the bundles of the normalisation sequence

The bundles of the normalisation sequence are constant, but for the first cohomology groups of the
curves at the vertices.  So their Euler classes are products of weights and of classes of dual Hodge
bundles.

## Main results

* `GromovWitten.CurveGraph.eulerClass_vertexSections`,
  `GromovWitten.CurveGraph.eulerClass_moving_edgeSections`: the sections.
* `GromovWitten.CurveGraph.eulerClass_endValues`: the values at the ends of the edges.
* `GromovWitten.CurveGraph.eulerClass_vertexObstructions`,
  `GromovWitten.CurveGraph.eulerClass_edgeObstructions`: the obstructions.
-/

open Finset FurtherTheory FurtherNotions StableNodalCurve StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.CurveGraph

open FixedMaps

variable {V E : Type} {n r : ℕ} [DecidableEq V] (Γ : CurveGraph V E n)

section vertices

variable (W : V → Fin r → ℂ)

theorem eulerClass_vertexSections [Fintype V] : (Γ.vertexSections W).eulerClass Γ.two_lt_numPoints =
    ∏ v, algebraMap ℂ _ (∏ i, W v i) := by
  simp only [vertexSections, TorusBundle.eulerClass_pi, TorusBundle.eulerClass_line, map_prod]

theorem eulerClass_endValues [Fintype V] [Fintype E] :
    (Γ.endValues W).eulerClass Γ.two_lt_numPoints =
      ∏ v, algebraMap ℂ _ ((∏ i, W v i) ^ (Γ.edgeEnds v).card) := by
  simp only [endValues, TorusBundle.eulerClass_pi, TorusBundle.eulerClass_line, ← map_prod]
  rw [← prod_fiberwise univ fun s : E × Bool => Γ.ends s.1 s.2]
  refine congrArg _ (prod_congr rfl fun v _ => ?_)
  rw [← prod_const]
  exact prod_congr rfl fun s hs => by rw [mem_edgeEnds.1 hs]

theorem eulerClass_vertexObstructions [Fintype V] :
    (Γ.vertexObstructions W).eulerClass Γ.two_lt_numPoints =
      ∏ v, if Γ.IsPoint v then 1 else ∏ i, Γ.atVertex v (dualHodgeClass _ _ (W v i)) := by
  simp only [vertexObstructions, TorusBundle.eulerClass_pi, TorusBundle.eulerClass_single,
    eulerAt_dual_hodgeBundle]
  rw [prod_coe_eq (fun v => ¬ Γ.IsPoint v) fun v => ∏ i, Γ.atVertex v (dualHodgeClass _ _ (W v i))]
  exact prod_congr rfl fun v _ => ite_not ..

end vertices

section edges

variable [Fintype E] (W : V → Fin r → ℂ) (c : E → ℂ) (l : E → Fin r → ℤ)

theorem eulerClass_edgeObstructions :
    (Γ.edgeObstructions W c l).eulerClass Γ.two_lt_numPoints = algebraMap ℂ _
      (∏ k, ∏ i, ∏ j ∈ Ioo (l k i) 0, (W (Γ.ends k false) i - j * c k)) := by
  simp only [edgeObstructions, TorusBundle.eulerClass_pi, TorusBundle.eulerClass_line, ← map_prod]
  exact congrArg _ (prod_congr rfl fun k _ => prod_congr rfl fun i _ =>
    prod_coe_sort (Ioo (l k i) 0) fun j : ℤ => W (Γ.ends k false) i - j * c k)

open Classical in
theorem eulerClass_moving_edgeSections :
    (Γ.edgeSections W c l).moving.eulerClass Γ.two_lt_numPoints = algebraMap ℂ _
      (∏ k, ∏ i, ∏ j ∈ Icc 0 (l k i) with W (Γ.ends k false) i - (j : ℤ) * c k ≠ 0,
        (W (Γ.ends k false) i - j * c k)) := by
  simp only [edgeSections, TorusBundle.eulerClass_moving_pi, TorusBundle.eulerClass_moving_line,
    ← map_prod]
  refine congrArg _ (prod_congr rfl fun k _ => prod_congr rfl fun i _ => ?_)
  rw [prod_filter]
  refine (prod_coe_sort (Icc 0 (l k i)) fun j : ℤ => if W (Γ.ends k false) i - j * c k = 0 then
    (1 : ℂ) else W (Γ.ends k false) i - j * c k).trans (prod_congr rfl fun j _ => ?_)
  rw [ite_not]

end edges

end GromovWitten.CurveGraph
