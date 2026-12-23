/-
Sums over the diagrams on the edges of a graph to which only parallel strands contribute.
-/
import Canon.Lemmas.Skein.TrunkGraph
import Canon.Lemmas.TemperleyLieb.JonesWenzl
import Canon.WRT.LollipopTree

/-!
# Sums of parallel strands

A coloured graph is a sum over diagrams on its edges.  If only the parallel strands count, then the
sum has one term, with coefficient one.

## Main results

* `FurtherTheorems.GraphLikeBasis.sum_eq_of_parallel`: the sum of parallel strands.
* `FurtherTheorems.GraphLikeBasis.stickColour_trunk`: the sticks of two loops on a trunk.
-/

open Skein WRT

namespace FurtherTheorems.GraphLikeBasis

/-- **The sum of parallel strands.**  A combination of terms of diagrams on the edges, of which only
those of the parallel strands are not zero. -/
theorem sum_eq_of_parallel {nE : ℕ} {σ : Fin nE → ℕ} {ι M : Type*} [Fintype ι] [AddCommGroup M]
    [Module ℂ M] {δ : ℂ} (f : ι → ℂ) {w : (∀ e, TemperleyLiebB.Diagram (σ e) (σ e)) → ι → M}
    (hw : ∀ D s, D ≠ (fun _ => .id _) → w D s = 0) :
    ∑ D, ∑ s, (f s * ∏ e, (TemperleyLiebB.TL.basis ℂ δ (σ e)).repr
      (TemperleyLiebB.jonesWenzl ℂ δ (σ e)) (D e)) • w D s = ∑ s, f s • w (fun _ => .id _) s := by
  rw [Fintype.sum_eq_single (fun _ => .id _) fun D hD =>
    Finset.sum_eq_zero fun s _ => by rw [hw D s hD, smul_zero]]
  rw [Finset.prod_eq_one fun e _ => TemperleyLiebB.eps_jonesWenzl _ _]
  simp only [mul_one]

/-- The sticks of two loops on a trunk. -/
theorem stickColour_trunk (σ : Fin 5 → ℕ) :
    stickColour TrunkGraph.graph (![0, 1] : Fin 2 → Fin 5) σ = ![σ 2, σ 3] := by
  have h : ∀ i : Fin 2, (TrunkGraph.graph.halfEdges (TrunkGraph.graph.ends
      ((![0, 1] : Fin 2 → Fin 5) i) false)).filter (fun h => h.1 ≠ (![0, 1] : Fin 2 → Fin 5) i) =
      {(![(2, false), (3, true)] : Fin 2 → Fin 5 × Bool) i} := by
    unfold StripGraph.halfEdges TrunkGraph.graph TrunkGraph.ends
    decide
  funext i
  rw [stickColour, h, Finset.sum_singleton]
  fin_cases i <;> rfl

end FurtherTheorems.GraphLikeBasis
