/-
The discs over one vertex.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedCount
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Discs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.VertexSections

/-!
# Discs over the vertices

The discs of the product between points over one vertex stay there.  They are the discs of the pair
over the vertex, with their indices.

## Main results

* `SymplecticKhovanov.IsResolved.exists_isCutOutWithIndex`: discs over a vertex are cut out.
-/

open Set Metric HeegaardFloer EmbeddedKahler SeidelSmith FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d N : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {E : Type*} [Norm E] {ι : M → E} {R : ℝ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))} {L₀ : Set M}
  {L : (Fin N → Bool) → Set M} {V : Set (M × (Fin N → ℂ))} (hV : IsResolved (d := d) L V)
  (hr : ∀ S, IsRegularFor J L₀ (L S)) (hA : IsSheared (fun _ => J) (planeShears N ι R) A)
  {x y : M × (Fin N → ℂ)} {u : C(closedBall (0 : ℂ) 1, M × (Fin N → ℂ))}

include hV hr hA

/-- **Discs over a vertex are cut out.** -/
theorem IsResolved.exists_isCutOutWithIndex
    (hu : IsDiscBetween (L₀ ×ˢ antidiagonal N) (shiftPlanes 1 '' V) A x y u)
    (h : ∀ z, (u z).2 = x.2) :
    ∃ n : ℕ, IsCutOutWithIndex A (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩ :
      WhitneyClass (L₀ ×ˢ antidiagonal N) (shiftPlanes 1 '' V) x y) u n := by
  obtain ⟨m, ζ⟩ := x
  obtain ⟨m', ζ'⟩ := y
  obtain ⟨S, hS : ζ = vertex S, -⟩ := hV.inter_shift.subset hu.left_mem
  subst hS
  obtain rfl : ζ' = vertex S :=
    (congrArg Prod.snd (hu.isWhitneyDisk.2.1 ⟨Complex.I, by simp⟩ rfl)).symm.trans (h _)
  obtain ⟨w, rfl⟩ : ∃ w : C(closedBall (0 : ℂ) 1, M), (fibreInclusion (vertex S)).comp w = u :=
    ⟨ContinuousMap.fst.comp u, ContinuousMap.ext fun z => Prod.ext rfl (h z).symm⟩
  have hw := (hV.isDiscBetween_vertex_iff hA).1 hu
  obtain ⟨n, hn⟩ := hr S m hw.left_mem m' hw.right_mem _ w ((mem_moduliSpace_iff
    (hA.isAlmostComplexPath_fibre (vertex S)) hw.left_mem hw.right_mem).2 ⟨hw, rfl⟩)
  exact ⟨n, (hV.isCrossedSection hA S).isCutOutWithIndex_comp hn fun r hr hl =>
    isLinearization_crossedRep hA hr hl⟩

end SymplecticKhovanov
