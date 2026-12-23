/-
The surgery that a chain attached to a plumbing tree performs.
-/
import Canon.Lemmas.FurtherTheorems.PlumbedSurgery.Homology
import Canon.Lemmas.FurtherTheorems.PlumbedSurgery.Presentation

/-!
# The surgery coefficient of a chain

Attaching a chain at a vertex of a plumbing tree performs a surgery on the fibre over the vertex.
From the Seifert longitude its coefficient is `Plumbing.Graph.seifertCoefficient`.

## Main results

* `Plumbing.Graph.exists_isPlumbingPresentation_of_seifertCoefficient_eq`
-/

open FurtherTheory Manifold3 FurtherTheorems.PlumbedSurgery
open scoped Manifold ContDiff

noncomputable section

namespace Plumbing.Graph

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oN : Manifold.Orientation (𝓡 3) N}

/-- **The surgery that a chain performs.**  Let a leaf at the vertex `v` of a plumbing tree `Γ` give
the complement of a knot in `M`, and let the parallel of its tube `U` be the Seifert longitude.  If
`Γ.seifertCoefficient v w` is `p / r`, or `∞` for `r = 0`, then the `p / r` surgery on the knot is
the plumbed manifold of the tree with the chain `w` attached at `v`. -/
theorem exists_isPlumbingPresentation_of_seifertCoefficient_eq {s n : ℕ} {Γ : Graph s} {v : Fin s}
    {m : ℤ} {K : Knot.Link (𝓡 3) M 1} {U : Knot.Tube K} (hU : U.IsZeroFramed)
    (h : IsPlumbedKnotComplement (Γ.attachChain v ![m]) (Fin.last s) o U)
    (hdet : Γ.linkingMatrix.det ≠ 0) {p r : ℤ}
    (hN : IsOrientedDehnSurgery o U (fun _ => p) (fun _ => r) oN) {w : Fin (n + 1) → ℤ}
    (hw : Γ.seifertCoefficient v w = if r = 0 then ⊤ else ((p / r : ℚ) : WithTop ℚ)) :
    ∃ (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s + (n + 1)))
      (V : Knot.Tube L) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N),
      (Γ.attachChain v w).IsPlumbingPresentation V oN φ := by
  have hm := framing_eq h hdet (U.isZeroFramed_iff_forall_hasFraming_zero.1 hU 0)
  refine exists_isPlumbingPresentation_attachChain h hN ?_
  rw [Γ.seifertCoefficient_eq_of_det_ne_zero hdet] at hw
  by_cases hr : r = 0
  · rw [if_pos hr] at hw
    have h0 : (chainPair (List.ofFn w)).2 = 0 := by
      by_contra h0
      rw [if_neg h0] at hw
      exact WithTop.coe_ne_top hw
    rw [h0, hr]
    ring
  · have h0 : (chainPair (List.ofFn w)).2 ≠ 0 := fun h0 => by
      rw [if_pos h0, if_neg hr] at hw
      exact WithTop.coe_ne_top hw.symm
    rw [if_neg h0, if_neg hr, WithTop.coe_inj, chainFraction] at hw
    have hr' : (r : ℚ) ≠ 0 := Int.cast_ne_zero.2 hr
    have h0' : ((chainPair (List.ofFn w)).2 : ℚ) ≠ 0 := Int.cast_ne_zero.2 h0
    refine Int.cast_injective (α := ℚ) ?_
    push_cast at hm ⊢
    rw [← sub_eq_zero.1 hm.symm] at hw
    field_simp at hw
    linarith

end Plumbing.Graph

end
