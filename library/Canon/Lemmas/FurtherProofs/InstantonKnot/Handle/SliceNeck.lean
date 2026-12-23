/-
The slice with a handle separates the ends of the cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.CrossNeck
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Neck

/-!
# The slice with a handle in the cylinder

The neck round the slice with a handle separates the ends of the cylinder.

## Main results

* `FurtherProofs.InstantonKnot.Handle.Ball.exists_isCrossNeck`
-/

open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot.Handle

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]

/-- **The neck of the slice with a handle** separates the ends of the cylinder. -/
theorem Ball.exists_isCrossNeck [CompactSpace Y] (e : Ball Y) (oY : Manifold.Orientation (𝓡 3) Y) :
    ∃ oK : Manifold.Orientation (𝓡 3) e.slice,
      (∃ c t b, IsCrossNeck oK oY c t b ∧ ∀ y, c (0, y) = y) ∧
        ∀ y : e.slice, y.1.2 ∉ e.core → oK.PreservesAt oY (fun y => y.1.2) y := by
  obtain ⟨oK, c, δ, hδ, hδ', hc, hc', hc0, hcq, hK⟩ := e.exists_neck Manifold3.realLine oY
  refine ⟨oK, ⟨c.toOpenPartialHomeomorph, fun z => e.height z / δ, 2, ⟨hc, hc'.trans ?_,
    c.contMDiffOn_toFun, c.contMDiffOn_invFun, fun q hq => (hcq q hq).2,
    e.contMDiff_height.continuous.div_const δ, fun q hq => ?_, fun z hz => ?_, fun z hz => ?_⟩,
    hc0⟩, hK⟩
  · ext z
    rw [Set.mem_ofPred, Set.mem_ofPred, abs_div, abs_of_pos hδ, div_lt_one hδ]
  · exact (div_eq_iff hδ.ne').2 ((hcq q hq).1.trans (mul_comm _ _))
  · rw [div_le_iff₀ hδ, height_of_two_le (by rw [abs_of_nonpos] <;> linarith), ramp_of_le] <;>
      linarith
  · rw [le_div_iff₀ hδ, height_of_two_le (hz.trans (le_abs_self _)), ramp_of_half_le] <;> linarith

end FurtherProofs.InstantonKnot.Handle
