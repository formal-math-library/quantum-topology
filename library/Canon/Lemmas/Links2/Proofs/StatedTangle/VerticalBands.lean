/-
Vertical bands run along vertically framed curves.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.EmbeddedDiagram
import Canon.Lemmas.Links2.Proofs.StatedTangle.VerticalFraming

/-!
# Vertical bands along vertically framed curves

`Published2.Links.StatedTangle.IsVerticalBandsOf α T` says that the bands of the official tangle `T`
stand vertically over the framed curves of `α`.  When the framing of `α` is vertical, these bands
run along the curves in the sense of `Published2.Links.StatedTangle.IsBandsOf`, so `T` represents
`α`.

## Main results

* `Published2.Links.StatedTangle.IsVerticalBandsOf.isBandsOf`
-/

open Set Canon.Skein Skein Skein.MarkedBridge
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **Vertical bands** over the curves of a vertically framed tangle run along these curves. -/
theorem IsVerticalBandsOf.isBandsOf {α : Canon.Skein.StatedTangle F}
    {T : StatedSurfaceTangle (𝓡∂ 2) F} (h : IsVerticalBandsOf α T)
    (hα : α.toTangle.IsVertical) : IsBandsOf α T := by
  obtain ⟨r, hr, hp, hT⟩ := h
  have e (c : ℝ) : ((0, c) : Vec3) = (c / r) • (0, r) := by
    rw [Prod.smul_mk, smul_zero, smul_eq_mul, div_mul_cancel₀ _ hr.ne']
  refine ⟨_, _, hp, hT, fun i t => ?_, fun j t ht => ?_⟩
  · obtain ⟨c, hc, hv⟩ := hα.loop i t
    refine follows_of_smul (div_pos hc hr) (verticalFraming_zero (loopPoint α.toTangle) r i t).symm
      (hv.trans ((e c).trans (congrArg _ (loopAcross_verticalFraming α.toTangle r i t).symm)))
      (linearIndependent_pair_of_injective (v := (1, 0)) (w := (0, 1))
        (hp.1.1.2.2.1 i t 0 (by simp)) (by simp))
  · obtain ⟨c, hc, hv⟩ := hα.arc j t ht
    refine follows_of_smul (div_pos hc hr) (verticalFraming_zero (arcPoint α.toTangle) r j t).symm
      (hv.trans ((e c).trans (congrArg _ (bandAcross_verticalFraming α.toTangle r j ht).symm)))
      (linearIndependent_pair_of_injective (v := (1, 0)) (w := (0, 1))
        (hp.1.2.2.1 j (t, 0) ⟨ht, by norm_num, zero_le_one⟩) (by simp))

end Published2.Links.StatedTangle
