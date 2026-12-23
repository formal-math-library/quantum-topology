/-
The parity of the values of a Chern class on the closed cores of a 2-handlebody.
-/
import Canon.CGP.QuadraticLinking
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Lambda.Section
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Parity.ChartExists

/-!
# Chern classes are characteristic

On the closed core of a handle of a 2-handlebody the Chern class of an almost complex structure off
finitely many points has the parity of the framing of the handle.

## Main results

* `FurtherNotions.QuadraticCorrection.even_capValue_sub_framedLinkingMatrix`.
-/

open Metric AlgebraicTopology FloerAnalysis FloerTheory.NegativeDefinite CGP.IsQuadraticLinkingValue
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.QuadraticCorrection

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W}
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {b : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- **A Chern class is characteristic for the linking matrix.** -/
theorem even_capValue_sub_framedLinkingMatrix
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hW : Kirby.IsTwoHandlebodyData oW T φ b η) {S : AlmostComplexPair oW}
    {c : relativeCocycles ℤ W ℤ (∅ : Set W) 2} (hc : S.IsChernClass (Submodule.Quotient.mk c))
    (j : Fin m) : Even (capValue φ c.1 j - framedLinkingMatrix T j j) := by
  have : T2Space W := (FurtherNotions.SpinSurface.isHandleMaps hW).t2Space
  have : CompactSpace W := φ.compactSpace
  obtain ⟨ζ, hζ⟩ := exists_isPairPrimitive S hc c rfl
  obtain ⟨C, hC⟩ := exists_spaceChart hT j
  have h := singularCoboundary_comp_addMonoidHom_ringChange ℤ ℚ (Int.castAddHom ℚ) c.1
  rw [(mem_relativeCocycles_iff.1 c.2).2] at h
  obtain ⟨q, hq, hqe⟩ := C.exists_capValue_eq hW (h.trans (funext fun _ => Int.cast_zero)) hζ
  have hq' : capValue φ c.1 j = q := by
    refine Int.cast_injective (α := ℚ) (Eq.trans ?_ hq)
    rw [capValue, capValue, Int.cast_sub]
    exact (congrArg₂ _ (discValue_comp (Int.castAddHom ℚ) c.1 _)
      (discValue_comp (Int.castAddHom ℚ) c.1 _)).symm
  rw [hq', Int.even_sub, hqe, hC, Int.not_odd_iff_even, framedLinkingMatrix,
    Knot.Link.linkingMatrix_apply_self]

end FurtherNotions.QuadraticCorrection

end
