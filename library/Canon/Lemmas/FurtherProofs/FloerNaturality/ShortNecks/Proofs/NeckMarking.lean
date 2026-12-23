/-
The old piece of a marked surface of a neck is holomorphic.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.SurfaceFamily
import Canon.Lemmas.FloerTheory.Naturality.StageEdges.JoinedPath
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ShortNeck

/-!
# The old piece of a marked neck

A marked surface of a neck is given by the derivative of the marking on the two pieces.  On the old
piece the marking is holomorphic both ways.

## Main results

* `FurtherProofs.FloerNaturality.IsNeckMarking.contMDiffOn_old`: the old piece.
* `FurtherProofs.FloerNaturality.IsNeckMarking.contMDiffOn_neckOuter`: its part outside a circle.
-/

open Set Metric Function FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality
open HeegaardFloer FloerAnalysis.Beltrami FloerAnalysis.PairBlend
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} {X : MarkedSurface (ModelSurface c)}

/-- **The old piece is holomorphic both ways.** -/
theorem IsNeckMarking.contMDiffOn_old (h : IsNeckMarking c P X) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (oldMap c ≫ₕ X.map.toHomeomorph.toOpenPartialHomeomorph)
        (oldMap c ≫ₕ X.map.toHomeomorph.toOpenPartialHomeomorph).source ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (oldMap c ≫ₕ X.map.toHomeomorph.toOpenPartialHomeomorph).symm
        (oldMap c ≫ₕ X.map.toHomeomorph.toOpenPartialHomeomorph).target := by
  refine FloerTheory.StageEdges.contMDiffOn_omega_and_symm fun x hx => ?_
  have hx' : x ∈ (oldMap c).source := hx.1
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (X.map ∘ oldMap c) x :=
    ((X.map.contMDiff _).mdifferentiableAt (by simp)).comp x
      (((contMDiffOn_real (contMDiffOn_oldMap c).1).contMDiffAt
        ((oldMap c).open_source.mem_nhds hx')).mdifferentiableAt (by simp))
  refine (mdifferentiableAt_of_dbarMap hd ?_).mdifferentiableWithinAt
  have h1 : ∀ L : ℂ →L[ℝ] ℂ, L (Complex.I * 1) = Complex.I * L 1 → dbarMap L = 0 := fun L hL => by
    rw [mul_one] at hL
    rw [dbarMap, hL, ← mul_assoc, Complex.I_mul_I]
    ring
  exact h1 _ (h.old x hx' 1)

/-- The part of the old piece outside a circle is holomorphic both ways. -/
theorem IsNeckMarking.contMDiffOn_neckOuter (h : IsNeckMarking c P X)
    (c₀ : BoundaryCoordinates D.Surface 1) (ρ : ℝ) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (neckOuter c₀ X.map.toHomeomorph ρ)
        (neckOuter c₀ X.map.toHomeomorph ρ).source ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (neckOuter c₀ X.map.toHomeomorph ρ).symm
        (neckOuter c₀ X.map.toHomeomorph ρ).target := by
  refine ⟨h.contMDiffOn_old.1.mono fun x hx => ⟨?_, hx.2⟩, h.contMDiffOn_old.2.mono ?_⟩
  · exact hx.1.1
  · exact fun y hy => ⟨hy.1, hy.2.2⟩

end FurtherProofs.FloerNaturality

end
