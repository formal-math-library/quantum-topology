/-
Fibres of genus at least two have positive complexity.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.Crossing
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Collar
import Canon.Lemmas.Surface.EulerType

/-!
# The complexity of a fibre

## Main results

* `FurtherProofs.PropertyP.IsCircleMap.complexity_pos`
* `FurtherProofs.PropertyP.IsOddFibre.complexity_pos`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] (o : Manifold.Orientation (𝓡 3) N)
  {a b E : N → ℂ}

include o

/-- A connected regular fibre with three dual pairs of curves and maps to the circle is a closed
surface of genus at least two, so it has positive complexity. -/
theorem IsCircleMap.complexity_pos (hE : IsCircleMap E)
    (hr : ∀ x, E x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x ≠ 0) (hc : IsConnected {x | E x = 1})
    (h : HasDualCurves {x | E x = 1} 3) : 0 < complexity E := by
  obtain ⟨S, _, _, _, _, _, _, J, ρ, hJ, hρ⟩ := exists_isCollar hE.contMDiff hE.norm_eq_one hr hc
  obtain ⟨o'⟩ := hJ.nonempty_orientation hρ.le hE.contMDiff o
  obtain ⟨n, hS⟩ := exists_isOfType o'
  have hn := two_le_genus hS (hJ.hasDualCurves hρ.le h)
  rw [hJ.complexity_eq, hS.eulerCharacteristic_eq_of_punctured]
  push_cast
  omega

/-- **An odd fibre has positive complexity.** -/
theorem IsOddFibre.complexity_pos (h : IsOddFibre a b E) : 0 < complexity E :=
  IsCircleMap.complexity_pos o ⟨h.contMDiff, h.norm_eq_one⟩ h.mfderiv_ne_zero h.isConnected
    h.hasDualCurves

end FurtherProofs.PropertyP

end
