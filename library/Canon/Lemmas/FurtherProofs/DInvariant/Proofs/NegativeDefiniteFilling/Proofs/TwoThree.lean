import Canon.Lemmas.Bordism.Cospan
import Canon.Lemmas.Bordism.UpsideDown
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Assembly
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Tactic.Have
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Cobordisms of two- and three-handles

A cobordism from `M` to `N` with handles of index two and three is, upside down, a cobordism from
`-N` to `-M` with handles of index one and two, on which the conjugate of a `Spin^c` structure
restricts to the same classes of fields.  With vanishing second Betti number it is negative
definite, so the inequality for those cobordisms and `d(-Y, t) = -d(Y, t)` give the inequality
for it.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.hasHandlesIn_upsideDown`: the handles of the bordism
  turned upside down. -/

open scoped Manifold ContDiff Polynomial LaurentPolynomial

open Set

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

variable {M N : BordismB.ClosedOrientedManifold 3}

/-- Handles of index two and three are, upside down, handles of index one and two. -/
theorem hasHandlesIn_upsideDown {W : BordismB M N} (h : HasHandlesIn W {2, 3}) :
    HasHandlesIn W.upsideDown {1, 2} := by
  obtain ⟨F, hF⟩ := h
  refine ⟨F.upsideDown, fun x hx => ?_⟩
  have hx' : Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x :=
    (Manifold.isCriticalPoint_const_sub_iff 1).1 hx
  have hadd : Manifold.morseIndexB (𝓡∂ 4) F.upsideDown.toFun x +
      Manifold.morseIndexB (𝓡∂ 4) F.toFun x = 4 := F.morseIndexB_upsideDown_add hx'
  rcases hF x hx' with h | h
  · exact Or.inr (by rw [Set.mem_singleton_iff]; omega)
  · rw [Set.mem_singleton_iff] at h
    exact Or.inl (by omega)

end FurtherProofs.DInvariant.FloerAnalysis

end
