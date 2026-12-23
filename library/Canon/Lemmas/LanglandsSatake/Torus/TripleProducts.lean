import Canon.LanglandsSatake.Torus.TriplePoints

/-!
# The threefold convolution Grassmannian of a torus as a product

The maps that forget the last factors, followed by the convolution maps, identify the points of
`LT ×^{L⁺T} LT ×^{L⁺T} Gr_T` with the triples of points of `Gr_T`.

## Main results

* `LanglandsSatake.Torus.TriplePoints.bijective_convolutionMaps`.
-/

universe u

namespace LanglandsSatake.Torus.TriplePoints

set_option maxSynthPendingDepth 4 in
/-- **The threefold convolution Grassmannian is a product**: the class of `(g₁, g₂, z)` is given by
the points `g₁`, `g₁ g₂` and `g₁ g₂ z` of `Gr_T`, and these are arbitrary. -/
theorem bijective_convolutionMaps {k : Type u} [Field k] {M : Type u} [AddCommGroup M] :
    Function.Bijective fun t : TriplePoints k M =>
      (first t, TwistedPoints.convolutionMap (leftInner t), convolutionMap t) := by
  have h (t : TriplePoints k M) : TwistedPoints.convolutionMap (leftInner t) =
      first t + second t := TwistedPoints.convolutionMap_eq _
  refine ⟨fun s t hst => ?_, fun ⟨a, b, c⟩ => ⟨ofTriple a (b - a) (c - b), ?_⟩⟩
  · simp only [h, convolutionMap_eq, Prod.mk.injEq] at hst
    obtain ⟨h₁, h₂, h₃⟩ := hst
    rw [h₁] at h₂ h₃
    rw [add_left_cancel h₂] at h₃
    rw [← ofTriple_coordinates s, ← ofTriple_coordinates t, h₁, add_left_cancel h₂,
      add_left_cancel h₃]
  · obtain ⟨h₁, h₂, h₃⟩ := coordinates_ofTriple a (b - a) (c - b)
    simp [h, convolutionMap_eq, h₁, h₂, h₃]

end LanglandsSatake.Torus.TriplePoints
