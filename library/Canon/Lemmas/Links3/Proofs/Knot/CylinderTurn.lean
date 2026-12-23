import Canon.Lemmas.Knot.CylinderTurnMutation

/-!
# Turned cylinders and mutation

Turning the part of a link inside the unit cylinder of `ℝ³` is a Conway mutation of the link in the
3-sphere: the ball of the mutation is a tall ellipsoid inside the cylinder, which contains this part
of the link.

## Main results

* `Published3.Links.isCylinderTurn_isMutant`: links that differ by a turned cylinder are mutants.
-/

open scoped Manifold EuclideanSpace

namespace Published3.Links

/-- The four-dimensional Euclidean space has dimension `3 + 1`. -/
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- **A turned cylinder is a special case of Conway mutation**: when a link of `ℝ³` is turned inside
the unit cylinder, the images of the two links in the 3-sphere differ by the mutation in a ball
about the same axis, and so they are mutants. -/
theorem isCylinderTurn_isMutant {n : ℕ} {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {a : Fin 3} (h : L.IsCylinderTurn L' a) :
    (∃ φ, L.toSphere.IsMutationAlong L'.toSphere φ a) ∧ L.toSphere.IsMutant L'.toSphere := by
  obtain ⟨φ, hφ⟩ := h.exists_isMutationAlong
  exact ⟨⟨φ, hφ⟩, L.toSphere, L'.toSphere, φ, a, .refl _, hφ, .refl _⟩

end Published3.Links
