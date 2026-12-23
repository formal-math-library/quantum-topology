import Canon.Lemmas.Links3.Proofs.Knot.TopologicallySlice

/-!
# Flat half-plane charts and proper surfaces

A set in a four-manifold with boundary has flat half-plane charts, and is closed, exactly when it is
a proper submanifold of dimension two.
-/

namespace Published3.Links

/-- The proper submanifolds of dimension two of a four-manifold are the closed sets with flat
half-plane charts. -/
theorem isProperSubmanifold_iff_hasFlatHalfPlaneCharts {X : Type*} [TopologicalSpace X]
    {D : Set X} :
    TopManifold.IsProperSubmanifold 4 2 D ↔ IsClosed D ∧ Canon.HasFlatHalfPlaneCharts D := by
  rw [hasFlatHalfPlaneCharts_iff]
  exact and_iff_right (by norm_num)

end Published3.Links
