/-
The isotopy extension theorem for links of a compact manifold without boundary, with support in
an open set that contains the moving link.
-/
import Canon.Lemmas.Knot.IsotopyFlow
import Canon.Lemmas.Knot.IsotopyVelocityField

/-!
# Isotopy extension in a compact manifold

Let `F` be a smooth family of links of a compact Hausdorff smooth manifold `M` of finite
dimension, without boundary.  A homeomorphism of `M` carries the link `F 0` to the link `F 1`:
the velocity of the family extends to a vector field on `ℝ × M`
(`IsotopyExtension.exists_velocity_section`), and the flow of that field for the time `1`
carries the first link to the last (`Knot.Link.exists_homeomorph_of_velocity_field`).  The
homeomorphism is the identity off any given open set that contains the links `F u` for
`0 ≤ u ≤ 1`.

## Main result

* `Knot.Link.exists_homeomorph_of_isotopy`: the statement above.  It is used for the links of a
  thickened surface, whose isotopies are extended to homeomorphisms which fix the two ends.
-/

open scoped ContDiff Manifold

namespace Knot

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- **Isotopy extension in a compact manifold.**  Let `F` be a smooth family of links of a
compact Hausdorff smooth manifold `M` of finite dimension, without boundary, and let `U` be an
open set of `M` which contains the links `F u` for `0 ≤ u ≤ 1`.  Then a homeomorphism of `M`
which is the identity off `U` carries `F 0` to `F 1`, parameter by parameter. -/
theorem exists_homeomorph_of_isotopy [CompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [IsManifold I ∞ M] [FiniteDimensional ℝ E] (F : ℝ → Link I M n) (hF : IsSmoothFamily F)
    {U : Set M} (hU : IsOpen U) (hFU : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, F u i t ∈ U) :
    ∃ ψ : M ≃ₜ M, (∀ i t, ψ (F 0 i t) = F 1 i t) ∧ ∀ x ∉ U, ψ x = x := by
  -- slow the family down so that it stays in `U` for all parameters
  set G : ℝ → Link I M n := fun u => F (Real.smoothTransition u) with hG
  have hGs : IsSmoothFamily G := IsSmoothFamily.comp hF Real.smoothTransition.contDiff
  have hGU : ∀ u i t, G u i t ∈ U := fun u i t =>
    hFU _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩ i t
  obtain ⟨s, hs, h1, h2, h3⟩ := IsotopyExtension.exists_velocity_section hGs hU hGU
  obtain ⟨ψ, hψ, hψU⟩ := exists_homeomorph_of_velocity_field hGs s hs h1 h2 h3
  refine ⟨ψ, fun i t => ?_, hψU⟩
  have h := hψ i t
  simpa only [hG, Real.smoothTransition.zero, Real.smoothTransition.one] using h

end Link

end Knot
