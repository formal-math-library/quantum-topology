/-
The curve algebra of a punctured surface maps onto the classical limit.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.PlaneAlgebra
import Canon.Lemmas.Surface.TypeCompact
import Canon.Skein.RogerYang.ClassicalLimit.Proofs.PlaneCurves

/-!
# The curve algebra and the classical limit of a punctured surface

The curve algebra of Moon and Wong maps onto the classical limit of the skein algebra of arcs and
links.  By their first proposition the isotopy classes of reduced multicurves are a basis of the
curve algebra, and by `Checks.RogerYang.exists_basis_reducedClass` they are one of the classical
limit.

## Main result

* `Skein.RogerYang.ClassicalLimit.exists_multicurveAlgebra_surjective`: the map.
-/

open scoped Manifold ContDiff
open Set Skein.RogerYang FurtherTheory.RogerYang

noncomputable section

universe u

namespace Skein.RogerYang.ClassicalLimit

/-- **The curve algebra of Moon and Wong maps onto the classical limit**: loops and arcs on the
surface, modulo the four relations for curves, go to the classes of the links over them. -/
theorem exists_multicurveAlgebra_surjective {Sbar : Type u} [TopologicalSpace Sbar]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
    (o : Manifold.Orientation (𝓡 2) Sbar) {U : TopologicalSpace.Opens Sbar} {g n : ℕ}
    (hU : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n) {R : Type*} [CommRing R] (w : ↥(range (Subtype.val : U → Sbar))ᶜ → Rˣ) :
    ∃ F : MulticurveAlgebra o R w →ₐ[R] ClassicalLimit o R w, Function.Surjective F ∧
      ∀ γ, F (MulticurveAlgebra.mk o R w γ) = ClassicalLimit.mk o R w γ.link := by
  have : CompactSpace Sbar := hU.1.compactSpace
  obtain ⟨F, hF, -⟩ := (forgetsHeights_of_isPuncturedSurface o hU hn hgn w).existsUnique_algHom
  refine ⟨F, fun x => ?_, hF⟩
  have hle : Submodule.span R (range fun γ : Multicurve (range (Subtype.val : U → Sbar))ᶜ =>
      ClassicalLimit.mk o R w γ.link) ≤ F.range.toSubmodule :=
    Submodule.span_le.2 (range_subset_iff.2 fun γ => ⟨_, hF γ⟩)
  rw [span_multicurve_of_isPuncturedSurface o hU hn hgn w] at hle
  exact hle Submodule.mem_top

end Skein.RogerYang.ClassicalLimit
