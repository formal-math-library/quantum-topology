/-
Existence of the Weil–Petersson form.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.FormUnique
import Canon.Lemmas.FurtherNotions.WeilPetersson.LengthTwist

/-!
# Existence of the Weil–Petersson form

On a surface with punctures every tangent vector of the Teichmüller space has a dual quadratic
differential.  So the Weil–Petersson form has exactly one pullback along every map into the
Teichmüller space that makes the lengths of closed curves differentiable.

## Main result

* `FurtherNotions.WeilPetersson.existsUnique_isForm`
-/

open Topology

namespace FurtherNotions.WeilPetersson

open Teichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {j : S → Sbar} {g n : ℕ}
  {F K : Type*} [Fintype F] [Fintype K] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The Weil–Petersson form exists and is unique** on a surface with punctures: it has exactly one
pullback along every map that makes the lengths of closed curves differentiable. -/
theorem existsUnique_isForm (hS : Surface.IsPuncturedSurface j g n)
    (T : Surface.IdealTriangulation S F K) {X : V → FiniteAreaSpace S} {y : V}
    (hX : ∀ c, DifferentiableAt ℝ (fun u => FiniteAreaSpace.lengthFunction c (X u)) y) :
    ∃! ω, IsForm (FurtherTheory.positiveCharts T) X y ω := by
  obtain ⟨p, hp, ψ, hpX, hop, hψ, -⟩ := exists_dual_sideForm hS T
    (differentiableAt_signedLength hS T hX).hasFDerivAt
    (.of_forall fun u => ⟨(⟨X u, fun _ => ⟨1, one_pos⟩⟩ : DecoratedSpace j), rfl, fun _ => rfl⟩)
  exact ⟨_, ⟨FurtherTheory.isOrientedAtlas_positiveCharts hS T, p, hp, ψ, hpX, hop, hψ,
    fun _ _ => rfl⟩, fun ω h => h.unique hS ⟨FurtherTheory.isOrientedAtlas_positiveCharts hS T, p,
      hp, ψ, hpX, hop, hψ, fun _ _ => rfl⟩⟩

end FurtherNotions.WeilPetersson
