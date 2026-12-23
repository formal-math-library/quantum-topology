/-
The total space of the identity of the 3-ball.
-/
import Canon.Lemmas.Kirby.HandlebodyForm
import Canon.Lemmas.Lasagna.Decomposition.Handlebody
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.ClosedHandlebody
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.TwoEquivalence
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Cylinder

/-!
# The second homology of the product with a 3-ball

A relative 2-handlebody that is 2-equivalent to the product of the 3-ball and an interval has a
total space without second homology.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.TwoEquivalent.subsingleton_homologyTwo`
-/

open AlgebraicTopology Set Topology TopManifold MixedLemmas MixedLemmas.HalfSolvable
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Handlebody

/-- The 4-manifold of a relative 2-handlebody that is 2-equivalent to the product of the 3-ball and
an interval has **no second homology**. -/
theorem TwoEquivalent.subsingleton_homologyTwo {V : Handlebody 0 0}
    (h : V.TwoEquivalent (cylinder 0)) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) 1 X]
    {o : Manifold.Orientation (𝓡∂ 4) X} {n : ℕ}
    {T : Fin n → Circle × EuclideanHalfSpace 3 → V.region.Body} {f : V.region.Body → X}
    {k : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X} (hX : V.IsTotalSpace o T f k) :
    Subsingleton (H₂ X) := by
  obtain ⟨m, T', f', k', hX'⟩ := h.exists_isTotalSpace_iff.1 ⟨_, _, _, _, hX⟩
  have hm : IsEmpty (Fin m) := ⟨fun i => by
    obtain ⟨x, ⟨j, -⟩, -⟩ := hX'.link_eq.ge ⟨i, 1, 0, by simp, rfl⟩
    exact j.elim0⟩
  obtain ⟨Y, _, _, _, oY, L, S, g, y, hY, -, -, hg, hgi, hgr, hy, -⟩ :=
    hX'.exists_isTwoHandlebody rfl
  obtain ⟨e⟩ : Nonempty (H₂ Y ≃ₗ[ℤ] (Fin m → ℤ)) := Kirby.nonempty_homologyTwo_twoHandlebody hY
  refine (e.injective.comp (hY.bijective_push (g := ⟨g, hg.contMDiff.continuous⟩) hg hgi
    fun z hz => ?_).2.2.injective).subsingleton
  rw [ContinuousMap.coe_mk, hgr]
  rintro rfl
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint z).1 hz hy

end FurtherNotions.RelativeHandlebody.Handlebody

end
