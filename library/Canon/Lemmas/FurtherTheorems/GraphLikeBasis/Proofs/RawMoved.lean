/-
Moved tangles have one class.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.IsotopicTangles
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.PointOperator
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.ThroughTangle

/-!
# The classes of moved tangles

Two tangles of a filling, one of which is moved to the other inside the filling, have the same class
before the turnbacks are divided out.

## Main results

* `FurtherTheorems.GraphLikeBasis.rawMk_eq_of_isMoved`.
-/

open scoped Manifold ContDiff
open BordismB Set WRT FurtherNotions.PointAction

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {S E : ExtendedSurface} [IsEmpty E.surface.carrier] {P : BandedPoints S}
  {H : ExtendedBordismB E S} {p : ℕ} {A : ℂˣ} {T T' : Set H.toBordismB.carrier}

/-- **Moved tangles have one class.** -/
theorem rawMk_eq_of_isMoved (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hT : P.IsTangle H.toBordismB.outCollar T) (hT' : P.IsTangle H.toBordismB.outCollar T')
    (hm : IsMoved H.toBordismB.orientation {x | (𝓡∂ (2 + 1)).IsInteriorPoint x} T T') :
    rawMk p A (P := P) ⟨⟨E, inferInstance⟩, H, T, hT⟩ =
      rawMk p A ⟨⟨E, inferInstance⟩, H, T', hT'⟩ := by
  obtain ⟨K, Θ, hK, hKO, hΘo, hΘ, rfl⟩ := hm
  have hb : ∀ y, H.toBordismB.outCollar (Manifold.halfLineMk 0, y) ∉ K := fun y hy =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hKO hy)
      ((H.toBordismB.isCollarMap_outCollar.mem_boundary_iff _).2 (by simp))
  obtain ⟨δ, hδ, hout⟩ :=
    FurtherNotions.ColouredCylinder.exists_outCollar_notMem H.toBordismB hK.isClosed hb
  refine rawMk_eq hp hA fun t => ?_
  have := t.1.2
  obtain ⟨z, hz⟩ := exists_isGluedValue hp hA (⟨⟨E, inferInstance⟩, H, T, hT⟩ : PointFilling P)
    t.2.1 t.2.2.2
  exact (PointFilling.testValue_eq hp hA hz).trans (PointFilling.testValue_eq hp hA
    (hz.of_diffeomorph Θ hΘo ⟨δ, hδ, fun q hq => hΘ _ (hout q hq)⟩ rfl rfl)).symm

end FurtherTheorems.GraphLikeBasis
