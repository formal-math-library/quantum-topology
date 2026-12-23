import Canon.Lemmas.FloerAnalysis.MOV.Proofs.Placed
import Canon.Lemmas.Links2.Proofs.FlowIsotopy.Movable
import Canon.Lemmas.Links2.Proofs.Morse.Splitting
import Canon.Published2.MorseSplitting.MovedSide

/-!
# Sides of a three-manifold up to isotopy

A side of a closed oriented three-manifold is, in the proofs, an open set onto which flows move the
part below the middle surface of a flow with one source and one sink. The official version allows
every Morse function, and its sides are closed. On a connected manifold both are the same: the
closure of a side of the proofs is an official one, and its interior is the given side.

## Main results

* `Published2.Links.Morse.isSide_iff`: the sides of the proofs in terms of the official ones.
* `Published2.Links.Morse.isMovedLowerSide_iff`: the official sides in terms of those of the proofs.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.Morse

open FloerAnalysis.MOV MorseSplitting

/-- If flows move one set onto another, they do so by a homeomorphism. -/
theorem exists_homeomorph_of_isFlowMovable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {A B : Set M}
    (h : Canon.IsFlowMovable n A B) :
    ∃ e : M ≃ₜ M, e '' A = B ∧ ∀ C, Canon.IsFlowMovable n C (e '' C) := by
  induction h with
  | refl => exact ⟨.refl M, image_id A, fun C => (image_id C).symm ▸ .refl⟩
  | tail _ h ih =>
    obtain ⟨e, he, hC⟩ := ih
    obtain ⟨ψ, Y, hY, hψ, rfl⟩ := h
    exact ⟨e.trans (hψ.timeDiffeo 1).toHomeomorph, he ▸ image_comp (ψ 1) e A, fun C =>
      (hC C).tail ⟨ψ, Y, hY, hψ, (image_comp (ψ 1) e C).symm⟩⟩

variable {M : Canon.ClosedOrientedManifold 3}

/-- The closure of a side of the proofs is an official side, and the side is its interior. -/
theorem isMovedLowerSide_closure {U : Set M.carrier} (h : IsSide U) :
    IsMovedLowerSide (closure U) ∧ interior (closure U) = U := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨e, rfl, he⟩ := exists_homeomorph_of_isFlowMovable hN
  obtain ⟨g, hg, hs, -⟩ := N.middle.exists_isMorseFunction_isSplittingSet
  obtain ⟨h1, h2⟩ := (isSplittingSet_iff hg hg.finite_setOf_isCriticalPoint).1 hs
  rw [← e.image_closure, ← e.image_interior, h2]
  exact ⟨⟨g, _, h1, FlowIsotopy.isFlowMovable_iff.2 (he _)⟩, rfl⟩

/-- The interior of an official side of a connected manifold is a side of the proofs, and its
closure is the official side. -/
theorem isSide_interior [ConnectedSpace M.carrier] {W : Set M.carrier} (h : IsMovedLowerSide W) :
    IsSide (interior W) ∧ closure (interior W) = W := by
  obtain ⟨f, V, hV, hm⟩ := h
  obtain ⟨e, rfl, he⟩ := exists_homeomorph_of_isFlowMovable (FlowIsotopy.isFlowMovable_iff.1 hm)
  obtain ⟨X, h, hs, -⟩ := id hV
  have hf := (isPseudoGradient_iff.1 hs.isPseudoGradient).1
  obtain ⟨h1, h2⟩ := (isLowerSide_iff hf hf.finite_setOf_isCriticalPoint).1 hV
  obtain ⟨H, m, hmV, -⟩ := h1.exists_middleSurface hf
  rw [← e.image_interior, ← e.image_closure, h2]
  exact ⟨⟨⟨H, m⟩, hmV.symm.trans (he _)⟩, rfl⟩

variable [ConnectedSpace M.carrier]

/-- **The sides of the proofs are the interiors of the official ones**: an open set in a closed
connected oriented three-manifold is a side of the proofs exactly when its closure is, up to
isotopy, the lower side of a Morse function, and the set is the interior of this closure. -/
theorem isSide_iff {U : Set M.carrier} :
    IsSide U ↔ IsMovedLowerSide (closure U) ∧ interior (closure U) = U :=
  ⟨isMovedLowerSide_closure, fun h => h.2 ▸ (isSide_interior h.1).1⟩

/-- **The official sides are the closures of those of the proofs.** -/
theorem isMovedLowerSide_iff {W : Set M.carrier} :
    IsMovedLowerSide W ↔ IsSide (interior W) ∧ closure (interior W) = W :=
  ⟨isSide_interior, fun h => h.2 ▸ (isMovedLowerSide_closure h.1).1⟩

end Published2.Links.Morse
