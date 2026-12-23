/-
Steps between gluings onto a 3-manifold: the relation of the proofs and the official moves.
-/
import Canon.Lemmas.Links2.Kirby.PresentedIsotopy
import Canon.Lemmas.Links2.Proofs.Kirby.BlowDownStep

/-!
# Gluing steps are moves of surgery presentations

The proofs say with `Canon.SpatialFramedLink.IsGluingStep` that two framed links of `ℝ³`, glued onto
one oriented 3-manifold, differ by an isotopy or by a unit circle with framing `±1`.  The official
relation `Published2.KirbyMoves.IsPresentedMove` says that two surgery presentations of an oriented
3-manifold are related by an isotopy, a blow-down or a blow-up.  Every gluing step is such a move.
The official moves are more general: the links lie in the 3-sphere, the unknot may be any one, and
the exterior maps need to agree up to an isotopy of the manifold only.  But an official move that is
no isotopy is a gluing step between two isotopies.

## Main results

* `Published2.Links.Kirby.isPresentedMove_of_isGluingStep`
* `Published2.Links.Kirby.exists_isGluingStep_of_isPresentedMove`
-/

noncomputable section

open Metric
open scoped Manifold ContDiff

namespace Published2.Links.Kirby

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Gluing steps.**  A gluing step from a framed link glued onto an oriented 3-manifold is an
official move of surgery presentations. -/
theorem isPresentedMove_of_isGluingStep
    {P Q : Canon.SpatialFramedLink × (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)}
    (hP : P.1.IsGluedBy o.toOther P.2)
    (h : Canon.SpatialFramedLink.IsGluingStep o.toOther P Q) :
    KirbyMoves.IsPresentedMove o
      (Knot.IntFramedLink.ofPeriodOne P.1 (Equiv.refl _)).toSphere P.2
      (Knot.IntFramedLink.ofPeriodOne Q.1 (Equiv.refl _)).toSphere Q.2 := by
  obtain ⟨hQ, h | h | h⟩ := h
  · exact .inl (isPresentedIsotopy_of_isIsotopyStep hP hQ h)
  · exact .inr (.inl (isPresentedBlowDown_of_isUnitCircleStep hP hQ h))
  · exact .inr (.inr (isPresentedBlowDown_of_isUnitCircleStep hQ hP h))

/-- **Official moves.**  An official move of surgery presentations is an isotopy, or isotopies of
surgery presentations lead from its ends to framed links of `ℝ³` related by a gluing step. -/
theorem exists_isGluingStep_of_isPresentedMove {m n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {g g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (h : KirbyMoves.IsPresentedMove o L g L' g') :
    KirbyMoves.IsPresentedIsotopy o L g L' g' ∨
      ∃ P Q : Canon.SpatialFramedLink × (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
        KirbyMoves.IsPresentedIsotopy o L g
          (Knot.IntFramedLink.ofPeriodOne P.1 (Equiv.refl _)).toSphere P.2 ∧
        Canon.SpatialFramedLink.IsGluingStep o.toOther P Q ∧
        KirbyMoves.IsPresentedIsotopy o
          (Knot.IntFramedLink.ofPeriodOne Q.1 (Equiv.refl _)).toSphere Q.2 L' g' := by
  rcases h with h | h | h
  · exact .inl h
  · obtain ⟨A, B, ψA, ψB, hA, hAB, hB⟩ := exists_isUnitCircleStep_of_isPresentedBlowDown h
    exact .inr ⟨(A, ψA), (B, ψB), hA, ⟨(isGluedBy_iff B).2 hB.1, .inr (.inl hAB)⟩, hB⟩
  · obtain ⟨A, B, ψA, ψB, hA, hAB, hB⟩ := exists_isUnitCircleStep_of_isPresentedBlowDown h
    obtain ⟨τ, σ, hτ, G⟩ := (isGluedBy_iff A).2 hA.2.1
    have := G.compactSpace
    exact .inr ⟨(B, ψB), (A, ψA), hB.symm, ⟨⟨τ, σ, hτ, G⟩, .inr (.inr hAB)⟩, hA.symm⟩

end Published2.Links.Kirby

end
