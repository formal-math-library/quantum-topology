import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Duals.Injective
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Duals.Lifts
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Duals.Pairing
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Duals.Snake
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Duals.Staircase
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Duals.Zigzag

/-!
# Edges with a left adjoint are dualizable

Let `W` be a diagram of pinned planes over Segal's category whose objects have inverses for the
tensor product. An edge of `W⟨1⟩` that is a right adjoint for the composition has a dual for the
tensor product of edges: the unit and the counit of the adjunction are read on the fold of a
staircase of the edge.

## Main results

* `FurtherProofs.RelativeLoops.exists_exactPairing`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace FurtherProofs.RelativeLoops

open HigherCat HigherCat.Bridge HigherCat.SegalDiagram FusionFieldTheory.SegalSnake

variable {W : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})}
  (hW : ∀ m, IsPinned (W.obj m)) (hP : ∀ l, SegalDiagram (simplexDiagram hW l))
  (hinv : ∀ a : gammaLevel (simplexDiagram hW 0) 1, HasInverse (hP 0) a)

include hinv in
/-- **An edge with a left adjoint is dualizable.** -/
theorem exists_exactPairing {f l : levelPoint (W.obj (1 : ℕ)) 1}
    (h : AdmitsAdjoints.IsAdjointPair (W.obj (1 : ℕ)) l f) :
    letI := (hP 1).monoidalCategory
    ∃ Y : gammaLevel (simplexDiagram hW 1) 1,
      Nonempty (ExactPairing Y (⟨f⟩ : gammaLevel (simplexDiagram hW 1) 1)) := by
  let := (hP 1).monoidalCategory
  obtain ⟨h₁, h₂⟩ := nonempty_iso_of_isAdjointPair (hW (1 : ℕ)) h
  obtain ⟨y, Z, hZ, hy, i₀, i₁, i₂⟩ := exists_isStaircase hW hP hinv f l h₁ h₂
  obtain ⟨η, ε, hs⟩ := exists_isSnake (hW (1 : ℕ)) h i₀ i₁ i₂
  obtain ⟨ε', hε, iε⟩ := exists_lift_counit hW hP hinv hZ ε
  obtain ⟨η', hη, iη⟩ := exists_lift_unit hW hP hinv hZ η
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨υ⟩⟩ := exists_components hW hP hZ hy
  have hsrc : edgeOf _ (mapPoint (W.map (SegalGamma.segalMorphism 2 0))
      (mapPoint (W.map foldHeadMap) Z)) 0 2 =
        mapPoint (W.map gammaFold) (edgeOf _ (mapPoint (W.map headPairMap) Z) 0 2) := by
    rw [mapPoint_mapPoint (c := SegalGamma.ofFun ![1, 1, 0]) (SegalGamma.hom_ext (by decide))]
    exact edgeOf_mapPoint (SegalGamma.hom_ext (by decide)) Z 0 2
  obtain ⟨ε₀, h₀⟩ := HoPoint.exists_arrow_eq (HoPoint.arrow ((hW (2 : ℕ)).mapEdge (hW (1 : ℕ))
    (W.map (SegalGamma.segalMorphism 2 0)) ε'))
    (p := (gammaPr (simplexDiagram hW 1) gammaFold).obj (headEdge hW Z)) (q := headVertex hW Z)
    hsrc rfl
  obtain ⟨c, hc⟩ := exists_isIso_snake hW hP hZ hs hε iε a b υ ε₀ h₀ hy hη iη
  exact ⟨⟨y⟩, nonempty_exactPairing_of_injective _ c hc
    (injective_whiskerLeft_comp hW hP hinv hZ hs hε a b υ ε₀ h₀)⟩

end FurtherProofs.RelativeLoops
