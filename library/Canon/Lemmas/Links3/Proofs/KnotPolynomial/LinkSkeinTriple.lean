import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Diagram.EuclideanLinkSkein
import Canon.Lemmas.Links3.Proofs.Diagram.SkeinTriple
import Canon.Other.Proofs.KnotPolynomial.Skein
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar

/-!
# Skein triples of links of 3-space

`Canon.Link.IsSkeinTriple` and the official `Diagram.IsEuclideanLinkSkeinTriple` both ask for
diagrams of three oriented links that differ at one crossing; the links have period one in the first
notion and period `2π` in the second.  The change of parameter carries one to the other.
-/

noncomputable section

namespace Published3.Links.SkeinTriple

open Diagram Diagram.PD
open scoped Manifold

variable {n n' m : ℕ} {Lp : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {Lm : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'}
  {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- The forms of period one of three links of `ℝ³` are a skein triple exactly when the links have
official diagrams that form a skein triple. -/
theorem isSkeinTriple_toPeriodOne_iff_exists :
    Canon.Link.IsSkeinTriple Lp.toPeriodOne Lm.toPeriodOne L₀.toPeriodOne ↔
      ∃ Dp Dm D₀ : Σ D : PD, D.Orientation, PD.IsSkeinTriple Dp Dm D₀ ∧
        Dp.1.IsDiagramOf Dp.2 Lp ∧ Dm.1.IsDiagramOf Dm.2 Lm ∧ D₀.1.IsDiagramOf D₀.2 L₀ := by
  constructor
  · rintro ⟨Dp, Dm, D₀, h, hp, hm, h₀⟩
    have hpl := Canon.LinkDiagram.Represents.isPlanar hp
    obtain ⟨Y, Z, hT, hY, hZ⟩ := (isSkeinTriple_iff hpl).1 h
    rw [← toLinkDiagram_ofUnoriented Dp hpl] at hp
    exact ⟨_, Y, Z, hT, isDiagramOf_iff_represents.2 hp,
      isDiagramOf_iff_represents.2 (hm.of_isIso hY), isDiagramOf_iff_represents.2 (h₀.of_isIso hZ)⟩
  · rintro ⟨X, Y, Z, hT, hX, hY, hZ⟩
    exact ⟨_, _, _, isSkeinTriple_toLinkDiagram hT, isDiagramOf_iff_represents.1 hX,
      isDiagramOf_iff_represents.1 hY, isDiagramOf_iff_represents.1 hZ⟩

/-- **Skein triples of links agree**: three links of `ℝ³` form an official skein triple exactly when
their forms of period one form a skein triple. -/
theorem isSkeinTriple_toPeriodOne_iff {Lm : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    Canon.Link.IsSkeinTriple Lp.toPeriodOne Lm.toPeriodOne L₀.toPeriodOne ↔
      IsEuclideanLinkSkeinTriple Lp Lm L₀ :=
  isSkeinTriple_toPeriodOne_iff_exists

end Published3.Links.SkeinTriple
