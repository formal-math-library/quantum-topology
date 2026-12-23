/-
Curves for some twist of a diagram.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Translate

/-!
# Curves for some twist

Near the line over the α-curves twisted curves do not see their twist.  So where only this part of
the strip matters, every curve of a sequence may have a twist of its own.

## Main definitions

* `BorderedFloer.Isotopy.IsTwistedCurve`: a simple curve for some twist of the diagram.

## Main results

* `BorderedFloer.Isotopy.IsTwistedCurve.translate`: translates.
-/

noncomputable section

namespace BorderedFloer.Isotopy

variable {k : ℕ} {Z : PointedMatchedCircle k} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X]

/-- A simple curve for some twist of the diagram. -/
def IsTwistedCurve (H : AnalyticBorderedDiagram Z) (J : H.StructureFamily) (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (Pm Pp E : Set X) (u : X → H.Surface)
    (v : X → ℂ) : Prop :=
  ∃ T c f, IsSimpleCurve (⟨H, T, c, f⟩ : TwistedDiagram Z) J x y ρs Pm Pp E u v

variable {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {v : X → ℂ}

/-- A simple curve of a twisted diagram is one for its twist. -/
theorem IsSimpleCurve.isTwistedCurve {H : TwistedDiagram Z} {J : H.StructureFamily}
    {x y : H.Generator} {u : X → H.Surface} (h : IsSimpleCurve H J x y ρs Pm Pp E u v) :
    IsTwistedCurve H.1 J x y ρs Pm Pp E u v :=
  ⟨_, _, _, h⟩

/-- The translate of a curve is one for the twist moved with it. -/
theorem IsTwistedCurve.translate {H : AnalyticBorderedDiagram Z} {J : H.StructureFamily}
    {x y : H.Generator} {u : X → H.Surface} (h : IsTwistedCurve H J x y ρs Pm Pp E u v) (r : ℝ) :
    IsTwistedCurve H J x y ρs Pm Pp E u fun q => v q + r * Complex.I := by
  obtain ⟨T, c, f, h⟩ := h
  exact (h.translate r).isTwistedCurve

end BorderedFloer.Isotopy
