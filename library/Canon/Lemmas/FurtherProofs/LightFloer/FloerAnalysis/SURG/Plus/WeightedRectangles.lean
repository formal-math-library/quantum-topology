/-
Lemmas of `WeightedRectangles`, with lighter imports.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleIndex
import Canon.Lemmas.FloerAnalysis.TRI.RectangleModuli
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePairs
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.SURG.Plus.WeightedSums

/-!
# Associativity of weighted sums

The lemmas of `FloerAnalysis.SURG.Plus.WeightedRectangles` that the proofs of the Floer groups use.

## Main results

* `FloerAnalysis.Weighted.RectClass'`
* `FloerAnalysis.Weighted.Rectangle'`
* `FloerAnalysis.Weighted.RectangleConfigurations'`
* `FloerAnalysis.Weighted.rectangleGlue'`
-/

open scoped Manifold ContDiff

open Function HeegaardFloer HeegaardFloer.CurveFamily Set

noncomputable section

namespace FloerAnalysis.Weighted

open Degeneration (Gen Disc exponentOf exponentOf_add)

variable {Λ : Type*} [CommRing Λ] {l : ℕ} (u : Fin l → Λ)
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  (α β γ δ : Fin d → Circle → S) (w : Fin l → S)
  (Jab Jbc Jcd Jad : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (K₁ K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The classes of rectangles between four generators. -/
abbrev RectClass' (x : Gen α β) (y : Gen β γ) (z : Gen γ δ) (v : Gen α δ) : Type _ :=
  RectangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) (torus (range ∘ δ))
    x.1 y.1 z.1 v.1

/-- The rectangles of index minus one between four generators. -/
abbrev Rectangle' (x : Gen α β) (y : Gen β γ) (z : Gen γ δ) (v : Gen α δ) : Type _ :=
  Σ R : {R : RectClass' α β γ δ x y z v // Polygon.IsRectangleClassIndex α β γ δ R (-1)},
    ↥(rectangleModuli Jr R.1)

/-- The configurations that bound the spaces of rectangles of index zero: two kinds of pairs of
rigid triangles and a disc of index one at each vertex of a rigid rectangle. -/
abbrev RectangleConfigurations' (x : Gen α β) (y : Gen β γ) (z : Gen γ δ) (v : Gen α δ) : Type _ :=
  ((((( Σ p : Gen α γ, Triangle' α β γ K₁ x y p × Triangle' α γ δ K₂ p z v) ⊕
      (Σ q : Gen β δ, Triangle' β γ δ K₃ y z q × Triangle' α β δ K₄ x q v)) ⊕
      (Σ x' : Gen α β, Disc α β Jab x x' × Rectangle' α β γ δ Jr x' y z v)) ⊕
      (Σ y' : Gen β γ, Disc β γ Jbc y y' × Rectangle' α β γ δ Jr x y' z v)) ⊕
      (Σ z' : Gen γ δ, Disc γ δ Jcd z z' × Rectangle' α β γ δ Jr x y z' v)) ⊕
    (Σ v' : Gen α δ, Rectangle' α β γ δ Jr x y z v' × Disc α δ Jad v' v)

/-- The class to which a configuration splices. -/
def rectangleGlue' {x : Gen α β} {y : Gen β γ} {z : Gen γ δ} {v : Gen α δ} :
    RectangleConfigurations' α β γ δ Jab Jbc Jcd Jad K₁ K₂ K₃ K₄ Jr x y z v →
      RectClass' α β γ δ x y z v
  | .inl (.inl (.inl (.inl (.inl t)))) => spliceFirstPair t.2.1.1.1 t.2.2.1.1
  | .inl (.inl (.inl (.inl (.inr t)))) => spliceSecondPair t.2.1.1.1 t.2.2.1.1
  | .inl (.inl (.inl (.inr t))) => spliceRectangleFirst t.2.1.1.1 t.2.2.1.1
  | .inl (.inl (.inr t)) => spliceRectangleSecond t.2.1.1.1 t.2.2.1.1
  | .inl (.inr t) => spliceRectangleThird t.2.1.1.1 t.2.2.1.1
  | .inr t => spliceRectangleLast t.2.1.1.1 t.2.2.1.1

end FloerAnalysis.Weighted
