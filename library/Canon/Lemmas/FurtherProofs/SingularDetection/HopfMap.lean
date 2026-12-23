/-
Maps to pairs of complex numbers that describe a link with a marked curve.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Glued
import Canon.Lemmas.Lasagna.SphereSquare.Coordinates
import Canon.Lemmas.FurtherProofs.SingularDetection.TwistedLinks

/-!
# Hopf maps

The singular bundle of a link with a marked curve is the pullback of the one of the Hopf link with
its arc by a map to the pairs of complex numbers other than `0`: one of the two numbers vanishes on
the link, and both are real and not negative on the curve.

## Main definitions

* `FarTopology.Excision.TwistedLink.IsHopfMap`: maps that describe a link with a marked curve.
* `FarTopology.Excision.hopfCollar`: the collar of a torus in the 3-sphere.
* `FarTopology.Excision.closureCollar`, `FarTopology.Excision.closureCurve`: the collar of a torus
  in the closure of a knot and a curve that crosses it once.
-/

open scoped Manifold ContDiff ComplexOrder
open Set Metric GaugeAnalysis.KnotClosure

noncomputable section

namespace FarTopology.Excision

/-- The map `ψ` describes the link and the marked curve of `X`: they are the preimages of the two
circles on which one of the numbers is `0` and of the arc on which both are real and not negative,
transversely. -/
structure TwistedLink.IsHopfMap (X : TwistedLink) (ψ : X.Y → ℂ × ℂ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ ψ
  ne_zero (y : X.Y) : ψ y ≠ 0
  mem_link_iff (y : X.Y) : y ∈ X.link ↔ (ψ y).1 = 0 ∨ (ψ y).2 = 0
  mem_curve_iff (y : X.Y) : y ∈ X.curve ↔ 0 ≤ (ψ y).1 ∧ 0 ≤ (ψ y).2
  surjective_fst (y : X.Y) : (ψ y).1 = 0 →
    Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun z => (ψ z).1) y)
  surjective_snd (y : X.Y) : (ψ y).2 = 0 →
    Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun z => (ψ z).2) y)
  surjective_im (y : X.Y) : y ∈ X.curve → y ∉ X.link →
    Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => ((ψ z).1.im, (ψ z).2.im)) y)

/-- The collar of a torus between the two great circles of the Hopf link. -/
def hopfCollar (k : ℝ → ℝ) (q : TorusLine) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Lasagna.SphereSquare.unitPoint (q.1.2, Real.exp (k q.2) * q.1.1)

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)

open Classical in
/-- The point of the closure of a knot with the given coordinates in the 3-torus, if this point of
the torus is not taken out. -/
def closurePoint (p a b : Circle) : Closed T :=
  (gluing T).inr (if h : torusPoint p a b ∈ piece then ⟨_, h⟩ else basePiece)

/-- The collar of the torus in the closure of a knot on which the third coordinate is `-1`. -/
def closureCollar (k : ℝ → ℝ) (q : TorusLine) : Closed T :=
  closurePoint T q.1.1 (-q.1.2) (-Circle.exp (Real.pi * k q.2))

/-- A closed curve that crosses this torus once. -/
def closureCurve : Set (Closed T) := range (closurePoint T 1 (-1))

end FarTopology.Excision
