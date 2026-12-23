/-
The signed differential with twisted coefficients on the torsion parts of a pointed diagram.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Laws
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Part
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Twisted
import Canon.Lemmas.FloerTheory.TwistedInfinity.Laurent
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Representatives

/-!
# Signed differentials with twisted coefficients

Given points `q` off the circles, elements `u` of a commutative ring and a coherent system of
orientations, a disc of index one counts with its sign times `∏ u_i ^ n_i`, with `n_i` its
multiplicity at `q_i`.  At `u = 0` the discs of multiplicity zero at the points remain, as in the
hat complex; with one variable for each periodic domain the coefficients are totally twisted.

## Main definitions

* `FloerTheory.TwistedInfinity.signedTwistedMatrix`: the matrix on a set of generators.
* `FloerTheory.TwistedInfinity.TamedSystem D`: the systems of orientations for all tamed paths.
* `FloerTheory.TwistedInfinity.HasLinesAt D q u J`: the homology is `ℤ` on each torsion part.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration FloerTheory.TorsionNonvanishing
open FloerTheory.AbsoluteGrading (IsTorsionAt)
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.Weighted (weight)

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {R : Type*} [CommRing R] {l : ℕ}

section Matrix

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β : Fin d → Circle → S}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}

/-- The matrix of the signed twisted differential on a set of generators, rows for the targets: the
entry `(y, x)` is the sum over the discs of index one from `x` to `y` of the sign times the weight
`∏ u_i ^ n_i`, with `n_i` the multiplicity at `q_i`. -/
def signedTwistedMatrix (os : CoherentOrientation 𝒥 (torus (range ∘ α)) (torus (range ∘ β)))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (q : Fin l → S)
    (u : Fin l → R) (G : Set (Gen α β)) : Matrix G G R :=
  Matrix.of fun y x => ∑ᶠ t : Disc α β J x.1 y.1,
    ((os.diskSign (x := x.1) (y := y.1) J t.1.1 t.2.1 : ℤ) : R) * weight u (exponent α β q t.1.1)

end Matrix

/-- The coherent systems of orientations of the discs of a pointed diagram, for all tamed paths. -/
abbrev TamedSystem (D : PointedDiagram) :=
  CoherentOrientation
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
      IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}
    (torus (range ∘ D.lower)) (torus (range ∘ D.upper))

variable (D : PointedDiagram)

/-- At the path `J` every torsion part has one line, for every system of orientations: the homology
of the signed differential twisted by `u` at the points `q` is `ℤ`. -/
def HasLinesAt (q : Fin l → D.Surface) (u : Fin l → R)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) : Prop :=
  ∀ (os : TamedSystem D) (x : D.Generator), IsTorsionAt D x → ∀ [Fintype (part D x)],
    ∃ χ : R →+* ℤ, HasOneLine χ (signedTwistedMatrix os J q u (part D x))

end FloerTheory.TwistedInfinity

end
