/-
Zeros of a function along the discs of a set cut out by conditions, and their signs.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Counts
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.MovedTurns
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Residues

/-!
# Hits

Let conditions, one less than the index, cut out a set of discs.  A complex function `E` has zeros
along isolated ones of these discs only, on a given segment of the strip.  The change of the height
of such a zero, when the disc moves, is one more condition, and so the zero has a sign.  Where there
are as many conditions as the index the discs are isolated, and the path of `E` along the segment
has a number of turns about the origin.

## Main definitions

* `SeidelSmith.HasHitSign o J φ G E a u ε`, `SeidelSmith.hitSign`: the sign of a zero.
* `SeidelSmith.hitCount`: the signed number of the zeros along the discs between two points.
* `SeidelSmith.turnCount`: the turns along the isolated discs between two points, with their signs.
-/

open Set Metric HeegaardFloer FloerAnalysis SymplecticKhovanov
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The change of the imaginary part of the zero `a` of the function `E` along the disc `u`, when
the disc moves along the field `v`. -/
def hitHeight (E : X → ℂ) (u : ℝ × ℝ → X) (a : ℂ) (v : ℝ × ℝ → Fin d → ℂ) : ℝ :=
  -(derivAt (E := Fin d → ℂ) E (u (Complex.equivRealProdCLM a)) (v (Complex.equivRealProdCLM a)) /
    deriv (planeForm E u) a).im

/-- The point `s + τ i` of the strip, for the number `s` between `s₀` and `s₁` that the number `t`
of the unit interval gives. -/
def segmentPoint (s₀ s₁ τ t : ℝ) : ℂ := ⟨s₀ + t * (s₁ - s₀), τ⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}

/-- The disc `u` of a set that the conditions `G` cut out meets the zeros of `E` at the point `a`
with the sign `ε`: that of the derivatives of the conditions and of the height of the zero. -/
def HasHitSign (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    {x y : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (x : X) y)
    (G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ) (E : X → ℂ) (a : ℂ)
    (u : C(closedBall (0 : ℂ) 1, X)) (ε : ℤ) : Prop :=
  ∃ h : MeanCondition d X k, h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) G u ∧
    HasFieldSign o J φ u (fun v =>
      Fin.append (h.slope (stripForm u) v) fun _ : Fin 1 => hitHeight E (stripForm u) a v) ε

open Classical in
/-- The sign with which the disc `u` meets the zeros of `E` at `a`; zero if there is none. -/
def hitSign (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    {x y : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (x : X) y)
    (G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ) (E : X → ℂ) (a : ℂ)
    (u : C(closedBall (0 : ℂ) 1, X)) : ℤ :=
  if HasHitSign o J φ G E a u 1 then 1 else if HasHitSign o J φ G E a u (-1) then -1 else 0

/-- The signed number of the points of `I` at which the holomorphic discs from `x` to `y` in the set
`S`, which the conditions `G` cut out, meet the zeros of `E`. -/
def hitCount (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ) (S : Set C(closedBall (0 : ℂ) 1, X)) (E : X → ℂ)
    (I : Set ℂ) (x y : ↥(Tα ∩ Tβ)) : ℤ :=
  ∑ᶠ φ : WhitneyClass Tα Tβ (x : X) y,
    ∑ᶠ u ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ,
      ∑ᶠ a ∈ {a ∈ I | planeForm E (stripForm u) a = 0}, hitSign o J φ G E a u

/-- The turns about the origin of the paths that `E` makes, at the time `τ` from `s₀` to `s₁`, along
the holomorphic discs from `x` to `y` in the set `S`, with the signs of the discs, which the
conditions `G` isolate.  The ends of the paths are moved to `b` and `b'`. -/
def turnCount (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ) (S : Set C(closedBall (0 : ℂ) 1, X)) (E : X → ℂ)
    (s₀ s₁ τ : ℝ) (b b' : ℂ) (x y : ↥(Tα ∩ Tβ)) : ℤ :=
  ∑ᶠ φ : WhitneyClass Tα Tβ (x : X) y,
    ∑ᶠ u ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ,
      cutSign o J φ G u *
        turnsBetween b b' fun t => planeForm E (stripForm u) (segmentPoint s₀ s₁ τ t)

end SeidelSmith
