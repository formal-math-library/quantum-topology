/-
The discs over the bigon with one pole, and their signed number.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Blocks
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Condition
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Counts
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Neck
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Residues

/-!
# Sections with one pole

Two real conditions cut out the discs with one pole whose residue is real and at which a second
function `g`, the place, has a given imaginary part.  In the product with a pair of planes the place
is the coordinate of the strip on the bigon of the second plane, and a third condition distinguishes
the discs over the bigon itself from those over its translates.  As a pole adds two to the index,
the discs over the bigon between points of one degree are isolated, and their signed numbers are a
map of degree zero.

## Main definitions

* `SeidelSmith.poleConditions O f g τ`: the two conditions.
* `SeidelSmith.poleDiscs O f g τ P`: the discs, with the place and the residue in a set `P`.
* `SeidelSmith.bigonTime u`: the time by which the part of `u` in the second plane is translated.
* `SeidelSmith.sectionConditions O f τ`, `SeidelSmith.poleSections O f τ P`: the conditions and the
  discs over the bigon itself.
* `SeidelSmith.poleMap`: the signed numbers of the discs over the bigon.
-/

open Set Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {X : Type*} [TopologicalSpace X]

/-- The two conditions on a disc with one pole: its residue is real, and the imaginary part of the
function `g` at the pole is `τ`. -/
def poleConditions (O : Set X) (f g : X → ℂ) (τ : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) :
    Fin 2 → ℝ :=
  ![(residueAlong O f 1 (stripForm u)).im,
    (residueAlong O f (fun x => g x - τ * Complex.I) (stripForm u)).im]

/-- The discs with one pole, with a real residue `r` there and the value `s + i τ` of the function
`g`, for a pair of numbers `s` and `r` of the set `P`. -/
def poleDiscs (O : Set X) (f g : X → ℂ) (τ : ℝ) (P : Set (ℝ × ℝ)) :
    Set C(closedBall (0 : ℂ) 1, X) :=
  {u | ∃ (a : ℂ) (s r : ℝ), (s, r) ∈ P ∧ HasResidue O f (stripForm u) a r ∧
    g (stripForm u (Complex.equivRealProdCLM a)) = s + τ * Complex.I}

/-- The coordinate of the strip on the bigon of the second plane. -/
def bigonPlace (p : X × PlanePair) : ℂ := bigonCoordinate p.2.2

/-- The time by which the part of the disc `u` in the second plane, a translate of the bigon, is
moved. -/
def bigonTime (u : C(closedBall (0 : ℂ) 1, X × PlanePair)) : ℝ :=
  (bigonPlace (stripForm u PointCondition.centre)).im

/-- The three conditions on a disc over the bigon of the second plane with one pole: those on the
residue and on the time of the pole, and the time of the disc. -/
def sectionConditions (O : Set X) (f : X → ℂ) (τ : ℝ) (u : C(closedBall (0 : ℂ) 1, X × PlanePair)) :
    Fin (2 + 1) → ℝ :=
  Fin.append (poleConditions (Prod.fst ⁻¹' O) (f ∘ Prod.fst) bigonPlace τ u) ![bigonTime u]

/-- The discs over the bigon of the second plane with one pole, at the time `τ`, for the places and
residues in `P`. -/
def poleSections (O : Set X) (f : X → ℂ) (τ : ℝ) (P : Set (ℝ × ℝ)) :
    Set C(closedBall (0 : ℂ) 1, X × PlanePair) :=
  poleDiscs (Prod.fst ⁻¹' O) (f ∘ Prod.fst) bigonPlace τ P ∩ {u | bigonTime u = 0}

variable {d : ℕ} [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {F : ℝ → X → X}
  {L₀ L₁ : Set X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair))}

/-- The signed numbers of the discs over the bigon in the second plane with one pole, at the time
`τ` of the bigon: the linear map goes from the common points at the end of the motion to those at
the start. -/
def poleMap (R : Type*) [CommRing R] (o : CoherentOrientation 𝒥 (restingSet L₀) (movingSet F L₁))
    (A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)) (O : Set X) (f : X → ℂ)
    (τ : ℝ) (P : Set (ℝ × ℝ)) : (↥(L₀ ∩ F 0 '' L₁) →₀ R) →ₗ[R] (↥(L₀ ∩ F 1 '' L₁) →₀ R) :=
  countMap fun x y => (cutCount o A (sectionConditions O f τ) (poleSections O f τ P)
    (cornersEquiv F L₀ L₁ (.inr (.inl x))) (cornersEquiv F L₀ L₁ (.inr (.inr y))) : R)

end SeidelSmith
