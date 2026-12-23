/-
The signed count of holomorphic discs whose centre satisfies a condition of codimension two.
-/
import Canon.Lemmas.FloerApplications.Signs.SectionCoordinate
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Complex
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Velocity

/-!
# Discs with a condition on the centre

A smooth complex function on an open part of a manifold gives for almost every value a subset of
codimension two.  The holomorphic discs between two subsets whose centre lies there are isolated
where the degree falls by two, and counted with signs they form an endomorphism of the Floer
complex, the dot.

## Main definitions

* `SeidelSmith.PointCondition d X`: the condition.
* `SeidelSmith.PointCondition.members`: the discs of a class whose centre satisfies it.
* `SeidelSmith.PointCondition.IsRegularAt`, `SeidelSmith.PointCondition.IsRegularValue`: the
  condition is cut out transversally, at a disc and at all discs.
* `SeidelSmith.PointCondition.dotSign`, `SeidelSmith.PointCondition.dot`: signs and the dot.
-/

open Set HeegaardFloer FloerAnalysis
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeidelSmith

/-- A condition of codimension two on the points of `X`: a smooth complex function on an open
part. -/
structure PointCondition (d : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] where
  /-- The open part. -/
  source : Set X
  /-- The function. -/
  toFun : X → ℂ
  isOpen_source : IsOpen source
  contMDiffOn : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ toFun source

namespace PointCondition

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  (h : PointCondition d X)

/-- The points where the function has the value `c`. -/
def fibre (c : ℂ) : Set X :=
  {x ∈ h.source | h.toFun x = c}

/-- The derivative of the function, in the coordinates of the preferred chart at the point. -/
def form (x : X) : (Fin d → ℂ) →L[ℝ] ℂ :=
  mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) h.toFun x

/-- The centre of the strip. -/
def centre : ℝ × ℝ := (1 / 2, 0)

/-- The border of the two equations that the condition gives at the point `q` of the strip, for the
frame of `r`. -/
def border (r : StripRep d X) (q : ℝ × ℝ) : StripBorder d :=
  ⟨0, 2, Fin.elim0, fun ξ => ![(h.form (r.map q) (r.frame q (ξ q))).re,
    (h.form (r.map q) (r.frame q (ξ q))).im], 0⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The holomorphic discs of a class at whose centre the function has the value `c`. -/
def members (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) {Tα Tβ : Set X} (c : ℂ) {x y : X}
    (φ : WhitneyClass Tα Tβ x y) : Set C(Metric.closedBall (0 : ℂ) 1, X) :=
  {u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ | stripForm u centre ∈ h.fibre c}

/-- The condition is cut out transversally at the disc `u` from `x` to `y`: in every chart family
in which the disc is a section the linearised equation together with the derivative of the function
at the centre is onto. -/
def IsRegularAt (p : ℝ≥0∞) [Fact (1 ≤ p)] (Tα Tβ : Set X)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (x y : X) (u : C(Metric.closedBall (0 : ℂ) 1, X)) :
    Prop :=
  ∀ Φ Ψ V W ρ R, IsDiscChart Tα Tβ x y Φ Ψ V W ρ R → ∀ ξ : StripSections d p, IsSectionOf Φ ρ ξ u →
    Function.Surjective fun v => (TR.linearisation Φ J ξ v, h.form (stripForm u centre)
      (GLUB.fibreDeriv Φ (centre, CR.rep ξ centre) (CR.rep v centre)))

/-- The value `c` is regular: at every disc between common points that satisfies the condition, the
condition is cut out transversally. -/
def IsRegularValue (p : ℝ≥0∞) [Fact (1 ≤ p)] (Tα Tβ : Set X)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (c : ℂ) : Prop :=
  ∀ x y u, IsDiscBetween Tα Tβ J x y u → stripForm u centre ∈ h.fibre c →
    h.IsRegularAt p Tα Tβ J x y u

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}

/-- The disc `u` of the class `φ` has the sign `ε` as a disc with the condition: `ε` is the sign of
the framing of its linearised equation by the two equations of the condition. -/
def HasDotSign (o : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (φ : WhitneyClass Tα Tβ (x : X) y)
    (u : C(Metric.closedBall (0 : ℂ) 1, X)) (ε : ℤ) : Prop :=
  J ∈ 𝒥 ∧ ∃ r : StripRep d X, r.IsSmoothlyOver φ ∧
    (∀ p ∈ HeegaardFloer.strip, r.map p = stripForm u p) ∧ r.IsLinearization J ∧
    (h.border r centre).IsFraming (r.operator J) (stripSections d) (stripTargets d)
      (stripForms d) ∧ o.sign φ J r (h.border r centre) = ε

open Classical in
/-- The sign of a disc with the condition; zero if it has none. -/
def dotSign (o : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (φ : WhitneyClass Tα Tβ (x : X) y)
    (u : C(Metric.closedBall (0 : ℂ) 1, X)) : ℤ :=
  if h.HasDotSign o J φ u 1 then 1 else if h.HasDotSign o J φ u (-1) then -1 else 0

/-- The signed number of discs from `x` to `y` with the condition. -/
def dotCount (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (c : ℂ)
    (x y : ↥(Tα ∩ Tβ)) : ℤ :=
  ∑ᶠ φ : WhitneyClass Tα Tβ (x : X) y, ∑ᶠ u ∈ h.members J c φ, h.dotSign o J φ u

/-- The dot: a common point `y` goes to the sum of the common points `x` weighted by the signed
number of discs from `x` to `y` with the condition. -/
def dot (R : Type*) [CommRing R] (o : CoherentOrientation 𝒥 Tα Tβ)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (c : ℂ) :
    (↥(Tα ∩ Tβ) →₀ R) →ₗ[R] (↥(Tα ∩ Tβ) →₀ R) :=
  Finsupp.linearCombination R fun y => ∑ᶠ x : ↥(Tα ∩ Tβ),
    Finsupp.single x (h.dotCount o J c x y : R)

end PointCondition

end SeidelSmith
