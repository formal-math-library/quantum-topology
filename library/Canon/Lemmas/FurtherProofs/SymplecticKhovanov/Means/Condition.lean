/-
Conditions on a map of the strip that are means over a compact part of the interior.
-/
import Canon.Lemmas.FloerApplications.Signs.SectionCoordinate
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Velocity

/-!
# Holomorphic discs with conditions on a mean

A submersion on an open part of a manifold turns a map of the strip into a map to a real vector
space; the mean of linear forms in its values over a compact part of the interior of the strip gives
finitely many real conditions on the map.  Coefficients of the Laurent expansion of a holomorphic
function along a disc are of this kind.

## Main definitions

* `SeidelSmith.MeanCondition d X k`: `k` real conditions of this kind.
* `SeidelSmith.MeanCondition.value`, `SeidelSmith.MeanCondition.slope`: the mean, and its derivative
  along a field on the map.
* `SeidelSmith.MeanCondition.IsRegularAt`: the conditions are cut out transversally at a disc.
-/

open Set MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeidelSmith

/-- `k` real conditions on the maps of the strip to `X`: the mean, over a compact part of the
interior of the strip, of linear forms in the values of a submersion of an open part of `X`. -/
structure MeanCondition (d : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    (k : ℕ) where
  /-- The number of coordinates of the submersion. -/
  card : ℕ
  /-- The part of the strip. -/
  support : Set (ℝ × ℝ)
  /-- The measure on it. -/
  weight : Measure (ℝ × ℝ)
  /-- The points of the strip and of `X` where the submersion is defined. -/
  source : Set ((ℝ × ℝ) × X)
  /-- The submersion; it may depend on the point of the strip. -/
  toFun : (ℝ × ℝ) × X → Fin card → ℝ
  /-- The linear forms. -/
  coeff : ℝ × ℝ → (Fin card → ℝ) →L[ℝ] (Fin k → ℝ)
  isCompact_support : IsCompact support
  support_subset : support ⊆ Ioo 0 1 ×ˢ univ
  weight_univ_lt_top : weight univ < ⊤
  weight_compl_support : weight supportᶜ = 0
  isOpen_source : IsOpen source
  contMDiffOn_toFun : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin card → ℝ) ∞ toFun
    source
  surjective_mfderiv : ∀ p ∈ source, Function.Surjective
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin card → ℝ) (fun x => toFun (p.1, x)) p.2)
  continuous_coeff : Continuous coeff

namespace MeanCondition

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  (h : MeanCondition d X k)

/-- The conditions are defined at a map of the strip. -/
def IsDefinedAt (u : ℝ × ℝ → X) : Prop :=
  ∀ q ∈ h.support, (q, u q) ∈ h.source

/-- The mean at a map of the strip. -/
def value (u : ℝ × ℝ → X) : Fin k → ℝ :=
  ∫ q, h.coeff q (h.toFun (q, u q)) ∂h.weight

/-- The derivative of the submersion at a point of the strip, in the coordinates of the preferred
chart at the point of `X`. -/
def form (q : ℝ × ℝ) (x : X) : (Fin d → ℂ) →L[ℝ] (Fin h.card → ℝ) :=
  mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin h.card → ℝ) (fun x => h.toFun (q, x)) x

/-- The derivative of the mean at a map of the strip along the field `w`, which is given in the
coordinates of the preferred charts. -/
def slope (u : ℝ × ℝ → X) (w : ℝ × ℝ → Fin d → ℂ) : Fin k → ℝ :=
  ∫ q, h.coeff q (h.form q (u q) (w q)) ∂h.weight

/-- The conditions are cut out transversally at the disc `u` from `x` to `y`: in every chart family
in which the disc is a section the linearised equation together with the derivative of the mean is
onto. -/
def IsRegularAt [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (p : ℝ≥0∞) [Fact (1 ≤ p)] (Tα Tβ : Set X)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (x y : X) (u : C(Metric.closedBall (0 : ℂ) 1, X)) :
    Prop :=
  ∀ Φ Ψ V W ρ R, IsDiscChart Tα Tβ x y Φ Ψ V W ρ R → ∀ ξ : StripSections d p, IsSectionOf Φ ρ ξ u →
    Function.Surjective fun v => (TR.linearisation Φ J ξ v, h.slope (stripForm u)
      fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q))

end MeanCondition

end SeidelSmith
