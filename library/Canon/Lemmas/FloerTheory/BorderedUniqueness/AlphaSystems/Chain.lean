/-
Chains of moves of α-curves on the surface of one bordered diagram.
-/
import Canon.Lemmas.Covering.LocalCocycleTransport
import Canon.Lemmas.FloerTheory.BorderedMoves.Curves
import Canon.Lemmas.Sutured.Slides.Capping

/-!
# Systems of α-curves and their moves

A system is a family of α-curves of some radius on the surface of a bordered diagram.  It moves by
isotopies fixing a neighbourhood of the puncture, which may be preceded by turns supported as
near to the puncture as wished, by handleslides of circles off the arcs and by slides of an arc
over a circle.  Two systems have the same lower body when their circles kill one another off the
puncture and every local cocycle that the circles kill has one value along the arcs with the same
ends.

## Main definitions

* `FloerTheory.BorderedUniqueness.AlphaSystem`: systems of α-curves.
* `FloerTheory.BorderedUniqueness.AlphaStep`, `FloerTheory.BorderedUniqueness.AlphaJoined`: the moves.
* `FloerTheory.BorderedUniqueness.HaveSameLower`: systems with the same lower body.
* `FloerTheory.BorderedUniqueness.HasCappedIsotopies`: the arcs of two systems with the same
  circles and the same lower body are isotopic in the capped surface.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter BorderedFloer FloerAnalysis FloerTheory.BorderedMoves IsLocalCocycle

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- A family of α-curves of some radius on the surface of `H`. -/
def AlphaSystem (H : AnalyticBorderedDiagram Z) : Type :=
  Σ r : Ioc (0 : ℝ) 1, AlphaCurves H r

variable {H : AnalyticBorderedDiagram Z}

/-- The system of a family of α-curves. -/
def AlphaSystem.mk' {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (A : AlphaCurves H r) : AlphaSystem H :=
  ⟨⟨r, hr⟩, A⟩

/-- A turn near the puncture: a diffeomorphism which preserves orientation, is the identity near
the puncture and moves only points of `V`. -/
def IsTurnIn (V : Set H.Surface) (τ : H.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ H.Surface) : Prop :=
  IsOrientationPreservingOn τ univ ∧ (∀ᶠ x in 𝓝 H.puncture, τ x = x) ∧ ∀ x ∉ V, τ x = x

/-- However small a neighbourhood of the puncture is given, a turn in it and then an isotopy
fixing some neighbourhood of the puncture carry the one system to the other. -/
def IsTurnIsotopic (A A' : AlphaSystem H) : Prop :=
  ∀ V ∈ 𝓝 H.puncture, ∃ τ, IsTurnIn V τ ∧
    ∃ N ∈ 𝓝 H.puncture, ∃ Ψ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) N,
      (∀ i, Ψ.map 1 '' (τ '' range (A.2.arc i)) = range (A'.2.arc i)) ∧
      ∃ σ : Fin H.alphaCount ≃ Fin H.alphaCount,
        ∀ i, Ψ.map 1 '' (τ '' range (A.2.alpha i)) = range (A'.2.alpha (σ i))

/-- One circle slides over another one, off the arcs, which stay. -/
def IsCircleSlide (A A' : AlphaSystem H) : Prop :=
  (∀ i, range (A.2.arc i) = range (A'.2.arc i)) ∧
    IsSmoothHandleslide ({H.puncture} ∪ ⋃ i, range (A'.2.arc i)) A.2.alpha A'.2.alpha

/-- One arc slides over a circle. -/
def IsArcOverCircle (A A' : AlphaSystem H) : Prop :=
  (∃ σ : Fin H.alphaCount ≃ Fin H.alphaCount,
      ∀ i, range (A.2.alpha i) = range (A'.2.alpha (σ i))) ∧
    ∃ (i : Fin (2 * k)) (j : Fin H.alphaCount) (U : Set ℂ) (g : ℂ → H.Surface),
      (∀ i', i' ≠ i → range (A.2.arc i') = range (A'.2.arc i')) ∧
      IsOpen U ∧ slideAnnulus ⊆ U ∧ InjOn g U ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g U ∧
      (∀ z ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z)) ∧
      g '' Metric.sphere 0 1 = range (A'.2.alpha j) ∧
      H.puncture ∉ g '' slideAnnulus ∧
      (∀ i', i' ≠ i → Disjoint (g '' slideAnnulus) (range (A'.2.arc i'))) ∧
      (∀ j', j' ≠ j → Disjoint (g '' slideAnnulus) (range (A'.2.alpha j'))) ∧
      range (A.2.arc i) ∩ g '' slideAnnulus = g '' (slideAnnulus ∩ {z | z.im = 2}) ∧
      range (A'.2.arc i) ∩ g '' slideAnnulus =
        g '' (slideAnnulus ∩ {z | z.im = slideProfile z.re}) ∧
      range (A'.2.arc i) \ g '' slideAnnulus = range (A.2.arc i) \ g '' slideAnnulus

/-- One move of systems. -/
def AlphaStep (A A' : AlphaSystem H) : Prop :=
  IsTurnIsotopic A A' ∨ IsCircleSlide A A' ∨ IsArcOverCircle A A'

/-- Moves and inverse moves lead from one system to the other. -/
def AlphaJoined : AlphaSystem H → AlphaSystem H → Prop :=
  Relation.ReflTransGen fun A A' => AlphaStep A A' ∨ AlphaStep A' A

/-- The arc with the end `q`, run in the sense `s`. -/
def arcRun (A : AlphaSystem H) (q : Fin (4 * k)) (s t : ℝ) : H.Surface :=
  A.2.arc (Z.matching q) (Circle.exp (2 * π * (s * t)))

/-- Run in the sense `s`, the arc leaves the puncture by the ray `q`. -/
def StartsBy (A : AlphaSystem H) (q : Fin (4 * k)) (s : ℝ) : Prop :=
  |s| = 1 ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ u ∈ Ioo (0 : ℝ) 1, arcRun A q s t =
    H.endChart.symm ((u : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I))

/-- The circles kill one another off the puncture and the cocycles that they kill have the same
values along arcs with the same ends. -/
def HaveSameLower (A A' : AlphaSystem H) : Prop :=
  (∀ i, Sutured.Slides.IsKilledBy
      (fun j => (Subtype.val ⁻¹' range (A'.2.alpha j) : Set ({H.puncture}ᶜ : Set H.Surface)))
      (Subtype.val ⁻¹' range (A.2.alpha i))) ∧
  (∀ j, Sutured.Slides.IsKilledBy
      (fun i => (Subtype.val ⁻¹' range (A.2.alpha i) : Set ({H.puncture}ᶜ : Set H.Surface)))
      (Subtype.val ⁻¹' range (A'.2.alpha j))) ∧
  ∀ (G : Type) [Group G] (φ : H.Surface → H.Surface → G), IsLocalCocycle φ →
    (∀ i, Killed φ (range (A.2.alpha i))) → (∀ j, Killed φ (range (A'.2.alpha j))) →
    ∀ q s s', StartsBy A q s → StartsBy A' q s' → ∀ ν ν' : ℝ → G,
      Follows φ (arcRun A q s) ν → Follows φ (arcRun A' q s') ν' →
        ν 1 * (ν 0)⁻¹ = ν' 1 * (ν' 0)⁻¹

/-- The arcs of two systems with the same circles and the same lower body are carried to one
another in the capped surface, after a turn near the puncture, by an isotopy fixing a
neighbourhood of it. -/
def HasCappedIsotopies (H : AnalyticBorderedDiagram Z) : Prop :=
  ∀ A A' : AlphaSystem H,
    (∃ σ : Fin H.alphaCount ≃ Fin H.alphaCount,
      ∀ i, range (A.2.alpha i) = range (A'.2.alpha (σ i))) →
    HaveSameLower A A' →
    ∀ (C : Sutured.Slides.Capping A.2.alpha), ∀ V ∈ 𝓝 H.puncture, ∃ τ, IsTurnIn V τ ∧
      ∃ N ∈ 𝓝 (C.incl H.puncture), ∃ Ψ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) N,
        ∀ i, Ψ.map 1 '' (C.incl '' (τ '' range (A.2.arc i))) = C.incl '' range (A'.2.arc i)

end FloerTheory.BorderedUniqueness

end
