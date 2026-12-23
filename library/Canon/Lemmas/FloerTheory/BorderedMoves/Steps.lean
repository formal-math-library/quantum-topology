/-
The single moves of bordered Heegaard diagrams.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.BorderedFloer.Invariance.Stabilisation.Basic
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Moves of bordered diagrams

A move of bordered diagrams is read through an orientation preserving diffeomorphism of the
surfaces which carries the puncture to the puncture and, near it, each end of an arc to the end
with the same number.  The moves are isotopies fixing a neighbourhood of the puncture, of the
β-circles or of the α-curves, handleslides of circles over circles of their family, with the slid
α-circle off the arcs, slides of an arc over an α-circle, and stabilisations in the region of the
basepoint.

## Main definitions

* `FloerTheory.BorderedMoves.SurfaceMatch`: the identifications of the surfaces.
* `FloerTheory.BorderedMoves.IsStep`: the single moves.
* `FloerTheory.BorderedMoves.IsJoined`: moves and their inverses lead from one diagram to another
  through provincially admissible diagrams.
-/

open scoped Manifold ContDiff Topology
open Set Filter BorderedFloer FloerAnalysis

noncomputable section

namespace FloerTheory.BorderedMoves

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- An identification of the surfaces of two diagrams that respects the ends of the arcs. -/
structure SurfaceMatch (H H' : AnalyticBorderedDiagram Z) where
  /-- The diffeomorphism. -/
  map : H.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ H'.Surface
  /-- It preserves orientation. -/
  positive : IsOrientationPreservingOn map univ
  /-- It carries the puncture to the puncture. -/
  map_puncture : map H.puncture = H'.puncture
  /-- Near the puncture it carries every end to the end with the same number. -/
  map_end : ∀ q, ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ r' ∈ Ioo (0 : ℝ) 1,
    map (H.endChart.symm ((r : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I))) =
      H'.endChart.symm ((r' : ℂ) * Complex.exp ((H'.angle q : ℂ) * Complex.I))

/-- The surface of a diagram is identified with itself. -/
def SurfaceMatch.refl (H : AnalyticBorderedDiagram Z) : SurfaceMatch H H where
  map := Diffeomorph.refl 𝓘(ℝ, ℂ) H.Surface ∞
  positive _ _ := by
    rw [show ⇑(Diffeomorph.refl 𝓘(ℝ, ℂ) H.Surface ∞) = id from rfl, mfderiv_id]
    exact (zero_lt_one (α := ℝ)).trans_eq (LinearMap.det_id (A := ℝ) (M := ℂ)).symm
  map_puncture := rfl
  map_end _ := eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun r hr => ⟨r, hr, rfl⟩

variable {H H' : AnalyticBorderedDiagram Z}

namespace SurfaceMatch

variable (e : SurfaceMatch H H')

/-- The identification carries the β-circles to the β-circles, in any numbering. -/
def MatchesBeta : Prop :=
  ∃ σ : Fin H.genus ≃ Fin H'.genus, ∀ j, e.map '' range (H.beta j) = range (H'.beta (σ j))

/-- The identification carries the α-circles to the α-circles, in any numbering. -/
def MatchesAlpha : Prop :=
  ∃ σ : Fin H.alphaCount ≃ Fin H'.alphaCount,
    ∀ i, e.map '' range (H.alpha i) = range (H'.alpha (σ i))

/-- The identification carries each arc to the one with the same number. -/
def MatchesArcs : Prop :=
  ∀ i, e.map '' range (H.arc i) = range (H'.arc i)

end SurfaceMatch

/-- Everything but the β-circles is the same, and these move by an isotopy of the surface that
fixes a neighbourhood of the puncture. -/
def IsBetaIsotopy (H H' : AnalyticBorderedDiagram Z) : Prop :=
  ∃ e : SurfaceMatch H H', e.MatchesAlpha ∧ e.MatchesArcs ∧
    ∃ N ∈ 𝓝 H'.puncture, ∃ A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) N,
      ∃ σ : Fin H.genus ≃ Fin H'.genus,
        ∀ j, A.map 1 '' (e.map '' range (H.beta j)) = range (H'.beta (σ j))

/-- Everything but the α-curves is the same, and these move together by an isotopy of the surface
that fixes a neighbourhood of the puncture. -/
def IsAlphaIsotopy (H H' : AnalyticBorderedDiagram Z) : Prop :=
  ∃ e : SurfaceMatch H H', e.MatchesBeta ∧
    ∃ N ∈ 𝓝 H'.puncture, ∃ A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) N,
      (∀ i, A.map 1 '' (e.map '' range (H.arc i)) = range (H'.arc i)) ∧
      ∃ σ : Fin H.alphaCount ≃ Fin H'.alphaCount,
        ∀ i, A.map 1 '' (e.map '' range (H.alpha i)) = range (H'.alpha (σ i))

/-- Off the puncture, the β-circles move by an isotopy fixing a neighbourhood of it and then one
slides over another one.  The isotopy lets both diagrams be in general position. -/
def IsBetaSlide (H H' : AnalyticBorderedDiagram Z) : Prop :=
  ∃ e : SurfaceMatch H H', e.MatchesAlpha ∧ e.MatchesArcs ∧
    ∃ N ∈ 𝓝 H'.puncture, ∃ A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) N,
      IsSmoothHandleslide {H'.puncture} (fun j => A.map 1 ∘ e.map ∘ H.beta j) H'.beta

/-- One α-circle slides over another one, off the arcs. -/
def IsAlphaSlide (H H' : AnalyticBorderedDiagram Z) : Prop :=
  ∃ e : SurfaceMatch H H', e.MatchesBeta ∧ e.MatchesArcs ∧
    IsSmoothHandleslide ({H'.puncture} ∪ ⋃ i, range (H'.arc i)) (fun i => e.map ∘ H.alpha i)
      H'.alpha

/-- The model annulus of a slide of an arc: the slid circle is its inner boundary. -/
def slideAnnulus : Set ℂ :=
  {z | ‖z‖ ∈ Icc (1 : ℝ) 4}

/-- The height of the slid chord in the model annulus: it passes below the hole. -/
def slideProfile (x : ℝ) : ℝ :=
  2 - 5 * (Real.smoothTransition (x + 3) * Real.smoothTransition (3 - x))

/-- One arc slides over an α-circle: in an annulus on one side of the circle, which meets no other
α-curve and not the puncture, a chord passing the hole on one side is replaced by one passing it
on the other side. -/
def IsArcSlide (H H' : AnalyticBorderedDiagram Z) : Prop :=
  ∃ e : SurfaceMatch H H', e.MatchesBeta ∧ e.MatchesAlpha ∧
    ∃ (i : Fin (2 * k)) (j : Fin H'.alphaCount) (U : Set ℂ) (g : ℂ → H'.Surface),
      (∀ i', i' ≠ i → e.map '' range (H.arc i') = range (H'.arc i')) ∧
      IsOpen U ∧ slideAnnulus ⊆ U ∧ InjOn g U ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g U ∧
      (∀ z ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z)) ∧
      g '' Metric.sphere 0 1 = range (H'.alpha j) ∧
      H'.puncture ∉ g '' slideAnnulus ∧
      (∀ i', i' ≠ i → Disjoint (g '' slideAnnulus) (range (H'.arc i'))) ∧
      (∀ j', j' ≠ j → Disjoint (g '' slideAnnulus) (range (H'.alpha j'))) ∧
      e.map '' range (H.arc i) ∩ g '' slideAnnulus = g '' (slideAnnulus ∩ {z | z.im = 2}) ∧
      range (H'.arc i) ∩ g '' slideAnnulus =
        g '' (slideAnnulus ∩ {z | z.im = slideProfile z.re}) ∧
      range (H'.arc i) \ g '' slideAnnulus = e.map '' range (H.arc i) \ g '' slideAnnulus

/-- A single move of bordered diagrams. -/
def IsStep (H H' : AnalyticBorderedDiagram Z) : Prop :=
  IsBetaIsotopy H H' ∨ IsAlphaIsotopy H H' ∨ IsBetaSlide H H' ∨ IsAlphaSlide H H' ∨
    IsArcSlide H H' ∨ Nonempty (BaseStabilisation H H')

/-- Moves and inverse moves lead from the first diagram to the second through provincially
admissible diagrams. -/
def IsJoined (H H' : AnalyticBorderedDiagram Z) : Prop :=
  Relation.ReflTransGen (fun A B => B.IsProvinciallyAdmissible ∧ (IsStep A B ∨ IsStep B A)) H H'

end FloerTheory.BorderedMoves

end
