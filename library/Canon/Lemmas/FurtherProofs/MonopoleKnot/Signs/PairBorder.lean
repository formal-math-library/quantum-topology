/-
Signs of borders which are positive on the solutions along a trajectory.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LinePieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WithForms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PositiveValues
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SlowOperators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Spread

/-!
# Borders and variations of pairs

The linearised equation along a trajectory of the blow-up becomes an isomorphism with conditions on
the variations of pairs below its solutions at one time.  A border without unknowns which is
positive on solutions has the sign of this isomorphism, if the determinant of the conditions on the
solutions is positive.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.hasSign_withForms`: **the sign of the border**.
-/

open Set Module Filter Topology UniformSpace MeasureTheory Manifold MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open scoped Manifold ContDiff BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {δ : ℝ} (hδ : 0 < δ) {c : BlownUp D.Slice} {t₀ : ℝ}
  {P : ExtendedPath D.Slice → ExtendedPath D.Slice}
  {C : ℝ →ᵇ Completion (SmoothSection D.pairs) →L[ℝ] Completion (SmoothSection D.pairs)} {k : ℕ}
  {Λ : Completion (SmoothSection D.pairs) →L[ℝ] Fin k → ℝ}
  {l : D.pairs.cylinder.jets →L[ℝ] Fin k → ℝ}
  {b : SingularInstanton.Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
  {Q₀ : Set (ExtendedPath D.Slice → ℝ)} {w : Fin k → slowPaths D.Slice δ}
  {v : Fin k → FrameFields D.isLocalFrameOn SpinorPair}

/-- **The sign of a border** which is positive on the solutions `w`.  The conditions `l` are
conditions `Λ` on the variations of pairs `v` below them at the time `t₀`. -/
theorem hasSign_withForms
    (h : (D.slowSpaces hδ (hasRates_mul δ)).Realises P (D.pairs.evolution slicePairSymbol C))
    (hl : ∀ J (v w : FrameFields D.isLocalFrameOn SpinorPair), D.pairs.slicePath J t₀ =
      Real.exp (δ * t₀) • (D.sectionEquiv v : Completion (SmoothSection D.pairs)) →
      extendedSection (spread D.frame c (extendedSection.symm ⇑v)) = ⇑w →
        l J = Λ (D.sectionEquiv w : Completion (SmoothSection D.pairs)))
    (hi : (withForms (D.pairs.evolution slicePairSymbol C) l).IsInvertible)
    (hb : b.IsFraming P (slowPaths D.Slice δ) (slowPaths D.Slice δ) Q₀) (hm : b.m = 0)
    (hw0 : ∀ j, P (w j) = 0) (hw : HasPositiveValues b fun j => (w j : ExtendedPath D.Slice))
    (hv : ∀ j, extendedSection (spread D.frame c ((w j).1 t₀)) = ⇑(v j))
    (hdet : 0 < (Matrix.of fun i j =>
      Λ (D.sectionEquiv (v j) : Completion (SmoothSection D.pairs)) i).det)
    (σ : BorderFunction D.pairs.cylinder.jets (Lp SlicePair 2 D.metric.cylinder.volume)) :
    (D.slowSpaces hδ (hasRates_mul δ)).HasSign (D.pairs.evolution slicePairSymbol C) σ b
      (σ (withForms (D.pairs.evolution slicePairSymbol C) l)) := by
  choose x hx hx0 using fun j => h.exists_weak (w j) 0 (hw0 j)
  have h1 (j) : l (x j) = Λ (D.sectionEquiv (v j) : Completion (SmoothSection D.pairs)) := by
    refine hl _ (slowSections D.isLocalFrameOn δ (w j) t₀) _ ?_ ?_
    · exact (isSquareSpace_slowSections hδ (hasRates_mul δ)).slicePath_eq
        (hasRates_mul δ).contDiff (hx j) t₀
    · rw [coe_slowSections, LinearEquiv.symm_apply_apply, hv]
  refine hasSign_of_hasPositiveValues (S := withForms (D.pairs.evolution slicePairSymbol C) l)
    h hi hb hm hw hx (fun j => (hx0 j).trans (map_zero _)) ?_ σ
  simp only [← h1] at hdet
  exact hdet

end FurtherProofs.MonopoleKnot.SliceDatum
