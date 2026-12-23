import Canon.FloerAnalysis.SpinCFour
import Canon.HeegaardFloer.CorrectionTerm
import Canon.Lemmas.Bordism.UpsideDown
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.AlgebraicTopology.CohomologyRing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Duality.KroneckerBridge
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Tactic.Have

/-!
# One- and two-handles from single knots

The inequality of correction terms passes to composites.  It passes back to the first factor when
the second *attains* it: over every `Spin^c` structure of its incoming end some structure gives
`4 d' ≤ 4 d + c₁² + b₂`, as surgery on a knot with a very negative framing does at an extreme
structure.  Attaching such knots along the cores of the one-handles of a negative definite
cobordism cancels them, and the two-handles are attached one at a time.

A single knot changes the order of the first homology.  When it raises it, this is the
inequality read from the surgery triangle; when it lowers it, the dual knot upside down raises it.
When it keeps it, a meridian with a very negative framing attains, and in the other order both
knots change it.  So no map of one-handles and no composition law of maps is used.

## Main definitions

* `FloerAnalysis.HasTwoHandles W k`: an adapted Morse function has `k` critical points, of
  index two.
* `FloerAnalysis.AttainsCorrectionTerm W`: over every structure of the incoming end the opposite
  inequality holds for some structure.
* `FloerAnalysis.HasSpinCuts W₁ W₂ W`, `FloerAnalysis.HasSpinGluings W₁ W₂ W`: structures of `W`
  cut to, and are glued from, structures of `W₁` and `W₂`, with `c₁²` and `b₂` additive.
-/

open scoped Manifold ContDiff

open AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

variable {A B C : BordismB.ClosedOrientedManifold 3}

/-- The bordism has an adapted Morse function with exactly `k` critical points, all of index two:
it is made of `k` two-handles. -/
def HasTwoHandles (W : BordismB A B) (k : ℕ) : Prop :=
  ∃ F : BordismB.AdaptedMorseFunction W,
    (∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x →
      Manifold.morseIndexB (𝓡∂ 4) F.toFun x = 2) ∧
    {x | Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x}.ncard = k

/-- Over every `Spin^c` structure of the incoming end some structure of the bordism has the
correction term of the outgoing end at most that of the incoming one plus `(c₁² + b₂) / 4`. -/
def AttainsCorrectionTerm (W : BordismB A B) : Prop :=
  ∀ t : Manifold.VectorFieldClass (𝓡 3) A.carrier,
    ∃ (s : SpinCStructure W.orientation) (t' : Manifold.VectorFieldClass (𝓡 3) B.carrier) (q : ℚ),
      RestrictsTo A.orientation (fun x => W.inCollar (0, x)) s t ∧
      RestrictsTo B.orientation (fun x => W.outCollar (0, x)) s t' ∧
      IsChernSquare W.orientation s q ∧
      ∀ d d', IsCorrectionTermModTwo A.orientation t d →
        IsCorrectionTermModTwo B.orientation t' d' →
          4 * d' ≤ 4 * d + q + Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2)

/-- Structures of `W₁` and `W₂` with one restriction to the middle give a structure of `W` whose
square is the sum, and the second Betti numbers add. -/
def HasSpinGluings (W₁ : BordismB A B) (W₂ : BordismB B C) (W : BordismB A C) : Prop :=
  Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) =
      Module.finrank ℤ (singularCohomologyB ℤ W₁.carrier ℤ 2) +
        Module.finrank ℤ (singularCohomologyB ℤ W₂.carrier ℤ 2) ∧
    ∀ (s₁ : SpinCStructure W₁.orientation) (s₂ : SpinCStructure W₂.orientation) t t' t'' q₁ q₂,
      RestrictsTo A.orientation (fun x => W₁.inCollar (0, x)) s₁ t →
      RestrictsTo B.orientation (fun x => W₁.outCollar (0, x)) s₁ t' →
      RestrictsTo B.orientation (fun x => W₂.inCollar (0, x)) s₂ t' →
      RestrictsTo C.orientation (fun x => W₂.outCollar (0, x)) s₂ t'' →
      IsChernSquare W₁.orientation s₁ q₁ → IsChernSquare W₂.orientation s₂ q₂ →
        ∃ s : SpinCStructure W.orientation,
          RestrictsTo A.orientation (fun x => W.inCollar (0, x)) s t ∧
          RestrictsTo C.orientation (fun x => W.outCollar (0, x)) s t'' ∧
          IsChernSquare W.orientation s (q₁ + q₂)

/-- Every structure of `W` comes from structures of `W₁` and `W₂` with one restriction to the
middle and with the sum of squares, and the second Betti numbers add. -/
def HasSpinCuts (W₁ : BordismB A B) (W₂ : BordismB B C) (W : BordismB A C) : Prop :=
  Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) =
      Module.finrank ℤ (singularCohomologyB ℤ W₁.carrier ℤ 2) +
        Module.finrank ℤ (singularCohomologyB ℤ W₂.carrier ℤ 2) ∧
    ∀ (s : SpinCStructure W.orientation) t t'' q,
      RestrictsTo A.orientation (fun x => W.inCollar (0, x)) s t →
      RestrictsTo C.orientation (fun x => W.outCollar (0, x)) s t'' →
      IsChernSquare W.orientation s q →
        ∃ (s₁ : SpinCStructure W₁.orientation) (s₂ : SpinCStructure W₂.orientation)
          (t' : Manifold.VectorFieldClass (𝓡 3) B.carrier) (q₁ q₂ : ℚ),
          RestrictsTo A.orientation (fun x => W₁.inCollar (0, x)) s₁ t ∧
          RestrictsTo B.orientation (fun x => W₁.outCollar (0, x)) s₁ t' ∧
          RestrictsTo B.orientation (fun x => W₂.inCollar (0, x)) s₂ t' ∧
          RestrictsTo C.orientation (fun x => W₂.outCollar (0, x)) s₂ t'' ∧
          IsChernSquare W₁.orientation s₁ q₁ ∧ IsChernSquare W₂.orientation s₂ q₂ ∧ q = q₁ + q₂

/-- Two-handles are two-handles upside down. -/
theorem hasTwoHandles_upsideDown {W : BordismB A B} {k : ℕ} (h : HasTwoHandles W k) :
    HasTwoHandles W.upsideDown k := by
  obtain ⟨F, hF, hk⟩ := h
  have e : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.upsideDown.toFun x ↔
      Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x := fun x => Manifold.isCriticalPoint_const_sub_iff 1
  refine ⟨F.upsideDown, fun x hx => ?_, ?_⟩
  · have hadd : Manifold.morseIndexB (𝓡∂ 4) F.upsideDown.toFun x +
        Manifold.morseIndexB (𝓡∂ 4) F.toFun x = 4 := F.morseIndexB_upsideDown_add ((e x).1 hx)
    have := hF x ((e x).1 hx)
    omega
  · rw [← hk]
    exact congrArg Set.ncard (Set.ext e)

end FurtherProofs.DInvariant.FloerAnalysis

end
