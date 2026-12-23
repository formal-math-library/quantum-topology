/-
Linear problems whose boundary condition becomes real by a change of frame that converges at the
ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.End
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Problem
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Bordered
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.EndIndex

/-!
# Gauged problems

The linear problem of a disc, and that of an operator with one end, are gauged: a change of frame
makes the boundary condition real and converges at the ends, and there the term of order zero tends
to that of a slow end, which is invertible after every small shift.  So the problem can be solved in
the weighted Sobolev spaces of the half plane with marked points.

## Main definitions

* `KnotContact.IsSlowEnd T n`: ends that are invertible after a small shift.
* `KnotContact.DiscProblem.IsGaugedBy Φ T`: the change of frame `Φ` and the terms `T` of the ends.
* `KnotContact.DiscProblem.HasRadial`: a section that tends to the radial vector.
* `KnotContact.DiscProblem.HasIndex P m`: the problem is gauged with slow ends, of index `m`.
* `KnotContact.DiscProblem.bordered`: the problem with added equations in the weighted spaces.
-/

open Set
open scoped ContDiff
open FloerAnalysis (CR.realSubspace)

noncomputable section

namespace KnotContact

open ScaledHalfPlane (BorderedOperator IsInvertibleEnd IsMarking endIndex)

/-- After a small positive shift the end with the term `T` is invertible with the index `n`, after a
small negative one with the index `n - 1`. -/
def IsSlowEnd (T : ℝ → Vec →L[ℝ] Vec) (n : ℤ) : Prop :=
  ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) δ,
    IsInvertibleEnd (fun θ => T θ + s • .id ℝ Vec) ∧
      endIndex (fun θ => T θ + s • .id ℝ Vec) = n ∧
      IsInvertibleEnd (fun θ => T θ - s • .id ℝ Vec) ∧
      endIndex (fun θ => T θ - s • .id ℝ Vec) = n - 1

namespace DiscProblem

variable (P : DiscProblem)

/-- The change of frame `Φ` makes the boundary condition of the problem real and converges at the
ends.  There the term of order zero tends to the terms `T`; infinity has the term `T none`. -/
structure IsGaugedBy (Φ : ℂ → Vec →L[ℂ] Vec) (T : Option (Fin P.arity) → ℝ → Vec →L[ℝ] Vec) :
    Prop where
  injective_puncture : Function.Injective P.puncture
  contDiffOn_potential : ContDiffOn ℝ ∞ P.potential (puncturedHalf P.puncture)
  contDiffOn : ContDiffOn ℝ ∞ Φ (puncturedHalf P.puncture)
  bijective : ∀ z ∈ puncturedHalf P.puncture, Function.Bijective (Φ z)
  range_frame : ∀ s : ℝ, (∀ i, s ≠ P.puncture i) →
    range (P.frame s) = Φ s '' CR.realSubspace 3
  contDiffOn_term : ∀ e, ContDiffOn ℝ ∞ (T e) (Icc 0 Real.pi)
  limit : ∀ i, ∃ G : ℝ → Vec →L[ℂ] Vec, ContDiffOn ℝ ∞ G (Icc 0 Real.pi) ∧
    (∀ θ ∈ Icc 0 Real.pi, Function.Bijective (G θ)) ∧
      IsExpDecaying (-1) fun w => Φ (P.puncture i + Complex.exp w) - G w.im
  limit_top : ∃ G : ℝ → Vec →L[ℂ] Vec, ContDiffOn ℝ ∞ G (Icc 0 Real.pi) ∧
    (∀ θ ∈ Icc 0 Real.pi, Function.Bijective (G θ)) ∧
      IsExpDecaying 1 fun w => Φ (Complex.exp w) - G w.im
  term : ∀ i, IsExpDecaying (-1) fun w => (starRingEnd ℂ) (Complex.exp w) •
    gaugePotential Φ P.potential (P.puncture i + Complex.exp w) - T (some i) w.im
  term_top : IsExpDecaying 1 fun w => (starRingEnd ℂ) (Complex.exp w) •
    gaugePotential Φ P.potential (Complex.exp w) - T none w.im

/-- The radial vector is not zero and is the limit at infinity of a section that solves the equation
up to an exponentially small error. -/
def HasRadial : Prop :=
  P.radial ≠ 0 ∧ ∃ η ∈ P.sections, P.operator η ∈ discTargets P.puncture ∧
    IsExpDecaying 1 fun w => η (Complex.exp w) - P.radial

/-- The problem is gauged, with slow ends, and has the index `m`, the added unknowns included. -/
def HasIndex (m : ℤ) : Prop :=
  P.HasRadial ∧ (∀ j, P.image j ∈ discTargets P.puncture) ∧
    ∃ (Φ : ℂ → Vec →L[ℂ] Vec) (T : Option (Fin P.arity) → ℝ → Vec →L[ℝ] Vec)
      (n : Option (Fin P.arity) → ℤ), P.IsGaugedBy Φ T ∧ (∀ e, IsSlowEnd (T e) (n e)) ∧
        n none - ∑ i, n (some i) + P.unknowns = m

/-- The real points of `X` are the punctures. -/
def IsMarkedBy (X : Finset ℂ) : Prop :=
  IsMarking X ∧ ∀ a : ℝ, (a : ℂ) ∈ X ↔ ∃ i, a = P.puncture i

/-- The problem with the added equations `f` as an operator on the half plane with the marked points
`X`, for the weight `w`. -/
def bordered {Q : Type*} (X : Finset ℂ) (w : ℂ → ℝ) (f : Q → ℂ →₀ (Vec →L[ℝ] ℝ)) :
    BorderedOperator 3 (Fin P.unknowns) Q where
  marks := X
  weight := w
  boundary s := (P.frame s).range
  term := P.potential
  vector := P.image
  form := f

end DiscProblem

end KnotContact

end
