/-
Paths over marked surfaces whose discs have positive index, and curves of them.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.PathFamily
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.PositiveLimits

/-!
# Curves of paths with discs of positive index

The paths of analytic data over marked surfaces whose non-constant discs have positive index need
not be regular.  Two of them are joined when they are the ends of a finite sequence of continuous
curves of such paths, each with one choice of the data.

## Main definitions

* `FurtherProofs.FloerNaturality.PositiveDatum`: such a path.
* `FurtherProofs.FloerNaturality.PositiveDatum.IsStep`: one curve, or a change of the data.
* `FurtherProofs.FloerNaturality.PositiveDatum.IsJoined`: a sequence of steps.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {S : Set D.Generator}

variable (S) in
/-- A path over a marked surface whose non-constant discs between the generators in `S` have
positive index. -/
structure PositiveDatum where
  /-- The marked surface. -/
  surface : MarkedSurface D.Surface
  /-- The data. -/
  data : AnalyticData D
  /-- The path. -/
  path : (markedDiagram D surface).target.Path D.d
  /-- It is a path of the data. -/
  isPath : (markedData surface data).IsPath path
  /-- Its discs have positive index. -/
  isPositive : IsPositivePath (D := markedDiagram D surface) (markedGenerator D surface '' S) path

namespace PositiveDatum

/-- The two are members of one continuous curve, or one path for two choices of the data. -/
inductive IsStep : PositiveDatum S → PositiveDatum S → Prop
  /-- Two members of a continuous curve, if the members between them have discs of positive
  index. -/
  | curve (c : ℝ → MarkedSurface D.Surface) (A : AnalyticData D)
      (P : ∀ t, (markedDiagram D (c t)).target.Path D.d)
      (hP : ∀ t₀, IsContinuousCurve A.nearDiagonal (fun t => c (t₀ + t)) fun t => P (t₀ + t))
      (hA : ∀ t, (markedData (c t) A).IsPath (P t)) (t t' : ℝ)
      (hpos : ∀ s ∈ uIcc t t',
        IsPositivePath (D := markedDiagram D (c s)) (markedGenerator D (c s) '' S) (P s)) :
      IsStep ⟨c t, A, P t, hA t, hpos t left_mem_uIcc⟩
        ⟨c t', A, P t', hA t', hpos t' right_mem_uIcc⟩
  /-- One path with other data. -/
  | data (X : MarkedSurface D.Surface) (A A' : AnalyticData D)
      (P : (markedDiagram D X).target.Path D.d) (hA : (markedData X A).IsPath P)
      (hA' : (markedData X A').IsPath P)
      (hpos : IsPositivePath (D := markedDiagram D X) (markedGenerator D X '' S) P) :
      IsStep ⟨X, A, P, hA, hpos⟩ ⟨X, A', P, hA', hpos⟩

/-- They are joined by steps. -/
def IsJoined (p q : PositiveDatum S) : Prop := Relation.ReflTransGen IsStep p q

/-- Steps can be reversed. -/
theorem IsStep.symm {p q : PositiveDatum S} (h : IsStep p q) : IsStep q p := by
  cases h with
  | curve c A P hP hA t t' hpos =>
    exact .curve c A P hP hA t' t fun s hs => hpos s (uIcc_comm t' t ▸ hs)
  | data X A A' P hA hA' hpos => exact .data X A' A P hA' hA hpos

/-- Joined paths are joined in the other order. -/
theorem IsJoined.symm {p q : PositiveDatum S} (h : p.IsJoined q) : q.IsJoined p :=
  have : Std.Symm (IsStep (S := S)) := ⟨fun _ _ => IsStep.symm⟩
  Std.Symm.symm (r := Relation.ReflTransGen IsStep) _ _ h

end PositiveDatum

end FurtherProofs.FloerNaturality

end
