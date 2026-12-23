/-
The terms of order zero of the limits at an end of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Extension
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.PathLimit
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndCuts
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SliceLabels

/-!
# The terms of limits over orbifolds

At a critical connection of a slice the linearised equation over the cylinder is `d/dt + D₀ + β`,
where `β` is the part of order zero of the extended Hessian.  Operators over the cylinder are
compared after the cylinder has been cut in two.

## Main definitions

* `FurtherProofs.Orbifold.SliceTerm.limitTerm S hA`: the part of order zero of the Hessian.
* `FurtherProofs.Orbifold.SliceDatum.Label.term`: the term of a limit.
* `FurtherProofs.Orbifold.SliceDatum.cuts`: the two halves of forms over the cylinder.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory UniformSpace
open FurtherProofs.InstantonKnot (ImaginaryForm Pieces)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

section Slice

variable {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N] [BorelSpace N]
  [T2Space N] [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The part of order zero of the perturbed Hessian at a connection, on the square integrable
pairs. -/
def SliceTerm.limitTerm (S : SliceTerm F) (hA : F.IsConnection A) :
    Completion (SmoothSection F.imaginaryPairs) →L[ℝ] Completion (SmoothSection F.imaginaryPairs) :=
  (S.exists_coe_hessian_sub hA F.isConnection_zero).choose

theorem SliceTerm.limitTerm_coe (S : SliceTerm F)
    (hA : F.IsConnection A) (v : SmoothSection F.imaginaryPairs) :
    S.limitTerm hA v =
      ((S.hessian hA v - F.isParallelSymbol_imaginaryPairs.operator v :
        SmoothSection F.imaginaryPairs) : Completion (SmoothSection F.imaginaryPairs)) := by
  rw [← QuaternionBundle.hessian_eq_operator F.isConnection_zero.1]
  exact (S.exists_coe_hessian_sub hA F.isConnection_zero).choose_spec v

end Slice

namespace SliceDatum

variable (N : SliceDatum I)

/-- Forms over the cylinder over an end of the sign `ε` are cut into forms over two cylinders. -/
def cuts (ε : ℝ) (hε : ε * ε = 1) (a : ℝ) : Ioi (0 : ℝ) → Pieces
    N.bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)
    (N.bundle.cylinder.imaginaryForms.jets × N.bundle.cylinder.imaginaryForms.jets)
    (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume ×
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :=
  MetricFrame.End.laterPieces (Ψ := N.frame.cylinderEnd ε hε) (ImaginaryForm 4)
    (fun c => (N.bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _) a

variable {N} {v : N.UnitForm}

/-- The term of a limit. -/
def Label.term : Label v → N.ZeroTerm := Sum.elim (fun B => N.term.limitTerm B.2.1)
    Subtype.val

end SliceDatum

end FurtherProofs.Orbifold
