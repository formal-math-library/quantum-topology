/-
Signs of the linearised equations on a cylinder which are the official signs of trajectories.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Datum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.DecayingForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.ReferenceTrajectories
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Ends

/-!
# Official signs

In the instanton complex a trajectory has a sign for each basis of the space of decaying solutions
of its linearised equation.  The signs of the linearised equations on the cylinder are official if
they give these signs.

## Main definition

* `FurtherProofs.InstantonKnot.FloerSlice.HasOfficialSigns N η d o`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory InstantonWeb InstantonFloer.Admissible
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.FloerSlice

variable (N : FloerSlice)

/-- The connection on the bundle of `N` with the given difference to the reference connection. -/
def connection (b : N.Space → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : FrameOneForm N.data.atlas :=
  N.reference.form + Official.ofForm (I := 𝓡 3) N.data.metric N.data.isOriented
    (fun i => (N.data.isPositive i).1) N.reference.bundle b

/-- A form over the cylinder as a path of pairs. -/
def pairPath (b : ℝ × N.Space → FormSpace) : FramePairPath N.data.atlas :=
  Official.pairPath (I := 𝓡 3) N.data.metric N.data.isOriented (fun i => (N.data.isPositive i).1)
    N.reference.bundle b

/-- The orientations `o` on the cylinder over `N` are **official** for the orientation data `d`.  A
basis `b` of the decaying solutions of the linearised equation of a trajectory `a` has the sign of
the linearised equation with further equations which are positive on the basis.  In odd dimensions
the signs differ by the sign `η`. -/
structure HasOfficialSigns (η : ℤ) (d : OrientationData N.data) (o : N.datum.Signs) : Prop where
  isOnBundle : Official.IsOnBundle d N.reference
  isFrameSign {s t : N.datum.CriticalClass} {k : ℕ}
    {a : ℝ → N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : (fun r => N.connection (a r)) ∈ d.trajectories (N.classEquiv s) (N.classEquiv t) k)
    (ha' : pathForm a ∈ N.datum.cylinder.withLimits (SliceDatum.limits s t))
    {b : Fin k → ℝ × N.datum.Slice → ImaginaryForm 4}
    {J : Fin k → N.datum.bundle.cylinder.imaginaryForms.jets}
    (hJ : ∀ j, N.datum.bundle.cylinder.imaginaryForms.IsJet (J j).1 (b j))
    {S : N.datum.bundle.cylinder.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.datum.frame.cylinder.volume × (Fin k → ℝ)}
    (hS : corner S = ((N.datum.family Unit).problem fun _ _ => ()).fieldOperator ((), pathForm a))
    (hS' : S.IsInvertible) (hSJ : ∀ j, (S (J j, 0)).1 = 0)
    (hdet : 0 < (Matrix.of fun i j => (S (J j, 0)).2 i).det) :
    d.IsFrameSign (N.classEquiv s) (N.classEquiv t) (fun r => N.connection (a r))
      (fun j => N.pairPath fun p => toForm (b j p))
      (η ^ k * (o (SliceDatum.limits s t)).sign ⟨((), pathForm a), ha'⟩ S)

end FurtherProofs.InstantonKnot.FloerSlice
