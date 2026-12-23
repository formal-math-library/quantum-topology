/-
Signs in normal form over the cylinder of an end.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComparableClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FieldStructure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SliceSigns

/-!
# Signs in normal form over the cylinder of an end

The operators over the cylinder of an end with two given limits have coherent signs.  Besides the
limits of trajectories there are limits which are complex linear for the vector field of the data.
If both limits are complex linear the signs are the complex ones.  This determines the signs up to
one sign for each generator.

## Main definition

* `FurtherProofs.InstantonKnot.FloerSlice.IsNormal N o σ`: the signs `o` of the linearised
  equations are the signs `σ`, which are in normal form.
-/

open scoped Manifold
open Set Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

set_option maxSynthPendingDepth 3

/-- The signs `o` of the linearised equations over the cylinder of an end are **in normal form**:
they are signs `σ` for all limits which are in normal form for the vector field of the data. -/
structure FloerSlice.IsNormal (N : FloerSlice) (o : N.datum.Signs)
    (σ : SliceDatum.Label N.unitForm → SliceDatum.Label N.unitForm →
      BorderFunction N.datum.bundle.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 N.datum.frame.cylinder.volume)) : Prop where
  isNormalLine : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.datum.cuts (-1) (by norm_num) a)
    (fun s t : SliceDatum.Label N.unitForm => N.datum.lines (-1) s.term t.term)
    N.datum.conjugateJets N.datum.conjugateLp (range .inr)
    (fun _ _ => complexSigns N.unitForm.jetStructure N.unitForm.lpStructure) σ
  orients (s t : SliceDatum.Label N.unitForm) :
    Orients (hull (N.datum.lines (-1) s.term t.term)) (σ s t)
  sign_eq (B B' : {B // N.datum.term.IsCritical B}) {A : ℝ × N.datum.Slice → FormSpace}
    (hA : A ∈ N.datum.cylinder.withLimits (SliceDatum.limits ⟦B⟧ ⟦B'⟧)) :
    A ∈ N.datum.cylinder.near (fun | .inl _ => B | .inr _ => B') → ∀ {p q : ℕ}
      {S : N.datum.bundle.cylinder.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
        Lp (ImaginaryForm 4) 2 N.datum.frame.cylinder.volume × (Fin q → ℝ)},
      corner S = ((N.datum.family Unit).problem fun _ _ => ()).fieldOperator ((), A) →
        S.IsInvertible → (o (SliceDatum.limits ⟦B⟧ ⟦B'⟧)).sign ⟨((), A), hA⟩ S =
          σ (.inl B') (.inl B) S

end FurtherProofs.InstantonKnot
