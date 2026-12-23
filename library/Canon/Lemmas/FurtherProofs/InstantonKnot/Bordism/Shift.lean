/-
The degrees of the maps of bordisms modulo two.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Datum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.FormIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndEquation

/-!
# Degrees of bordisms

The dimension of the space of solutions on a bordism with given limits is modulo two the sum of the
degrees of the limits and of a number which belongs to the bordism.  This number is the degree of its
map.

## Main definitions

* `FurtherProofs.InstantonKnot.Bordism.Model.endAt`: the ends of a model.
* `FurtherProofs.InstantonKnot.Bordism.HasShiftFor X ε s`, `HasShift X s`: the map of `X` has the
  degree `s`.
* `FurtherProofs.InstantonKnot.Bordism.HasFormIndex X k`: the index of real one-forms is `k`.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Manifold InstantonFloer.Admissible
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {X : Bordism N N'}

/-- The ends of a model. -/
def Model.endAt (m : X.Model) (e : ι ⊕ κ) : m.frame.End (𝓡 3) := (m.ends.toEnd e).toEnd

/-- The degree modulo two of a class of critical connections at an end. -/
def endParity (N : ι → FloerSlice) (N' : κ → FloerSlice) (e : ι ⊕ κ)
    (x : (slice N N' e).CriticalClass) : ZMod 2 :=
  (Sum.elim N N' e).parity ((Sum.elim N N' e).classEquiv x)

variable (X)

/-- **The index of real one-forms** on the bordism is `k`, for all metrics. -/
def HasFormIndex (k : ℤ) : Prop :=
  letI := borel X.Space
  haveI : BorelSpace X.Space := ⟨rfl⟩
  ∀ m : X.Model, InstantonKnot.HasFormIndex m.endAt k

/-- **The map of the bordism has the degree `s`** modulo two if the generators of the ends have the
degrees `ε`: the index of the linearised equation at each connection which is constant far out is the
sum of the degrees of the limits and of `s`. -/
def HasShiftFor [Fintype ι] [Fintype κ]
    (ε : ∀ e, (Sum.elim N N' e).data.CriticalClass → ZMod 2) (s : ZMod 2) : Prop :=
  letI := borel X.Space
  haveI : BorelSpace X.Space := ⟨rfl⟩
  ∀ (m : X.Model) (P : Perturbation m.bundle) (A : X.Space → FormSpace) (C : ℝ≥0) (R : ℝ)
    (hA : m.bundle.IsConnection A) (hb : ∃ K, ∀ y, ‖A y‖ ≤ K)
    (hC : m.bundle.imaginaryForms.IsEmbedded C) (x : ∀ e, (slice N N' e).CriticalClass),
    (∀ e, (m.ends.toEnd e).IsSliceTermAfter P.toFun R) →
    (∀ e, (m.ends.toEnd e).IsConstantAfter A (x e) R) →
      ((P.sliceDeriv hA hb hC 0).toLinearMap.index : ZMod 2) =
        ∑ e, ε e ((Sum.elim N N' e).classEquiv (x e)) + s

/-- **The map of the bordism has the degree `s`** modulo two, for the degrees of the generators which
belong to the slices. -/
def HasShift [Fintype ι] [Fintype κ] (s : ZMod 2) : Prop :=
  X.HasShiftFor (fun e => (Sum.elim N N' e).parity) s

end FurtherProofs.InstantonKnot.Bordism
