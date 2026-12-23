/-
Regular data on bordisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Parts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.RegularSlice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.ExistsRegular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.CountableTerms

/-!
# Regular data on bordisms

The solutions on a bordism can be counted for suitable perturbations.

## Main results

* `FurtherProofs.InstantonKnot.FloerSlice.exists_isSmoothTerm_detects`: slice terms which detect
  one-forms.
* `FurtherProofs.InstantonKnot.Bordism.Model.exists_isRegularOver`: regular data.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Countably many smooth slice terms** detect the coclosed one-forms. -/
theorem FloerSlice.exists_isSmoothTerm_detects (N : FloerSlice) :
    ∃ 𝓣 : Set (SliceTerm N.datum.bundle),
      𝓣.Countable ∧ (∀ S ∈ 𝓣, S.IsSmoothTerm) ∧ SliceTerm.Detects 𝓣 := by
  let := borel N.Space
  have : BorelSpace N.Space := ⟨rfl⟩
  have : ConnectedSpace N.Space := N.marked.connectedSpace
  obtain ⟨e⟩ := N.nonempty_orientedFrame
  exact Official.exists_countable_sliceTerm N.data.metric N.data.isOriented
    (fun i => (N.data.isPositive i).1) e N.marked.isTransverseCurve N.reference.spin
      N.reference.isConnection

theorem FloerSlice.exists_detects (N : FloerSlice) :
    ∃ 𝓣 : Set (SliceTerm N.datum.bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣 :=
  N.exists_isSmoothTerm_detects.imp fun _ h => ⟨h.1, h.2.2⟩

namespace Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {X : Bordism N N'}

instance (e : ι ⊕ κ) : PreconnectedSpace (slice N N' e).Slice :=
  inferInstanceAs (PreconnectedSpace (Sum.elim N N' e).datum.Slice)

instance (e : ι ⊕ κ) : Finite (slice N N' e).CriticalClass :=
  (Sum.elim N N' e).finite_criticalClass

/-- **Regular data** exist on bordisms.  The terms may begin as late on the ends as one likes. -/
theorem Model.exists_isRegularOver [Finite ι] [Finite κ] (m : X.Model) {R : ℝ} (hR : 0 < R) :
    ∃ P : Family m.bundle Unit, P.metric () = 1 ∧ P.IsWithin {x | R ≤ m.ends.time x} ∧
      P.IsSlicedAfter m.ends 0 R ∧ P.IsRegularOver m.ends (fun _ _ => ()) univ 0 :=
  m.ends.exists_isRegularOver (fun _ => m.exists_time_pos) (fun e => (Sum.elim N N' e).isRegular)
    (fun e => (Sum.elim N N' e).exists_detects) hR

end Bordism

end FurtherProofs.InstantonKnot
