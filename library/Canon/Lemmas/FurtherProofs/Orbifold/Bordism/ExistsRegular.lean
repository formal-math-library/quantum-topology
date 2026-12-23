/-
Regular data on bordisms over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Model
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Parts
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.ExistsRegular

/-!
# Regular data on bordisms over orbifolds

The solutions on a bordism can be counted for suitable perturbations.

## Main result

* `FurtherProofs.Orbifold.Bordism.Model.exists_isRegularOver`: regular data.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

theorem FloerSlice.exists_detects (N : FloerSlice) :
    ∃ 𝓣 : Set (SliceTerm N.datum.bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣 :=
  N.exists_isSmoothTerm_detects.imp fun _ h => ⟨h.1, h.2.2⟩

namespace Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {X : Bordism N N'}

instance (e : ι ⊕ κ) : PreconnectedSpace (slice N N' e).Slice :=
  inferInstanceAs (PreconnectedSpace (Sum.elim N N' e).datum.Slice)

instance (e : ι ⊕ κ) : Finite (slice N N' e).CriticalClass :=
  inferInstanceAs (Finite (Sum.elim N N' e).Generator)

/-- **Regular data** exist on bordisms.  The terms may begin as late on the ends as one likes. -/
theorem Model.exists_isRegularOver [Finite ι] [Finite κ] (m : X.Model) {R : ℝ} (hR : 0 < R) :
    ∃ P : Family m.bundle Unit, P.metric () = 1 ∧ P.IsWithin {x | R ≤ m.ends.time x} ∧
      P.IsSlicedAfter m.ends 0 R ∧ P.IsRegularOver m.ends (fun _ _ => ()) univ 0 :=
  m.ends.exists_isRegularOver (fun _ => m.meetStrata.exists_time_pos)
    (fun e => (Sum.elim N N' e).isRegular) (fun e => (Sum.elim N N' e).exists_detects) hR

end Bordism

end FurtherProofs.Orbifold
