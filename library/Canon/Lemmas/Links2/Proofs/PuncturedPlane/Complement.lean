import Canon.Braid.ErasingStrand
import Canon.Other.Proofs.Lemmas.Topology.Plane.AxisPunctures

/-!
# The plane without points of the real axis

The proofs on the fundamental group of the punctured plane remove the points `0, …, n - 1` of the
axis from the plane, the official punctured plane is that without `1, …, n`. The translation by one
carries one to the other.

## Main results

* `Published2.Links.PuncturedPlane.complement_eq_preimage`: the set of the proofs is the preimage of
  the official one under the translation by one.
* `Published2.Links.PuncturedPlane.complementHomeomorph`: the two spaces are homeomorphic by this
  translation.
-/

namespace Published2.Links.PuncturedPlane

open Braid.ConfigPureBraidGroup (puncturesCompl)
open Canon.AxisPunctures (complement)

/-- A point is none of `0, …, n - 1` exactly when its translate by one is none of `1, …, n`. -/
theorem add_one_mem_puncturesCompl {n : ℕ} {z : ℂ} :
    z + 1 ∈ puncturesCompl n ↔ z ∈ complement n :=
  forall_congr' fun _ => (add_left_inj 1).not.trans eq_comm.not

/-- The complement of the first `n` points of the axis, as the proofs use it, is the preimage of
the official complement of `1, …, n` under the translation by one. -/
theorem complement_eq_preimage (n : ℕ) : complement n = (· + 1) ⁻¹' puncturesCompl n :=
  Set.ext fun _ => add_one_mem_puncturesCompl.symm

/-- The translation by one, from the punctured plane of the proofs to the official one. -/
noncomputable def complementHomeomorph (n : ℕ) :
    complement n ≃ₜ Braid.ConfigPureBraidGroup.PuncturedPlane n :=
  (Homeomorph.addRight (1 : ℂ)).subtype fun _ => add_one_mem_puncturesCompl.symm

/-- The homeomorphism of the two punctured planes is the translation by one. -/
@[simp] theorem complementHomeomorph_apply {n : ℕ} (z : complement n) :
    (complementHomeomorph n z : ℂ) = z + 1 := rfl

end Published2.Links.PuncturedPlane
