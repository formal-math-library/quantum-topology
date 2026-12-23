import Canon.Lemmas.Coxeter.Deligne.RootSign
import Canon.Published3.Coxeter.Root

/-!
# The roots of a Coxeter group

The official root `Published3.Coxeter.root M w s` is `w e_s`. The root of
`Canon.Lemmas.Coxeter.Deligne.RootSign`, which is used for the action on the dual representation, is
`w⁻¹ e_s`. So the two differ by the inverse of the group element, and the sets of the roots are the
same.

## Main results

* `Published3.Links.CoxeterRoot.root_eq`: the root of `w` is the official root of `w⁻¹`.
* `Published3.Links.CoxeterRoot.range_root`: the roots are the official root system.
-/

namespace Published3.Links.CoxeterRoot

variable {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)

/-- **The roots agree up to the inverse.** The root of `w` and `s` for the dual representation is
the official root of `w⁻¹` and `s`. -/
theorem root_eq (w : M.Group) (s : B) : M.root w s = Coxeter.root M w⁻¹ s := by
  unfold CoxeterMatrix.root Coxeter.root
  congr!

/-- **The root systems agree.** The roots for the dual representation are the official roots. -/
theorem range_root : Set.range (fun p : M.Group × B => M.root p.1 p.2) = Coxeter.rootSystem M := by
  ext f
  constructor
  · rintro ⟨⟨w, s⟩, rfl⟩
    exact ⟨w⁻¹, s, (root_eq M w s).symm⟩
  · rintro ⟨w, s, rfl⟩
    exact ⟨(w⁻¹, s), (root_eq M w⁻¹ s).trans (by rw [inv_inv])⟩

end Published3.Links.CoxeterRoot
