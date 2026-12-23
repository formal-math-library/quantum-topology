import Canon.Bridge.Proofs.CGP.State.SurfaceSum
import Canon.Lemmas.SharedLemmasB.Proofs.DecoratedSurface

/-!
# The empty decorated surface

The marked points of a decorated surface `CGP.DecoratedSurface r` form a set, those of a decorated
surface `Canon.DecoratedSurface r` are numbered.  The map `CGP.DecoratedSurface.toOther` numbers
the points, and `SharedLemmasB.DecoratedSurface.otherEquiv` says that it is a bijection up to the
numbering.  We show that this map carries the empty decorated surface to the empty decorated
surface, and nothing else to it.

## Main results

* `Published.Links.DecoratedSurface.toOther_empty`: the two empty decorated surfaces agree.
* `Published.Links.DecoratedSurface.toOther_eq_empty_iff`: no other surface is carried to the empty
  one.
-/

noncomputable section

namespace Published.Links.DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo]

/-- The empty extended surface carries only one decoration with numbered marked points. -/
theorem eq_empty_of_toExtendedSurface {T : Canon.DecoratedSurface r}
    (h : T.toExtendedSurface = Canon.ExtendedSurface.empty) :
    T = Canon.DecoratedSurface.empty r := by
  obtain ⟨E, n, b, hb, k, p, hv, hi, hn, s, c, u, hu⟩ := T
  obtain rfl : E = Canon.ExtendedSurface.empty := h
  have hE : IsEmpty Canon.ExtendedSurface.empty.surface.carrier := inferInstanceAs (IsEmpty Empty)
  obtain rfl : n = 0 := by
    by_contra h0
    exact hE.false (b ⟨0, Nat.pos_of_ne_zero h0⟩)
  obtain rfl : k = 0 := by
    by_contra h0
    exact hE.false (p ⟨0, Nat.pos_of_ne_zero h0⟩).proj
  obtain rfl : b = Fin.elim0 := Subsingleton.elim _ _
  obtain rfl : p = Fin.elim0 := Subsingleton.elim _ _
  obtain rfl : s = Fin.elim0 := Subsingleton.elim _ _
  obtain rfl : c = Fin.elim0 := Subsingleton.elim _ _
  obtain rfl : u = 0 := Canon.RelativeCohomologyOne.eq_zero_of_isEmpty u
  rfl

/-- The empty decorated surface `CGP.DecoratedSurface.empty` is the empty decorated surface
`Canon.DecoratedSurface.empty`: numbering the marked points carries one to the other. -/
theorem toOther_empty :
    (CGP.DecoratedSurface.empty r).toOther = Canon.DecoratedSurface.empty r :=
  eq_empty_of_toExtendedSurface BordismB.ExtendedSurface.toOther_empty

/-- A decorated surface is carried to the empty one `Canon.DecoratedSurface.empty` exactly when it
is the empty one `CGP.DecoratedSurface.empty`. -/
theorem toOther_eq_empty_iff (S : CGP.DecoratedSurface r) :
    S.toOther = Canon.DecoratedSurface.empty r ↔ S = CGP.DecoratedSurface.empty r := by
  constructor
  · intro h
    rw [← SharedLemmasB.DecoratedSurface.ofOther_toOther S, h, ← toOther_empty,
      SharedLemmasB.DecoratedSurface.ofOther_toOther]
  · rintro rfl
    exact toOther_empty

end Published.Links.DecoratedSurface
