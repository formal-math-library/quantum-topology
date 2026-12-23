/-
The shifts and the Jucys–Murphy elements of the algebras of Birman, Wenzl and Murakami.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Constancy.Shift
import Canon.Lemmas.KazhdanWenzl.BCD.Constancy.TraceContinuity
import Canon.Published3.BMW.JucysMurphy
import Canon.Published3.BMW.Shift

/-!
# Shifts and Jucys–Murphy elements

The map `BWMAlgebra.shift`, which places an element on the last strands, is a case of the official
shift, and the elements `TubaWenzl.ParamFamily.jmElt` of the algebras of a continuous family of
parameters are the official Jucys–Murphy elements of the last strands.

## Main results

* `Published3.Links.ShiftedStrands.shift_eq`
* `Published3.Links.ShiftedStrands.jmElt_eq_jucysMurphy`
-/

noncomputable section

namespace Published3.Links.ShiftedStrands

open _root_.BWMAlgebra

section General

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R)

/-- **The shift onto the last strands** is the official shift with no strand after the others. -/
theorem shift_eq (m : ℕ) {n : ℕ} :
    _root_.BWMAlgebra.shift lam δ z m (n := n) =
      Published3.BWMAlgebra.shift lam δ z m (le_refl (m + n)) :=
  rfl

/-- One more strand after the others does not change the Jucys–Murphy elements. -/
theorem ι_jucysMurphy {n : ℕ} (k : Fin (n + 1)) :
    ι (Published3.BWMAlgebra.jucysMurphy lam δ z k) =
      Published3.BWMAlgebra.jucysMurphy lam δ z k.castSucc := by
  induction k using Fin.induction with
  | zero => exact map_zero _
  | succ k ih =>
    have hg := incl_g lam δ z (Nat.le_succ (n + 1)) k
    have he := incl_e lam δ z (Nat.le_succ (n + 1)) k
    change ι (_ * _ * _ + _ * (1 - _)) = _ * _ * _ + _ * (1 - _)
    rw [map_add, map_mul, map_mul, map_mul, map_sub, map_one, hg, he]
    exact congrArg (_ * · * _ + _) ih

end General

variable {k : Type*} [Field k] [TopologicalSpace k] [IsTopologicalRing k] [ContinuousInv₀ k]
  {G : Type*} [TopologicalSpace G] (F : TubaWenzl.ParamFamily k G)

/-- **The elements of a continuous family** are the Jucys–Murphy elements of the last strands. -/
theorem jmElt_eq_jucysMurphy (n : ℕ) :
    F.jmElt n = Published3.BWMAlgebra.jucysMurphy F.rC F.dC (-F.etaC) (Fin.last n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [TubaWenzl.ParamFamily.jmElt, ih, ι_jucysMurphy]
    rfl

end Published3.Links.ShiftedStrands

end
