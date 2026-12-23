/-
The maps of a column are fixed by the idempotents of their ends.
-/
import Canon.Lemmas.FoamCategories.Invariance.ColumnCorner

/-!
# Ends of the maps of a column

Every map of `FoamCat.cornerColumn` begins with the idempotent of its source and ends with the
idempotent of its target (`FoamCat.ColumnEnds`, `FoamCat.IsLinearMarked.columnEnds_corner`).
-/

namespace FoamCat

open KLRAlgebra MarkedColumn

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] {a b : k} {P X T : ℕ → A}
  {n p : ℕ}

/-- An element begins with `e` and ends with `f`. -/
def IsBetween (e f x : A) : Prop := e * x = x ∧ x * f = x

/-- Multiples of an element between two others are between them. -/
theorem IsBetween.smul {e f x : A} (h : IsBetween e f x) (r : k) : IsBetween e f (r • x) :=
  ⟨by rw [mul_smul_comm, h.1], by rw [smul_mul_assoc, h.2]⟩

variable (P X T) in
/-- The ends of the seven maps of a column. -/
structure ColumnEnds (p : ℕ) (M : MergedColumn A) : Prop where
  cross : IsBetween (kIdem P X T 0 2 p) (kIdem P X T 1 2 p) M.cross
  low : IsBetween (kIdem P X T 0 1 (p + 1)) (kIdem P X T (p + 1) 0 (p + 1)) M.low
  projA : IsBetween (kIdem P X T 0 2 p) (kIdem P X T 0 1 (p + 1)) M.projA
  projB : IsBetween (kIdem P X T 1 2 p) (kIdem P X T (p + 1) 0 (p + 1)) M.projB
  inclA : IsBetween (kIdem P X T 0 1 (p + 1)) (kIdem P X T 0 2 p) M.inclA
  inclB : IsBetween (kIdem P X T (p + 1) 0 (p + 1)) (kIdem P X T 1 2 p) M.inclB
  back : IsBetween (kIdem P X T 1 2 p) (kIdem P X T 0 2 p) M.back

namespace IsLinearMarked

variable (h : IsLinearMarked a b P X T n)

include h

/-- A corner map of an element fixed on both sides is between the idempotents. -/
theorem isBetween_cornerMap {j lo N j' lo' N' : ℕ} (hj : j < n) (hN : lo + N ≤ n)
    (hjb : j < lo ∨ lo + N ≤ j) (hj' : j' < n) (hN' : lo' + N' ≤ n)
    (hjb' : j' < lo' ∨ lo' + N' ≤ j') {x : A} (h1 : P j * blockIdem X T lo N * x = x)
    (h2 : x * (P j' * blockIdem X T lo' N') = x) :
    IsBetween (kIdem P X T j lo N) (kIdem P X T j' lo' N') (cornerMap X T lo N lo' N' x) :=
  ⟨h.kIdem_mul_cornerMap hj hN hjb h1, h.cornerMap_mul_kIdem hj' hN' hjb' h2⟩

end IsLinearMarked

/-- **The ends of a column.** -/
theorem IsLinearMarked.columnEnds_corner {u : kˣ} (h : IsLinearMarked (-(u : k)) b P X T n)
    (hn : p + 2 ≤ n) : ColumnEnds P X T p (cornerColumn b P X T u p) where
  cross := h.isBetween_cornerMap (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (mul_eq_self_of_idem (h.idA_mul_self hn) _) (h.crossAB_mul_idB hn)
  low := h.isBetween_cornerMap (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (mul_eq_self_of_idem (h.idL_mul_self hn) _) (h.crossLW_mul_idW hn)
  projA := h.isBetween_cornerMap (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (mul_eq_self_of_idem (h.idA_mul_self hn) _) (h.projA_mul_idL hn)
  projB := h.isBetween_cornerMap (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (mul_eq_self_of_idem (h.idB_mul_self hn) _) (h.projB_mul_idW hn)
  inclA := (h.isBetween_cornerMap (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (mul_eq_self_of_idem (h.idL_mul_self hn) _) (h.inclA_mul_idA hn)).smul _
  inclB := (h.isBetween_cornerMap (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (mul_eq_self_of_idem (h.idW_mul_self hn) _) (h.inclB_mul_idB hn)).smul _
  back := (h.isBetween_cornerMap (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by
      obtain _ | m := p
      · simp [MarkedColumn.htpy]
      · rw [MarkedColumn.htpy, mul_neg, ← mul_assoc, ← idB, h.idB_mul_self hn])
    (h.htpy_mul_idA hn)).smul _

end FoamCat
