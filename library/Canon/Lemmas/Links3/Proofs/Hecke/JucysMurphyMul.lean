import Canon.Lemmas.Hecke.Seminormal.JucysMurphyMul
import Canon.Published3.Hecke.JucysMurphy

/-!
# The multiplicative Jucys–Murphy elements in the tower of Hecke algebras

The element `HeckeAlgebraB.jmMul a b m` is defined by recursion on the number of strands, in the
Hecke algebra on `m + 1` strands. It is the element `Published3.heckeJucysMurphy` of the last
strand, and carried to more strands it is the element of the same strand.
-/

namespace Published3.Links.HeckeJucysMurphyMul

open HeckeAlgebraB

variable {R : Type*} [CommRing R] (a b : R)

/-- The recursion `L_(i+1) = T_i L_i T_i` in a fixed number of strands. -/
theorem heckeJucysMurphy_succ {n i : ℕ} (h : i + 1 < n) :
    heckeJucysMurphy a b (⟨i + 1, h⟩ : Fin n) =
      T a b ⟨i, Nat.lt_sub_of_add_lt h⟩ * heckeJucysMurphy a b (⟨i, Nat.lt_of_succ_lt h⟩ : Fin n) *
        T a b ⟨i, Nat.lt_sub_of_add_lt h⟩ := by
  simp [heckeJucysMurphy, List.finRange_succ_last, Function.comp_def, mul_assoc]
  rfl

/-- The recursively defined element, carried to `n` strands, is the Jucys–Murphy element of the
strand `i` in the Hecke algebra on `n` strands. -/
theorem incl_jmMul {n : ℕ} (i : Fin n) :
    incl a b i.isLt (jmMul a b i) = heckeJucysMurphy a b i := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => simp [heckeJucysMurphy]
  | succ i ih =>
    rw [heckeJucysMurphy_succ, ← ih, jmMul_succ, map_mul, map_mul, incl_T, incl_incl]
    rfl

/-- **The recursively defined element is the Jucys–Murphy element of the last strand.** -/
theorem jmMul_eq_heckeJucysMurphy (m : ℕ) :
    jmMul a b m = heckeJucysMurphy a b (Fin.last m) :=
  (incl_refl_apply a b (m + 1) _).symm.trans (incl_jmMul a b (Fin.last m))

end Published3.Links.HeckeJucysMurphyMul
