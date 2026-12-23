/-
The criterion for equivalences in the coefficients of the idempotents.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.ChordFree
import Canon.Lemmas.FloerTheory.BorderedUniqueness.SplitQuotient

/-!
# The criterion over the field with two elements

The coefficient of the idempotent of the first generator turns the matrices of the projection to
the two idempotent lines into matrices over the field with two elements that respect idempotents.

## Main definitions

* `FloerTheory.BorderedUniqueness.unitMatrix`: the coefficients at the idempotents.

## Main results

* `FloerTheory.BorderedUniqueness.isHomotopyEquivalent_of_unitMatrix`: the criterion.
-/

noncomputable section

namespace FloerTheory.BorderedUniqueness

open BorderedFloer BorderedFloer.CurveClassification Matrix TorusAlgebra

variable {G G' G'' : Type*} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G']
  [Fintype G''] [DecidableEq G''] {N : TypeD G} {N' : TypeD G'}

/-- The coefficient at the idempotent of the row. -/
def unitMatrix (s : G → ZMod 2) (f : Matrix G G' TorusAlgebra) : Matrix G G' (ZMod 2) :=
  fun x y => if s x = 0 then e₀ (f x y) else e₁ (f x y)

/-- A matrix over the field placed on the idempotent line of the row. -/
def onLine (s : G → ZMod 2) (m : Matrix G G' (ZMod 2)) : Matrix G G' (ZMod 2 × ZMod 2) :=
  fun x y => if s x = 0 then (m x y, 0) else (0, m x y)

omit [Fintype G] [DecidableEq G] [DecidableEq G'] [Fintype G''] [DecidableEq G''] in
/-- Placing on lines respects products of matrices that respect idempotents. -/
theorem onLine_mul {s : G → ZMod 2} {t : G' → ZMod 2} {m : Matrix G G' (ZMod 2)}
    {n : Matrix G' G'' (ZMod 2)} (hm : IsIdemCompatible s t m) :
    onLine s (m * n) = onLine s m * onLine t n := by
  ext1 x z
  have h : ∀ y, onLine s m x y * onLine t n y z =
      if s x = 0 then (m x y * n y z, 0) else (0, m x y * n y z) := fun y => by
    by_cases hy : s x = t y
    · simp only [onLine, ← hy]
      split_ifs <;> simp
    · simp only [onLine, hm x y hy, zero_mul]
      split_ifs <;> simp
  simp only [Matrix.mul_apply, h]
  simp only [onLine, Matrix.mul_apply]
  split_ifs <;> refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]

omit [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G'] in
/-- Placing on lines respects sums. -/
theorem onLine_add (s : G → ZMod 2) (m n : Matrix G G' (ZMod 2)) :
    onLine s (m + n) = onLine s m + onLine s n := by
  ext1 x y
  simp only [onLine, Matrix.add_apply]
  split_ifs <;> simp

/-- The projection of a compatible matrix lies on the lines of the rows. -/
theorem map_chordFree_eq_onLine {f : Matrix G G' TorusAlgebra} (hf : N.IsCompatible N' f) :
    f.map chordFree = onLine N.idem (unitMatrix N.idem f) := by
  ext1 x y
  have hz : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  simp only [Matrix.map_apply, onLine, unitMatrix]
  rcases hz (N.idem x) with hx | hx <;> simp only [hx, one_ne_zero, if_true, if_false]
  · exact Prod.ext rfl (coe_apply_eq_zero_of_isCompatible hf (k := 1) (l := 1) fun h => by
      simp [hx, sideIdem] at h)
  · exact Prod.ext (coe_apply_eq_zero_of_isCompatible hf (k := 0) (l := 0) fun h => by
      simp [hx, sideIdem] at h) rfl

omit [Fintype G'] [DecidableEq G'] in
/-- The identity lies on the lines. -/
theorem onLine_one (N : TypeD G) :
    onLine N.idem (1 : Matrix G G (ZMod 2)) = N.idMatrix.map chordFree := by
  ext1 x y
  simp only [onLine, TypeD.idMatrix, Matrix.map_apply, Matrix.diagonal_apply, Matrix.one_apply]
  obtain rfl | hxy := eq_or_ne x y
  · rcases eq_or_ne (N.idem x) 0 with hx | hx <;> simp [hx, ι] <;> rfl
  · simp [hxy]

/-- **The criterion.**  A morphism commuting with the structures whose coefficients at the
idempotents give a homotopy equivalence of those complexes is a homotopy equivalence. -/
theorem isHomotopyEquivalent_of_unitMatrix {c : Matrix G G' TorusAlgebra}
    (hc : N.IsCompatible N' c) (hcyc : N.δ * c = c * N'.δ)
    (h : IsMatrixEquivalence N.idem (unitMatrix N.idem N.δ) N'.idem (unitMatrix N'.idem N'.δ)
      (unitMatrix N.idem c)) :
    N.IsHomotopyEquivalent N' := by
  obtain ⟨hm, -, K, h, k, hK, hh, hk, cK, e₁, e₂⟩ := h
  have hδ : IsIdemCompatible N.idem N.idem (unitMatrix N.idem N.δ) := fun x y hxy => by
    simp only [unitMatrix]
    split_ifs with hx
    · exact coe_apply_eq_zero_of_isCompatible isCompatible_δ (k := 0) (l := 0) fun h' => hxy
        (h'.1.trans h'.2.symm)
    · exact coe_apply_eq_zero_of_isCompatible isCompatible_δ (k := 1) (l := 1) fun h' => hxy
        (h'.1.trans h'.2.symm)
  have hδ' : IsIdemCompatible N'.idem N'.idem (unitMatrix N'.idem N'.δ) := fun x y hxy => by
    simp only [unitMatrix]
    split_ifs with hx
    · exact coe_apply_eq_zero_of_isCompatible isCompatible_δ (k := 0) (l := 0) fun h' => hxy
        (h'.1.trans h'.2.symm)
    · exact coe_apply_eq_zero_of_isCompatible isCompatible_δ (k := 1) (l := 1) fun h' => hxy
        (h'.1.trans h'.2.symm)
  refine isHomotopyEquivalent_of_chordFree hc hcyc (L := onLine N'.idem K) (h := onLine N.idem h)
    (k := onLine N'.idem k) ?_ ?_ ?_
  all_goals
    simp only [map_chordFree_eq_onLine hc, map_chordFree_eq_onLine (isCompatible_δ (N := N)),
      map_chordFree_eq_onLine (isCompatible_δ (N := N')), ← onLine_one]
  · rw [← onLine_mul hδ', ← onLine_mul hK, cK]
  · rw [← onLine_mul hm, ← onLine_mul hδ, ← onLine_mul hh, ← onLine_add, ← onLine_add, e₁]
  · rw [← onLine_mul hK, ← onLine_mul hδ', ← onLine_mul hk, ← onLine_add, ← onLine_add, e₂]

end FloerTheory.BorderedUniqueness

end
