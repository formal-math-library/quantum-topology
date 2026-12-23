/-
Diagonals carried along maps up to homotopies that lower no marked degree.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel

/-!
# Diagonals carried along marked maps

A complex on a basis has a degree and marked degrees at each element.  A diagonal is carried to
another along a map if the two differ on it by the boundary of a homotopy that lowers no marked
degree.  This composes.  Where the degree is the sum of the marked ones, such a homotopy is zero,
so the map commutes with the diagonals exactly and keeps every marked degree.

* `FloerLinks.Sweep.MarkedComplex`, `FloerLinks.Sweep.IsMarkedMap`.
* `FloerLinks.Sweep.SlidesTo`: one diagonal is carried to another; `SlidesTo.trans`.
* `FloerLinks.Sweep.SlidesTo.eq_of_ne_zero`: the diagonals agree along the entries.
-/

namespace FloerLinks.Sweep

open Matrix

variable {K α : Type*} [CommRing K]

/-- A complex on a basis with a degree and marked degrees. -/
structure MarkedComplex (K α n : Type*) where
  /-- The degree. -/
  degree : n → ℤ
  /-- The marked degrees. -/
  mark : α → n → ℤ
  /-- The differential, acting on rows. -/
  boundary : Matrix n n K

variable {n n' n'' : Type*} [Fintype n] [Fintype n'] [Fintype n''] [DecidableEq n] [DecidableEq n']
  [DecidableEq n''] {C : MarkedComplex K α n} {C' : MarkedComplex K α n'}
  {C'' : MarkedComplex K α n''}

/-- No entry lowers a marked degree. -/
def LowersNoMark (C : MarkedComplex K α n) (C' : MarkedComplex K α n') (F : Matrix n n' K) :
    Prop :=
  ∀ x y, F x y ≠ 0 → ∀ a, C.mark a x ≤ C'.mark a y

/-- A chain map of degree zero that lowers no marked degree. -/
structure IsMarkedMap (C : MarkedComplex K α n) (C' : MarkedComplex K α n') (F : Matrix n n' K) :
    Prop where
  /-- It commutes with the differentials. -/
  comm : F * C'.boundary = C.boundary * F
  /-- It keeps the degree. -/
  degree : ∀ x y, F x y ≠ 0 → C'.degree y = C.degree x
  /-- It lowers no marked degree. -/
  mark : LowersNoMark C C' F

/-- A map of degree minus one that lowers no marked degree. -/
structure IsMarkedHomotopy (C : MarkedComplex K α n) (C' : MarkedComplex K α n')
    (H : Matrix n n' K) : Prop where
  /-- It lowers the degree by one. -/
  degree : ∀ x y, H x y ≠ 0 → C'.degree y + 1 = C.degree x
  /-- It lowers no marked degree. -/
  mark : LowersNoMark C C' H

omit [Fintype n] [Fintype n''] [DecidableEq n] [DecidableEq n'] [DecidableEq n''] in
/-- An entry of a product comes from entries of the factors. -/
theorem exists_of_mul_ne_zero {F : Matrix n n' K} {G : Matrix n' n'' K} {x : n} {z : n''}
    (h : (F * G) x z ≠ 0) : ∃ y, F x y ≠ 0 ∧ G y z ≠ 0 := by
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨y, left_ne_zero_of_mul hy, right_ne_zero_of_mul hy⟩

omit [Fintype n] [Fintype n''] [DecidableEq n] [DecidableEq n'] [DecidableEq n''] in
/-- Products lower no marked degree. -/
theorem LowersNoMark.mul {F : Matrix n n' K} {G : Matrix n' n'' K} (hF : LowersNoMark C C' F)
    (hG : LowersNoMark C' C'' G) : LowersNoMark C C'' (F * G) := fun x z h a => by
  obtain ⟨y, h₁, h₂⟩ := exists_of_mul_ne_zero h
  exact (hF x y h₁ a).trans (hG y z h₂ a)

omit [DecidableEq n] [DecidableEq n'] [DecidableEq n''] in
/-- Composites of marked maps are marked. -/
theorem IsMarkedMap.mul {F : Matrix n n' K} {G : Matrix n' n'' K} (hF : IsMarkedMap C C' F)
    (hG : IsMarkedMap C' C'' G) : IsMarkedMap C C'' (F * G) where
  comm := by rw [Matrix.mul_assoc, hG.comm, ← Matrix.mul_assoc, hF.comm, Matrix.mul_assoc]
  degree x z h := by
    obtain ⟨y, h₁, h₂⟩ := exists_of_mul_ne_zero h
    exact (hG.degree y z h₂).trans (hF.degree x y h₁)
  mark := hF.mark.mul hG.mark

/-- The diagonal `w` is carried to `w'` along `F`. -/
def SlidesTo (C : MarkedComplex K α n) (C' : MarkedComplex K α n') (F : Matrix n n' K)
    (w : n → K) (w' : n' → K) : Prop :=
  ∃ H, IsMarkedHomotopy C C' H ∧
    diagonal w * F = F * diagonal w' + (C.boundary * H + H * C'.boundary)

/-- Diagonals that agree along the entries are carried. -/
theorem slidesTo_of_agree {F : Matrix n n' K} {w : n → K} {w' : n' → K}
    (h : ∀ x y, F x y ≠ 0 → w x = w' y) : SlidesTo C C' F w w' := by
  refine ⟨0, ⟨fun x y hne => absurd rfl hne, fun x y hne => absurd rfl hne⟩, ?_⟩
  rw [Matrix.mul_zero, Matrix.zero_mul, add_zero, add_zero]
  ext x y
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hne : F x y = 0
  · rw [hne, mul_zero, zero_mul]
  · rw [h x y hne, mul_comm]

/-- A difference that is a boundary is carried along the identity. -/
theorem slidesTo_one {H : Matrix n n K} (hH : IsMarkedHomotopy C C H) {w w' : n → K}
    (h : C.boundary * H + H * C.boundary = diagonal fun x => w x - w' x) :
    SlidesTo C C 1 w w' :=
  ⟨H, hH, by rw [h, Matrix.mul_one, Matrix.one_mul, Matrix.diagonal_add]; simp⟩

/-- **Carried diagonals compose.** -/
theorem SlidesTo.trans {F : Matrix n n' K} {G : Matrix n' n'' K} (hF : IsMarkedMap C C' F)
    (hG : IsMarkedMap C' C'' G) {w : n → K} {w' : n' → K} {w'' : n'' → K}
    (h : SlidesTo C C' F w w') (h' : SlidesTo C' C'' G w' w'') :
    SlidesTo C C'' (F * G) w w'' := by
  obtain ⟨H, hH, e⟩ := h
  obtain ⟨L, hL, e'⟩ := h'
  refine ⟨F * L + H * G, ⟨fun x z hne => ?_, fun x z hne a => ?_⟩, ?_⟩
  · by_cases h₁ : (F * L) x z = 0
    · obtain ⟨y, hy, hy'⟩ := exists_of_mul_ne_zero (F := H) (G := G) (x := x) (z := z)
        fun h₂ => hne (by rw [Matrix.add_apply, h₁, h₂, add_zero])
      exact (congrArg (· + 1) (hG.degree y z hy')).trans (hH.degree x y hy)
    · obtain ⟨y, hy, hy'⟩ := exists_of_mul_ne_zero h₁
      exact (hL.degree y z hy').trans (hF.degree x y hy)
  · by_cases h₁ : (F * L) x z = 0
    · exact (hH.mark.mul hG.mark) x z
        (fun h₂ => hne (by rw [Matrix.add_apply, h₁, h₂, add_zero])) a
    · exact (hF.mark.mul hL.mark) x z h₁ a
  · rw [← Matrix.mul_assoc, e, Matrix.add_mul, Matrix.mul_assoc, e', Matrix.mul_add,
      ← Matrix.mul_assoc F G, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc F C'.boundary L,
      hF.comm, Matrix.mul_assoc H C'.boundary G, ← hG.comm]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel

variable [Fintype α]

omit [DecidableEq n] [DecidableEq n'] in
/-- **The ends.**  Where the degree is the sum of the marked degrees, a marked map keeps each of
them along its entries. -/
theorem IsMarkedMap.mark_eq {F : Matrix n n' K} (hF : IsMarkedMap C C' F)
    (hC : ∀ x, C.degree x = ∑ a, C.mark a x) (hC' : ∀ y, C'.degree y = ∑ a, C'.mark a y)
    {x : n} {y : n'} (h : F x y ≠ 0) (a : α) : C.mark a x = C'.mark a y := by
  have e := hF.degree x y h
  rw [hC, hC', eq_comm, Finset.sum_eq_sum_iff_of_le fun b _ => hF.mark x y h b] at e
  exact e a (Finset.mem_univ a)

/-- **The ends.**  Where the degree is the sum of the marked degrees, carried diagonals agree
along the entries, if there are no zero divisors. -/
theorem SlidesTo.eq_of_ne_zero [NoZeroDivisors K] {F : Matrix n n' K} {w : n → K} {w' : n' → K}
    (h : SlidesTo C C' F w w') (hC : ∀ x, C.degree x = ∑ a, C.mark a x)
    (hC' : ∀ y, C'.degree y = ∑ a, C'.mark a y) {x : n} {y : n'} (hne : F x y ≠ 0) :
    w x = w' y := by
  obtain ⟨H, hH, e⟩ := h
  have h0 : H = 0 := by
    ext a b
    by_contra hab
    have := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => hH.mark a b hab m
    rw [← hC, ← hC', ← hH.degree a b hab] at this
    omega
  rw [h0, Matrix.mul_zero, Matrix.zero_mul, add_zero, add_zero] at e
  have exy := congrFun (congrFun e x) y
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (F x y)] at exy
  exact mul_right_cancel₀ hne exy

end FloerLinks.Sweep
