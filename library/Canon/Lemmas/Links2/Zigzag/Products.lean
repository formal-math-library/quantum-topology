/-
Products with the elements of the basis of the zigzag algebra.
-/
import Canon.Zigzag.Algebra

/-!
# Products with the elements of the basis of the zigzag algebra

The products of an element of the zigzag algebra with an idempotent, a loop or an arrow are written
in the basis, with the coordinates of the element.
-/

universe u

namespace Published2.Zigzag

open ZigzagAlgebra

variable {k : Type u} [CommRing k] {m : ℕ}

/-- The neighbours of a vertex of the chain. -/
abbrev Nbr (i : Fin m) : Type := {j : Fin m // (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j}

private theorem sum_coord {ι : Type*} (s : Finset ι) (f : ι → ZigzagAlgebra k m) :
    (∑ j ∈ s, f j).idem = ∑ j ∈ s, (f j).idem ∧ (∑ j ∈ s, f j).arrow = ∑ j ∈ s, (f j).arrow ∧
      (∑ j ∈ s, f j).loop = ∑ j ∈ s, (f j).loop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The product `a e_i` in the basis. -/
theorem mul_e (a : ZigzagAlgebra k m) (i : Fin m) :
    a * e i = a.idem i • e i + a.loop i • X i +
      ∑ j : Nbr i, a.arrow ⟨(j, i), j.2⟩ • path ⟨(j, i), j.2⟩ := by
  ext p
  · simp [(sum_coord _ _).1, e, X, path, Pi.single_apply]
    grind
  · obtain ⟨⟨l, j⟩, h⟩ := p
    simp only [mul_arrow, ZigzagAlgebra.add_arrow, smul_arrow, (sum_coord _ _).2.1, e, X, path]
    by_cases hj : j = i
    · subst hj
      simp only [Pi.single_eq_same, mul_one, Pi.zero_apply, mul_zero, zero_add, smul_zero,
        Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single ⟨l, h⟩]
      · simp
      · rintro x - hx
        simp [Ne.symm (fun h => hx (Subtype.ext h))]
      · simp
    · simp [hj]
  · simp [(sum_coord _ _).2.2, e, X, path, Pi.single_apply, arrowAt]
    grind

/-- The product `e_i a` in the basis. -/
theorem e_mul (a : ZigzagAlgebra k m) (i : Fin m) :
    e i * a = a.idem i • e i + a.loop i • X i +
      ∑ j : Nbr i, a.arrow ⟨(i, j), j.2.symm⟩ • path ⟨(i, j), j.2.symm⟩ := by
  ext p
  · simp [(sum_coord _ _).1, e, X, path, Pi.single_apply]
    grind
  · obtain ⟨⟨j, l⟩, h⟩ := p
    simp only [mul_arrow, ZigzagAlgebra.add_arrow, smul_arrow, (sum_coord _ _).2.1, e, X, path]
    by_cases hj : j = i
    · subst hj
      simp only [Pi.single_eq_same, one_mul, Pi.zero_apply, zero_mul, add_zero, zero_add, smul_zero,
        Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single ⟨l, h.symm⟩]
      · simp
      · rintro x - hx
        simp [Ne.symm (fun h => hx (Subtype.ext h))]
      · simp
    · simp [hj]
  · simp [(sum_coord _ _).2.2, e, X, path, Pi.single_apply, arrowAt]
    grind

/-- The product `a X_i` in the basis. -/
theorem mul_X (a : ZigzagAlgebra k m) (i : Fin m) : a * X i = a.idem i • X i := by
  ext p <;> simp [X, arrowAt, Pi.single_apply]; grind

/-- The product `X_i a` in the basis. -/
theorem X_mul (a : ZigzagAlgebra k m) (i : Fin m) : X i * a = a.idem i • X i := by
  ext p <;> simp [X, arrowAt, Pi.single_apply]; grind

/-- The product `a (j | i)` in the basis. -/
theorem mul_path (a : ZigzagAlgebra k m) {i : Fin m} (j : Nbr i) :
    a * path ⟨(j, i), j.2⟩ =
      a.idem j • path ⟨(j, i), j.2⟩ + a.arrow ⟨(i, j), j.2.symm⟩ • X i := by
  ext p
  · simp [path, X]
  · simp [path, X, Pi.single_apply]
    grind
  · simp only [mul_loop, path, X, Pi.zero_apply, mul_zero, zero_add, arrowAt]
    rw [Finset.sum_eq_single j.1]
    · simp [Pi.single_apply]
      grind
    · intro l _ hl
      simp [hl]
    · simp

/-- The product `(i | j) a` in the basis. -/
theorem path_mul (a : ZigzagAlgebra k m) {i : Fin m} (j : Nbr i) :
    path ⟨(i, j), j.2.symm⟩ * a =
      a.idem j • path ⟨(i, j), j.2.symm⟩ + a.arrow ⟨(j, i), j.2⟩ • X i := by
  ext p
  · simp [path, X]
  · simp [path, X, Pi.single_apply]
    grind
  · simp only [mul_loop, path, X, Pi.zero_apply, zero_mul, zero_add, add_zero, arrowAt]
    rw [Finset.sum_eq_single j.1]
    · simp [Pi.single_apply]
      grind
    · intro l _ hl
      simp [hl]
    · simp

/-- The idempotent of a vertex. -/
theorem e_mul_self (i : Fin m) : (e i * e i : ZigzagAlgebra k m) = e i := by
  rw [mul_e]
  simp [e]

/-- The loop at `i` ends at `i`. -/
theorem e_mul_X (i : Fin m) : (e i * X i : ZigzagAlgebra k m) = X i := by
  rw [mul_X]
  simp [e]

/-- The loop at `i` starts at `i`. -/
theorem X_mul_e (i : Fin m) : (X i * e i : ZigzagAlgebra k m) = X i := by
  rw [X_mul]
  simp [e]

/-- The arrow `(i | j)` ends at `i`. -/
theorem e_mul_path {i : Fin m} (j : Nbr i) :
    e i * path ⟨(i, j), j.2.symm⟩ = (path ⟨(i, j), j.2.symm⟩ : ZigzagAlgebra k m) := by
  rw [mul_path (i := j.1) (e i) ⟨i, j.2.symm⟩]
  simp [e]

/-- The arrow `(j | i)` starts at `i`. -/
theorem path_mul_e {i : Fin m} (j : Nbr i) :
    path ⟨(j, i), j.2⟩ * e i = (path ⟨(j, i), j.2⟩ : ZigzagAlgebra k m) := by
  rw [path_mul (i := j.1) (e i) ⟨i, j.2.symm⟩]
  simp [e]

end Published2.Zigzag
