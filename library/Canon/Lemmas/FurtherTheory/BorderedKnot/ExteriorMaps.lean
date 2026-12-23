/-
Maps between modules over the exterior algebra in one generator.
-/
import Canon.Lemmas.FurtherTheory.BorderedKnot.ExteriorModules

/-!
# Maps over an exterior algebra

Maps between the generators of two modules of `FurtherTheory.ExteriorModules` that read lists of
inputs are families of matrices.  The terms of a composite and of a differential are computed with
these matrices.

## Main definitions

* `FurtherTheory.ExteriorModules.maps`: the maps with given matrices.

## Main results

* `FurtherTheory.ExteriorModules.sum_maps`: the terms of a composite.
* `FurtherTheory.ExteriorModules.differential_maps`: the terms of a differential that are not
  composites.
* `FurtherTheory.ExteriorModules.graded_maps_iff`: the gradings.
* `FurtherTheory.ExteriorModules.differential_powers`: the differential of maps with at most one
  input.
-/

namespace FurtherTheory.ExteriorModules

open BorderedKnot SliceAlgebra DAOperations

variable {n n' n'' : ℕ}

/-- The maps with the given matrices. -/
noncomputable def maps (P : Words n n') (x : Fin n) (as : List (PureElement 1 0 {1})) (y : Fin n') :
    SliceAlgebra 0 0 ∅ :=
  P (word as) x y • 1

/-- The value on the inputs that a word spells. -/
theorem maps_apply (P : Words n n') (x : Fin n) (w : List Bool) (y : Fin n') :
    maps P x (w.map letter) y = P w x y • 1 := by
  rw [maps, word_map]

/-- Different matrices give different maps. -/
theorem maps_injective : Function.Injective (maps : Words n n' → _) := fun P Q h =>
  funext fun w => Matrix.ext fun x y => by
    have e := congrArg (coeff · (PureElement.idem ⟨∅, by decide⟩))
      (congrFun (congrFun (congrFun h x) (w.map letter)) y)
    simpa only [maps_apply, coeff_smul_one] using e

/-- All maps are given by matrices. -/
theorem exists_maps (f : Fin n → List (PureElement 1 0 {1}) → Fin n' → SliceAlgebra 0 0 ∅) :
    ∃ P, f = maps P := by
  refine ⟨fun w x y => coeff (f x (w.map letter) y) (PureElement.idem ⟨∅, by decide⟩), ?_⟩
  refine funext fun x => funext fun as => funext fun y => ?_
  obtain ⟨w, rfl⟩ := exists_word as
  exact ((maps_apply _ x w y).trans (coeff_smul_one_eq _ _)).symm

/-- The maps of the zero matrices. -/
theorem maps_zero : maps (0 : Words n n') = 0 :=
  funext fun _ => funext fun _ => funext fun _ => zero_smul _ _

/-- They have no coefficients. -/
theorem coeff_maps_zero (x : Fin n) (as : List (PureElement 1 0 {1})) (y : Fin n')
    (b : PureElement 0 0 ∅) : coeff (maps (0 : Words n n') x as y) b = 0 :=
  congrArg (coeff · b) (zero_smul (ZMod 2) (1 : SliceAlgebra 0 0 ∅))

/-- Differences of maps. -/
theorem maps_sub (P Q : Words n n') : maps P - maps Q = maps (P - Q) :=
  funext fun _ => funext fun _ => funext fun _ => (sub_smul _ _ _).symm

/-- The terms of a composite. -/
theorem sum_maps (P : Words n n') (Q : Words n' n'') (x : Fin n)
    (as : List (PureElement 1 0 {1})) (y : Fin n'') :
    ∑ j ∈ Finset.range (as.length + 1), ∑ z : Fin n', maps P x (as.take j) z *
      maps Q z (as.drop j) y = maps (conv P Q) x as y := by
  obtain ⟨w, rfl⟩ := exists_word as
  rw [maps_apply]
  exact sum_conv P Q w x y

/-- The terms of a differential that are not composites. -/
theorem differential_maps (P : Words n n') (x : Fin n) (as : List (PureElement 1 0 {1}))
    (y : Fin n') : SliceAlgebra.differential (maps P x as y) +
      (∑ j : Fin as.length, extend (fun b => maps P x (as.set (j : ℕ) b) y)
        (SliceAlgebra.differential (basisElem as[(j : ℕ)]))) +
      (∑ j : Fin (as.length - 1),
        extend (fun b => maps P x (as.take (j : ℕ) ++ b :: as.drop ((j : ℕ) + 2)) y)
          (basisElem (as[(j : ℕ)]'(by omega)) * basisElem (as[(j : ℕ) + 1]'(by omega)))) =
      maps (contract P) x as y := by
  obtain ⟨w, rfl⟩ := exists_word as
  have h1 : ∀ p : PureElement 1 0 {1}, SliceAlgebra.differential (basisElem p) = 0 := fun p => by
    obtain ⟨b, rfl⟩ := exists_letter p
    exact differential_letter b
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (EmptyLine.differential_smul_one _)
    (Finset.sum_eq_zero fun j _ => by rw [h1, map_zero])) (sum_contract P w x y)).trans ?_
  rw [zero_add, zero_add, maps_apply]

/-- The matrices of the identity. -/
def one (n : ℕ) : Words n n := powers 1 0 0

/-- The identity reads nothing. -/
theorem one_of_ne {w : List Bool} (h : w ≠ []) : one n w = 0 := by
  unfold one powers
  split <;> simp_all

/-- The identity is neutral on the right. -/
theorem conv_one (P : Words n n') : conv P (one n') = P := by
  refine funext fun w => (Finset.sum_eq_single w.length (fun j hj hne => ?_) (by simp)).trans ?_
  · rw [one_of_ne, Matrix.mul_zero]
    rw [Ne, List.drop_eq_nil_iff]
    have := Finset.mem_range.1 hj
    omega
  · rw [List.take_length, List.drop_length]
    exact Matrix.mul_one _

/-- The identity is neutral on the left. -/
theorem one_conv (P : Words n n') : conv (one n) P = P := by
  refine funext fun w => (Finset.sum_eq_single 0 (fun j hj hne => ?_) (by simp)).trans ?_
  · rw [one_of_ne, Matrix.zero_mul]
    intro h
    rcases List.take_eq_nil_iff.1 h with h | rfl
    · exact hne h
    · exact hne (by simpa using hj)
  · exact Matrix.one_mul _

/-- The identity has no products of neighbours. -/
theorem contract_one : contract (one n) = 0 :=
  funext fun w => Finset.sum_eq_zero fun j _ => by
    split_ifs
    · rfl
    · exact one_of_ne (by simp)

/-- The identity is closed. -/
theorem differential_one (F : Words n n) :
    contract (one n) + (conv F (one n) + conv (one n) F) = 0 := by
  rw [contract_one, conv_one, one_conv, zero_add]
  exact funext fun w => add_self (F w)

/-- The values of the identity. -/
theorem maps_one_self (x : Fin n) (s : IdemState 0 0) :
    maps (one n) x [] x = basisElem (PureElement.idem s) := by
  rw [← EmptyLine.one_eq s, maps]
  simp [word, one, powers]

/-- The identity has no other values. -/
theorem maps_one_of_ne {x : Fin n} {as : List (PureElement 1 0 {1})} {y : Fin n}
    (h : ¬ (as = [] ∧ x = y)) : maps (one n) x as y = 0 := by
  obtain ⟨w, rfl⟩ := exists_word as
  rw [maps_apply]
  by_cases hw : w = []
  · subst hw
    rw [show one n [] x y = 0 from Matrix.one_apply_ne fun e => h ⟨rfl, e⟩, zero_smul]
  · rw [one_of_ne hw]
    exact zero_smul _ _

/-- The gradings of maps in terms of their matrices. -/
theorem graded_maps_iff {M : Fin n → ℤ} {A : Fin n → ℚ} {M' : Fin n' → ℤ} {A' : Fin n' → ℚ}
    (P : Words n n') (e : ℤ) :
    (∀ x as y, ∀ b : PureElement 0 0 ∅, coeff (maps P x as y) b ≠ 0 →
      b.maslov + M' y = M x + (as.map PureElement.maslov).sum + as.length + e ∧
      b.alexander + A' y = A x + (as.map PureElement.alexander).sum) ↔
    ∀ w x y, P w x y ≠ 0 → M' y = M x - w.count true + w.length + e ∧
      A' y = A x - w.count true := by
  constructor
  · intro h w x y hP
    obtain ⟨h1, h2⟩ := h x (w.map letter) y (PureElement.idem ⟨∅, by decide⟩) (by
      rwa [maps_apply, coeff_smul_one])
    rw [(sum_gradings w).1, (PureElement.idem_gradings _).1, zero_add, List.length_map,
      ← sub_eq_add_neg] at h1
    rw [(sum_gradings w).2, (PureElement.idem_gradings _).2.1, zero_add, ← sub_eq_add_neg] at h2
    exact ⟨h1, h2⟩
  · intro h x as y b hb
    obtain ⟨w, rfl⟩ := exists_word as
    rw [maps_apply, coeff_smul_one] at hb
    obtain ⟨h1, h2⟩ := h w x y hb
    refine ⟨?_, ?_⟩
    · rw [(sum_gradings w).1, EmptyLine.eq_idem b ⟨∅, by decide⟩, (PureElement.idem_gradings _).1,
        zero_add, List.length_map, ← sub_eq_add_neg]
      exact h1
    · rw [(sum_gradings w).2, EmptyLine.eq_idem b ⟨∅, by decide⟩, (PureElement.idem_gradings _).2.1,
        zero_add, ← sub_eq_add_neg]
      exact h2

/-- The differential of maps with at most one input between modules without higher operations. -/
theorem differential_powers {d c : Matrix (Fin n) (Fin n) (ZMod 2)}
    {d' c' : Matrix (Fin n') (Fin n') (ZMod 2)} (p q : Matrix (Fin n) (Fin n') (ZMod 2)) :
    contract (powers p q 0) +
        (conv (ops d c 0) (powers p q 0) + conv (powers p q 0) (ops d' c' 0)) =
      powers (d * p + p * d') (c * p + p * c' + (d * q + q * d')) (c * q + q * c') := by
  refine funext fun w => ?_
  match w with
  | [] => simp [contract, conv, ops, powers]
  | [a] =>
    cases a
    · simp [contract, conv, ops, powers, Finset.sum_range_succ, add_self]
    · simp [contract, conv, ops, powers, Finset.sum_range_succ]; abel
  | [a, b] =>
    cases a <;> cases b <;>
      simp [contract, conv, ops, powers, Finset.sum_range_succ, add_self]
  | a :: b :: e :: r =>
    rw [Pi.add_apply, Pi.add_apply, contract_eq_zero (powers_eq_zero p q) _ (by simp),
      conv_eq_zero (ops_zero_eq_zero d c) (powers_eq_zero p q) _ (by simp),
      conv_eq_zero (powers_eq_zero p q) (ops_zero_eq_zero d' c') _ (by simp)]
    simp [powers]

/-- Maps with at most one input are equal when their matrices are. -/
theorem powers_congr {p p' q q' r r' : Matrix (Fin n) (Fin n') (ZMod 2)} (hp : p = p')
    (hq : q = q') (hr : r = r') : powers p q r = powers p' q' r' := by
  rw [hp, hq, hr]

/-- The zero maps. -/
theorem powers_zero : (powers 0 0 0 : Words n n') = 0 := funext fun w => by
  unfold powers
  split <;> rfl

/-- A difference of maps with at most two inputs. -/
theorem powers_sub (p p' q q' r r' : Matrix (Fin n) (Fin n') (ZMod 2)) :
    powers p q r - powers p' q' r' = powers (p - p') (q - q') (r - r') := funext fun w => by
  rw [Pi.sub_apply]
  unfold powers
  split <;> simp

/-- The degree of maps with at most one input. -/
theorem graded_powers {M : Fin n → ℤ} {A : Fin n → ℚ} {M' : Fin n' → ℤ} {A' : Fin n' → ℚ}
    {p q : Matrix (Fin n) (Fin n') (ZMod 2)}
    {e : ℤ}
    (hp : ∀ x y, p x y ≠ 0 → M' y = M x + e ∧ A' y = A x)
    (hq : ∀ x y, q x y ≠ 0 → M' y = M x + e ∧ A' y = A x - 1) (w : List Bool) (x : Fin n)
    (y : Fin n') (h : powers p q 0 w x y ≠ 0) :
    M' y = M x - w.count true + w.length + e ∧ A' y = A x - w.count true := by
  match w with
  | [] => simpa using hp x y h
  | [true] => simpa using hq x y h
  | [false] => exact absurd rfl h
  | _ :: _ :: _ => exact absurd (congrFun (congrFun (powers_eq_zero p q _ (by simp)) x) y) h

end FurtherTheory.ExteriorModules
