/-
Elements of an algebra over `k⟦X⟧` that are `1` modulo `h`.
-/
import Canon.Lemmas.Hadic.Truncation.Tensor
import Canon.Lemmas.Hadic.Exp

/-!
# Elements that are `1` modulo `h`

The reduction `Hadic.Truncation.mk k A 1 : A → A / h A` kills the multiples of `h`, so an element
is `1` plus a multiple of `h` exactly when its class is `1`.  The exponential and the
`q`-exponential of a multiple of `h` are such elements.

## Main results

* `Hadic.mk_one_X_smul`, `Hadic.mk_one_one_add_X_smul`: the classes of `h • y` and of
  `1 + h • y`.
* `Hadic.exists_eq_one_add_X_smul_of_mk_one`: an element of class `1` is `1 + h • y`.
* `Hadic.mk_one_exp_X_smul`, `Hadic.mk_one_qExp_X_smul`: the exponential and the
  `q`-exponential of `h • y` have the class `1`.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- A multiple of `h` is `0` modulo `h`. -/
theorem mk_one_X_smul (y : A) : Truncation.mk k A 1 ((X : k⟦X⟧) • y) = 0 := by
  have h := Truncation.pow_smul k A 1 (Truncation.mk k A 1 y)
  rwa [pow_one, ← map_smul] at h

/-- The class modulo `h` of `1` plus a multiple of `h` is `1`. -/
theorem mk_one_one_add_X_smul (y : A) : Truncation.mk k A 1 (1 + (X : k⟦X⟧) • y) = 1 := by
  rw [map_add, map_one, mk_one_X_smul, add_zero]

/-- An element whose class modulo `h` is `1` is `1` plus a multiple of `h`. -/
theorem exists_eq_one_add_X_smul_of_mk_one {a : A} (h : Truncation.mk k A 1 a = 1) :
    ∃ y : A, a = 1 + (X : k⟦X⟧) • y := by
  have h0 : Truncation.mk k A 1 (a - 1) = 0 := by rw [map_sub, h, map_one, sub_self]
  obtain ⟨y, hy⟩ := (Truncation.mk_eq_zero_iff k).mp h0
  exact ⟨y, by rw [← pow_one (X : k⟦X⟧), hy]; abel⟩

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

/-- The exponential of a multiple of `h` is `1` modulo `h`. -/
theorem mk_one_exp_X_smul [Algebra ℚ k] (y : A) :
    Truncation.mk k A 1 (exp k ((X : k⟦X⟧) • y)) = 1 := by
  rw [map_exp k (Truncation.mk k A 1) ⟨y, rfl⟩, mk_one_X_smul, exp_zero]

/-- The `q`-exponential of a multiple of `h` is `1` modulo `h`, at a base whose numbers `(m)_p!`
are units of `k⟦X⟧`. -/
theorem mk_one_qExp_X_smul (p : k⟦X⟧)
    (hp : ∀ m : ℕ, IsUnit (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p ^ l)) (y : A) :
    Truncation.mk k A 1 (qExp k p ((X : k⟦X⟧) • y)) = 1 := by
  rw [map_qExp k (Truncation.mk k A 1) p hp ⟨y, rfl⟩, mk_one_X_smul, qExp_zero]

end Hadic
