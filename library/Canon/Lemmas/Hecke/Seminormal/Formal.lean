import Canon.Lemmas.Hecke.TensorRep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Exchange operators on words with general coefficients

For two coefficient functions `A B : I → I → R` on pairs of letters and two positions `u`, `v`,
the exchange operator `HeckeAlgebraB.Seminormal.xop A B u v` sends a word `f` to
`A (f u) (f v)` times `f` plus `B (f u) (f v)` times the word with the letters at `u` and `v`
exchanged. Operators at disjoint pairs of positions commute. The quadratic relation and the braid
relation hold on a word as soon as the coefficients satisfy two, respectively three, polynomial
identities at the letters of the word (`xop_quadratic_bas`, `xop_braid_bas`).

For a weight function `w : I → k` with values in a field the coefficients
`wA q w a b = (1 + (q - 1) w b) / (w b - w a)` and `wB q w a b = 1 + wA q w a b` satisfy these
identities on letters of distinct weights (`wxop_quadratic_bas`, `wxop_braid_bas`): these are
the coefficients of the seminormal forms of the Hecke algebra with the relation
`T ^ 2 = (q - 1) T + q`, written in the eigenvalues `w` of the additive Jucys–Murphy elements.
-/

namespace HeckeAlgebraB

namespace Seminormal

open TensorRep

section Formal

variable {R : Type*} [CommRing R] {I : Type*} {P : Type*} [DecidableEq P]

/-- The exchange operator at the positions `u`, `v` with coefficient functions `A`, `B`: a word
`f` goes to `A (f u) (f v)` times `f` plus `B (f u) (f v)` times the word with the letters at
`u` and `v` exchanged. -/
noncomputable def xop (A B : I → I → R) (u v : P) : ((P → I) →₀ R) →ₗ[R] ((P → I) →₀ R) :=
  Finsupp.linearCombination R fun f : P → I =>
    A (f u) (f v) • bas f + B (f u) (f v) • bas (f ∘ Equiv.swap u v)

/-- The value of the exchange operator on a basis vector. -/
theorem xop_bas (A B : I → I → R) (u v : P) (f : P → I) :
    xop A B u v (bas f) =
      A (f u) (f v) • bas f + B (f u) (f v) • bas (f ∘ Equiv.swap u v) := by
  simp [xop, bas]

/-- Exchange operators at two disjoint pairs of positions commute. -/
theorem xop_comm (A B : I → I → R) {u v w x : P} (hwu : w ≠ u) (hwv : w ≠ v) (hxu : x ≠ u)
    (hxv : x ≠ v) :
    xop A B u v ∘ₗ xop A B w x = xop A B w x ∘ₗ xop A B u v := by
  apply hom_ext_bas
  intro f
  simp only [LinearMap.comp_apply, xop_bas, map_add, map_smul, Function.comp_apply,
    Equiv.swap_apply_of_ne_of_ne hwu hwv, Equiv.swap_apply_of_ne_of_ne hxu hxv,
    Equiv.swap_apply_of_ne_of_ne hwu.symm hxu.symm, Equiv.swap_apply_of_ne_of_ne hwv.symm hxv.symm,
    comp_swap_comm f hwu hwv hxu hxv]
  module

/-- The quadratic relation `T ^ 2 = a T + b` of an exchange operator on a word, from two
identities between the coefficients at the two letters. -/
theorem xop_quadratic_bas (A B : I → I → R) (a b : R) (u v : P) (f : P → I)
    (h₁ : A (f u) (f v) * A (f u) (f v) + B (f u) (f v) * B (f v) (f u) =
      a * A (f u) (f v) + b)
    (h₂ : B (f u) (f v) * (A (f u) (f v) + A (f v) (f u)) = a * B (f u) (f v)) :
    xop A B u v (xop A B u v (bas f)) = a • xop A B u v (bas f) + b • bas f := by
  simp only [xop_bas, map_add, map_smul, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, comp_swap_swap]
  linear_combination (norm := module) h₁ • bas f + h₂ • bas (f ∘ Equiv.swap u v)

/-- The exchange operator at the first two of three distinct positions, on a word whose letters
at these positions are given. -/
theorem xop_left_put (A B : I → I → R) (f : P → I) {u v : P} (huv : u ≠ v) (w : P)
    (x y z : I) :
    xop A B u v (bas (put f u v w x y z)) =
      A x y • bas (put f u v w x y z) + B x y • bas (put f u v w y x z) := by
  rw [xop_bas, put_swap_left f huv]
  simp [put, huv.symm]

/-- The exchange operator at the last two of three distinct positions, on a word whose letters
at these positions are given. -/
theorem xop_right_put (A B : I → I → R) (f : P → I) {u v w : P} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (x y z : I) :
    xop A B v w (bas (put f u v w x y z)) =
      A y z • bas (put f u v w x y z) + B y z • bas (put f u v w x z y) := by
  rw [xop_bas, put_swap_right f huv huw hvw]
  simp [put, huv.symm, huw.symm, hvw.symm]

/-- The braid relation of the exchange operators at three distinct positions on a word, from
three identities between the coefficients at the three letters. -/
theorem xop_braid_bas (A B : I → I → R) {u v w : P} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (f : P → I)
    (h₀ : A (f u) (f v) * A (f u) (f v) * A (f v) (f w) +
        B (f u) (f v) * A (f u) (f w) * B (f v) (f u) =
      A (f v) (f w) * A (f v) (f w) * A (f u) (f v) +
        B (f v) (f w) * A (f u) (f w) * B (f w) (f v))
    (h₁ : A (f u) (f v) * A (f v) (f w) * B (f u) (f v) +
        B (f u) (f v) * A (f u) (f w) * A (f v) (f u) =
      A (f v) (f w) * B (f u) (f v) * A (f u) (f w))
    (h₂ : A (f u) (f v) * B (f v) (f w) * A (f u) (f w) =
      A (f v) (f w) * A (f u) (f v) * B (f v) (f w) +
        B (f v) (f w) * A (f u) (f w) * A (f w) (f v)) :
    xop A B u v (xop A B v w (xop A B u v (bas f))) =
      xop A B v w (xop A B u v (xop A B v w (bas f))) := by
  rw [← put_self f u v w]
  generalize f u = x at h₀ h₁ h₂ ⊢
  generalize f v = y at h₀ h₁ h₂ ⊢
  generalize f w = z at h₀ h₁ h₂ ⊢
  simp only [xop_left_put _ _ _ huv, xop_right_put _ _ _ huv huw hvw, map_add, map_smul]
  linear_combination (norm := module) h₀ • bas (put f u v w x y z) +
    h₁ • bas (put f u v w y x z) + h₂ • bas (put f u v w x z y)

end Formal

section Weights

variable {k : Type*} [Field k] {I : Type*}

/-- The diagonal coefficient of the seminormal form at a pair of letters with weights `w a`,
`w b`: `(1 + (q - 1) w b) / (w b - w a)`. -/
noncomputable def wA (q : k) (w : I → k) (a b : I) : k := (1 + (q - 1) * w b) / (w b - w a)

/-- The off-diagonal coefficient of the seminormal form at a pair of letters: one more than the
diagonal coefficient. -/
noncomputable def wB (q : k) (w : I → k) (a b : I) : k := 1 + wA q w a b

/-- The off-diagonal coefficient as one fraction. -/
theorem wB_eq (q : k) (w : I → k) {a b : I} (h : w a ≠ w b) :
    wB q w a b = (1 + q * w b - w a) / (w b - w a) := by
  have h' : w b - w a ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  unfold wB wA
  field_simp
  ring

/-- The off-diagonal coefficient vanishes when the weight of the first letter is one more than
`q` times the weight of the second. -/
theorem wB_eq_zero (q : k) (w : I → k) {a b : I} (h : w a = 1 + q * w b) (h' : w a ≠ w b) :
    wB q w a b = 0 := by
  rw [wB_eq q w h', h]
  simp

/-- The two diagonal coefficients at a pair of letters of distinct weights add up to `q - 1`. -/
theorem wA_add_wA (q : k) (w : I → k) {a b : I} (h : w a ≠ w b) :
    wA q w a b + wA q w b a = q - 1 := by
  have h₁ : w b - w a ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have h₂ : w a - w b ≠ 0 := sub_ne_zero.2 h
  unfold wA
  field_simp
  ring

variable {P : Type*} [DecidableEq P]

/-- The quadratic relation `T ^ 2 = (q - 1) T + q` of the exchange operator with the seminormal
coefficients, on a word whose letters at the two positions have distinct weights. -/
theorem wxop_quadratic_bas (q : k) (w : I → k) (u v : P) (f : P → I) (h : w (f u) ≠ w (f v)) :
    xop (wA q w) (wB q w) u v (xop (wA q w) (wB q w) u v (bas f)) =
      (q - 1) • xop (wA q w) (wB q w) u v (bas f) + q • bas f := by
  have h₁ : w (f v) - w (f u) ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have h₂ : w (f u) - w (f v) ≠ 0 := sub_ne_zero.2 h
  apply xop_quadratic_bas
  · unfold wB wA
    field_simp
    ring
  · unfold wB wA
    field_simp
    ring

/-- The braid relation of the exchange operators with the seminormal coefficients, on a word
whose letters at the three positions have pairwise distinct weights. -/
theorem wxop_braid_bas (q : k) (w : I → k) {u v p : P} (huv : u ≠ v) (hup : u ≠ p) (hvp : v ≠ p)
    (f : P → I) (hxy : w (f u) ≠ w (f v)) (hyz : w (f v) ≠ w (f p)) (hxz : w (f u) ≠ w (f p)) :
    xop (wA q w) (wB q w) u v (xop (wA q w) (wB q w) v p (xop (wA q w) (wB q w) u v (bas f))) =
      xop (wA q w) (wB q w) v p
        (xop (wA q w) (wB q w) u v (xop (wA q w) (wB q w) v p (bas f))) := by
  have h₁ : w (f v) - w (f u) ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  have h₂ : w (f u) - w (f v) ≠ 0 := sub_ne_zero.2 hxy
  have h₃ : w (f p) - w (f v) ≠ 0 := sub_ne_zero.2 (Ne.symm hyz)
  have h₄ : w (f v) - w (f p) ≠ 0 := sub_ne_zero.2 hyz
  have h₅ : w (f p) - w (f u) ≠ 0 := sub_ne_zero.2 (Ne.symm hxz)
  have h₆ : w (f u) - w (f p) ≠ 0 := sub_ne_zero.2 hxz
  apply xop_braid_bas _ _ huv hup hvp
  · unfold wB wA
    field_simp
    ring
  · unfold wB wA
    field_simp
    ring
  · unfold wB wA
    field_simp
    ring

end Weights

end Seminormal

end HeckeAlgebraB
