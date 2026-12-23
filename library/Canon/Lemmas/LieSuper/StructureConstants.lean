import Canon.LieSuper.Metrized
import Canon.Lemmas.LieSuper.SuperBracket
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.LinearCombination

/-!
# Lie superalgebras from structure constants

A Lie superalgebra with a finite homogeneous basis is given by the parities `p a` of the basis
vectors and the coefficients `C a b c` of the brackets `[e_a, e_b] = ∑ c, C a b c • e_c`.  This
file builds the Lie superalgebra on the space of functions on the index set, and the invariant
forms on it from their Gram matrices.

## Main definitions

* `ComparisonTheorems.BasicClassical.SuperConstants`: parities and structure constants that satisfy the
  laws of a Lie superalgebra.
* `ComparisonTheorems.BasicClassical.SuperConstants.toLieSuperalgebra`: the Lie superalgebra.

## Main statements

* `ComparisonTheorems.BasicClassical.SuperConstants.bracket_single`: the brackets of the basis.
* `ComparisonTheorems.BasicClassical.SuperConstants.isMetrized`: invariant forms from Gram matrices.
-/

namespace ComparisonTheorems.BasicClassical

open Finset

/-- **Structure constants of a Lie superalgebra** with a basis indexed by `ι`: the parities `p a`
of the basis vectors and the coefficients `C a b c` of `e_c` in `[e_a, e_b]`, with the laws of a
Lie superalgebra on the basis. -/
structure SuperConstants (R : Type*) [CommRing R] (ι : Type*) [Fintype ι] where
  /-- The parities of the basis vectors. -/
  p : ι → ZMod 2
  /-- The coefficients of the brackets. -/
  C : ι → ι → ι → R
  /-- The bracket adds parities. -/
  degree : ∀ a b c, p a + p b ≠ p c → C a b c = 0
  /-- The bracket is antisymmetric in the graded sense. -/
  skew : ∀ a b c, C a b c = -((-1 : R) ^ ((p a).val * (p b).val) * C b a c)
  /-- The graded Jacobi identity. -/
  jacobi : ∀ a b c d,
    (-1 : R) ^ ((p c).val * (p a).val) * ∑ m, C b c m * C a m d +
      (-1 : R) ^ ((p b).val * (p c).val) * ∑ m, C a b m * C c m d +
      (-1 : R) ^ ((p a).val * (p b).val) * ∑ m, C c a m * C b m d = 0

namespace SuperConstants

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (S : SuperConstants R ι)

/-- The functions that vanish on the basis vectors whose parity is not `i`. -/
def part (i : ZMod 2) : Submodule R (ι → R) where
  carrier := {x | ∀ a, S.p a ≠ i → x a = 0}
  add_mem' := fun hx hy a ha => by rw [Pi.add_apply, hx a ha, hy a ha, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c x hx a ha => by rw [Pi.smul_apply, hx a ha, smul_zero]

/-- A function is homogeneous of degree `i` when it vanishes on the basis vectors of the other
parity. -/
theorem mem_part {i : ZMod 2} {x : ι → R} : x ∈ S.part i ↔ ∀ a, S.p a ≠ i → x a = 0 :=
  Iff.rfl

/-- Every function is the sum of an even and an odd one, in one way. -/
theorem isCompl_part : IsCompl (S.part 0) (S.part 1) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x h0 h1
    funext a
    by_cases ha : S.p a = 0
    · exact h1 a (by rw [ha]; exact zero_ne_one)
    · exact h0 a ha
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    classical
    refine Submodule.mem_sup.2 ⟨fun a => if S.p a = 0 then x a else 0, fun a ha => if_neg ha,
      fun a => if S.p a = 0 then 0 else x a, fun a ha => if_pos ?_, ?_⟩
    · rcases ZMod.two_eq_zero_or_one (S.p a) with h | h
      · exact h
      · exact absurd h ha
    · funext a
      by_cases ha : S.p a = 0 <;> simp [ha]

/-- The bracket `∑ a b, x a * y b • [e_a, e_b]`. -/
def bracket : (ι → R) →ₗ[R] (ι → R) →ₗ[R] (ι → R) :=
  LinearMap.mk₂ R (fun x y c => ∑ a, ∑ b, x a * y b * S.C a b c)
    (fun x x' y => by
      funext c
      simp only [Pi.add_apply, add_mul, sum_add_distrib])
    (fun r x y => by
      funext c
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc])
    (fun x y y' => by
      funext c
      simp only [Pi.add_apply, mul_add, add_mul, sum_add_distrib])
    (fun r x y => by
      funext c
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring)

/-- The coefficients of the bracket. -/
theorem bracket_apply (x y : ι → R) (c : ι) :
    S.bracket x y c = ∑ a, ∑ b, x a * y b * S.C a b c :=
  rfl

/-- The coefficients of an iterated bracket. -/
theorem bracket_bracket_apply (x y z : ι → R) (d : ι) :
    S.bracket x (S.bracket y z) d =
      ∑ a, ∑ b, ∑ c, x a * y b * z c * ∑ m, S.C b c m * S.C a m d := by
  simp only [bracket_apply]
  refine sum_congr rfl fun a _ => ?_
  calc ∑ m, x a * (∑ b, ∑ c, y b * z c * S.C b c m) * S.C a m d
      = ∑ m, ∑ b, ∑ c, x a * y b * z c * (S.C b c m * S.C a m d) := by
        refine sum_congr rfl fun m _ => ?_
        rw [mul_sum, sum_mul]
        refine sum_congr rfl fun b _ => ?_
        rw [mul_sum, sum_mul]
        exact sum_congr rfl fun c _ => by ring
    _ = ∑ b, ∑ c, ∑ m, x a * y b * z c * (S.C b c m * S.C a m d) := by
        rw [sum_comm]
        exact sum_congr rfl fun b _ => sum_comm
    _ = _ := by simp only [mul_sum]

/-- The **Lie superalgebra with given structure constants**, on the space of functions on the
index set. -/
def toLieSuperalgebra : LieSuperalgebraB R (ι → R) where
  part := S.part
  isCompl := S.isCompl_part
  bracket := S.bracket
  bracket_mem := fun i j x y hx hy c hc => by
    rw [bracket_apply]
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
    by_cases ha : S.p a = i
    · by_cases hb : S.p b = j
      · rw [S.degree a b c (by rw [ha, hb]; exact hc.symm), mul_zero]
      · rw [hy b hb, mul_zero, zero_mul]
    · rw [hx a ha, zero_mul, zero_mul]
  bracket_skew := fun i j x y hx hy => by
    funext c
    rw [Pi.neg_apply, Pi.smul_apply, bracket_apply, bracket_apply, smul_eq_mul, mul_sum,
      sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : S.p a = i
    · by_cases hb : S.p b = j
      · rw [S.skew a b c, ha, hb]
        ring
      · rw [hy b hb]
        ring
    · rw [hx a ha]
      ring
  jacobi := fun i j k x y z hx hy hz => by
    funext d
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, bracket_bracket_apply, Pi.zero_apply]
    have h2 : ∑ c, ∑ a, ∑ b, z c * x a * y b * ∑ m, S.C a b m * S.C c m d =
        ∑ a, ∑ b, ∑ c, x a * y b * z c * ∑ m, S.C a b m * S.C c m d := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring
    have h3 : ∑ b, ∑ c, ∑ a, y b * z c * x a * ∑ m, S.C c a m * S.C b m d =
        ∑ a, ∑ b, ∑ c, x a * y b * z c * ∑ m, S.C c a m * S.C b m d := by
      calc ∑ b, ∑ c, ∑ a, y b * z c * x a * ∑ m, S.C c a m * S.C b m d
          = ∑ b, ∑ a, ∑ c, y b * z c * x a * ∑ m, S.C c a m * S.C b m d :=
            sum_congr rfl fun b _ => sum_comm
        _ = ∑ a, ∑ b, ∑ c, y b * z c * x a * ∑ m, S.C c a m * S.C b m d := sum_comm
        _ = _ := sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring
    rw [h2, h3, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_eq_zero fun a _ => ?_
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_eq_zero fun b _ => ?_
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_eq_zero fun c _ => ?_
    by_cases ha : S.p a = i
    · by_cases hb : S.p b = j
      · by_cases hc : S.p c = k
        · have h := S.jacobi a b c d
          rw [ha, hb, hc] at h
          linear_combination x a * y b * z c * h
        · rw [hz c hc]
          ring
      · rw [hy b hb]
        ring
    · rw [hx a ha]
      ring

/-- The bracket of two basis vectors. -/
theorem bracket_single [DecidableEq ι] (a b : ι) :
    S.toLieSuperalgebra.bracket (Pi.single a 1) (Pi.single b 1) = S.C a b := by
  funext c
  change ∑ a', ∑ b', (Pi.single a (1 : R) : ι → R) a' * (Pi.single b (1 : R) : ι → R) b' *
    S.C a' b' c = _
  rw [sum_eq_single a (fun a' _ h => by simp [Pi.single_eq_of_ne h]) (by simp),
    sum_eq_single b (fun b' _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]
  simp

/-- A basis vector is homogeneous. -/
theorem single_mem_part [DecidableEq ι] (a : ι) (r : R) :
    Pi.single a r ∈ S.toLieSuperalgebra.part (S.p a) := fun b hb => by
  rw [Pi.single_eq_of_ne]
  rintro rfl
  exact hb rfl

/-- **Invariant forms from Gram matrices.** A form is even, supersymmetric and invariant when its
values on the basis are, and non-degenerate when its Gram matrix is invertible. -/
theorem isMetrized [DecidableEq ι] {F : Type*} [Field F] (S : SuperConstants F ι)
    (G : Matrix ι ι F) (hdet : G.det ≠ 0) (heven : ∀ a b, S.p a ≠ S.p b → G a b = 0)
    (hsymm : ∀ a b, G a b = (-1 : F) ^ ((S.p a).val * (S.p b).val) * G b a)
    (hinv : ∀ a b c, ∑ m, S.C a b m * G m c = ∑ m, S.C b c m * G a m) :
    S.toLieSuperalgebra.IsMetrized (Matrix.toBilin' G) where
  nondegenerate := (Matrix.nondegenerate_toBilin'_iff).2 (Matrix.nondegenerate_of_det_ne_zero hdet)
  even := fun x hx y hy => by
    constructor
    · rw [Matrix.toBilin'_apply]
      refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
      by_cases ha : S.p a = 0
      · by_cases hb : S.p b = 1
        · rw [heven a b (by rw [ha, hb]; exact zero_ne_one)]
          ring
        · rw [hy b hb]
          ring
      · rw [hx a ha]
        ring
    · rw [Matrix.toBilin'_apply]
      refine sum_eq_zero fun b _ => sum_eq_zero fun a _ => ?_
      by_cases ha : S.p a = 0
      · by_cases hb : S.p b = 1
        · rw [heven b a (by rw [ha, hb]; exact one_ne_zero)]
          ring
        · rw [hy b hb]
          ring
      · rw [hx a ha]
        ring
  supersymmetric := fun i j x y hx hy => by
    rw [Matrix.toBilin'_apply, Matrix.toBilin'_apply, sum_comm, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : S.p a = i
    · by_cases hb : S.p b = j
      · rw [hsymm a b, ha, hb]
        ring
      · rw [hy b hb]
        ring
    · rw [hx a ha]
      ring
  invariant := fun x y z => by
    rw [Matrix.toBilin'_apply, Matrix.toBilin'_apply]
    have h1 : ∑ m, ∑ c, (∑ a, ∑ b, x a * y b * S.C a b m) * G m c * z c =
        ∑ a, ∑ b, ∑ c, x a * y b * z c * ∑ m, S.C a b m * G m c := by
      calc ∑ m, ∑ c, (∑ a, ∑ b, x a * y b * S.C a b m) * G m c * z c
          = ∑ m, ∑ c, ∑ a, ∑ b, x a * y b * z c * (S.C a b m * G m c) := by
            refine sum_congr rfl fun m _ => sum_congr rfl fun c _ => ?_
            rw [sum_mul, sum_mul]
            refine sum_congr rfl fun a _ => ?_
            rw [sum_mul, sum_mul]
            exact sum_congr rfl fun b _ => by ring
        _ = ∑ c, ∑ a, ∑ b, ∑ m, x a * y b * z c * (S.C a b m * G m c) := by
            rw [sum_comm]
            refine sum_congr rfl fun c _ => ?_
            rw [sum_comm]
            exact sum_congr rfl fun a _ => sum_comm
        _ = ∑ a, ∑ b, ∑ c, ∑ m, x a * y b * z c * (S.C a b m * G m c) := by
            rw [sum_comm]
            exact sum_congr rfl fun a _ => sum_comm
        _ = _ := by simp only [mul_sum]
    have h2 : ∑ a, ∑ m, x a * G a m * (∑ b, ∑ c, y b * z c * S.C b c m) =
        ∑ a, ∑ b, ∑ c, x a * y b * z c * ∑ m, S.C b c m * G a m := by
      refine sum_congr rfl fun a _ => ?_
      calc ∑ m, x a * G a m * (∑ b, ∑ c, y b * z c * S.C b c m)
          = ∑ m, ∑ b, ∑ c, x a * y b * z c * (S.C b c m * G a m) := by
            refine sum_congr rfl fun m _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun b _ => ?_
            rw [mul_sum]
            exact sum_congr rfl fun c _ => by ring
        _ = ∑ b, ∑ c, ∑ m, x a * y b * z c * (S.C b c m * G a m) := by
            rw [sum_comm]
            exact sum_congr rfl fun b _ => sum_comm
        _ = _ := by simp only [mul_sum]
    refine h1.trans (Eq.trans ?_ h2.symm)
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by
      rw [hinv a b c]

end SuperConstants

end ComparisonTheorems.BasicClassical
