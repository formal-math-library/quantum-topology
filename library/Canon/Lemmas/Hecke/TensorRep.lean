import Canon.Hecke.Tower
import Canon.Lemmas.Hecke.Generators
import Canon.Lemmas.Hecke.Rank
import Canon.Lemmas.Hecke.Tower
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Order

/-!
# A tensor-space representation of the Hecke algebra

For a commutative ring `R`, a linearly ordered set `I` of letters and a set `P` of positions, the
free module on words `P → I` carries, for every ordered pair of distinct positions `u`, `v`, an
operator `HeckeAlgebraB.TensorRep.op` that exchanges the letters at `u` and `v` with coefficients
depending on their order.  These operators satisfy the quadratic, braid and far-commutation
relations of the Hecke algebra with parameter `q = s * s`, hence give a representation
`HeckeAlgebraB.TensorRep.rep` of `HeckeAlgebraB R (q - 1) q n` on words of length `n`.

Each letter `a` comes with an eigenvalue `c a`, equal to `q` or to `-1`, of the exchange operator
on a pair of equal letters `a`; letters of the first kind behave like the basis of a symmetric
tensor factor, those of the second kind like an antisymmetric one.

## Coefficients and appending a letter

The file gives formulas for the coefficients of the image of a vector under the exchange
operators, and the compatibility of the representations on words of length `n` and `n + 1`: the
image of the smaller Hecke algebra acts on the first `n` letters, so it commutes with the map
`HeckeAlgebraB.TensorRep.app` appending a fixed letter to every word.

## Faithfulness on words with distinct letters

Over a field, with `s ≠ 0`, let `f₀` be a word of length `n` with distinct letters.  The orbit of
its basis vector under the representation contains the basis vectors of all `n!` rearrangements
of `f₀`, because adjacent transpositions generate the symmetric group and an exchange operator
moves a word with two different letters to the exchanged word up to a combination with the word
itself.  As the Hecke algebra has rank `n!`, the orbit map `x ↦ rep x (bas f₀)` is injective
(`HeckeAlgebraB.TensorRep.orbit_injective`).
-/

namespace HeckeAlgebraB

namespace TensorRep

section Words

variable {R : Type*} [CommRing R] {I : Type*} {P : Type*}

/-- The basis vector of the free module on words attached to a word. -/
noncomputable def bas (f : P → I) : (P → I) →₀ R := Finsupp.single f 1

/-- Two linear maps on the free module on words agree when they agree on basis vectors. -/
theorem hom_ext_bas {M : Type*} [AddCommMonoid M] [Module R M]
    {A B : ((P → I) →₀ R) →ₗ[R] M} (h : ∀ f, A (bas f) = B (bas f)) : A = B :=
  Finsupp.lhom_ext' fun f => LinearMap.ext_ring (h f)

variable [DecidableEq P]

/-- Exchanging the letters at two positions twice gives the word back. -/
theorem comp_swap_swap (f : P → I) (u v : P) : (f ∘ Equiv.swap u v) ∘ Equiv.swap u v = f := by
  funext p
  simp

/-- Exchanges at two disjoint pairs of positions commute. -/
theorem comp_swap_comm (f : P → I) {u v w x : P} (hwu : w ≠ u) (hwv : w ≠ v) (hxu : x ≠ u)
    (hxv : x ≠ v) :
    (f ∘ Equiv.swap w x) ∘ Equiv.swap u v = (f ∘ Equiv.swap u v) ∘ Equiv.swap w x := by
  funext p
  simp only [Function.comp_apply]
  congr 1
  by_cases hpu : p = u
  · subst hpu
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hwv.symm hxv.symm,
      Equiv.swap_apply_of_ne_of_ne hwu.symm hxu.symm, Equiv.swap_apply_left]
  by_cases hpv : p = v
  · subst hpv
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hwu.symm hxu.symm,
      Equiv.swap_apply_of_ne_of_ne hwv.symm hxv.symm, Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne hpu hpv]
  by_cases hpw : p = w
  · subst hpw
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxu hxv]
  by_cases hpx : p = x
  · subst hpx
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hwu hwv]
  rw [Equiv.swap_apply_of_ne_of_ne hpw hpx, Equiv.swap_apply_of_ne_of_ne hpu hpv]

/-- The word obtained from `f` by writing the letters `a`, `b`, `c` at the positions `u`, `v`,
`w`. -/
def put (f : P → I) (u v w : P) (a b c : I) : P → I := fun p =>
  if p = u then a else if p = v then b else if p = w then c else f p

/-- Writing back the letters that a word has at three positions does not change it. -/
theorem put_self (f : P → I) (u v w : P) : put f u v w (f u) (f v) (f w) = f := by
  funext p
  unfold put
  split_ifs with h1 h2 h3 <;> simp_all

/-- Exchanging the first two of three distinct positions exchanges the letters written there. -/
theorem put_swap_left (f : P → I) {u v : P} (huv : u ≠ v) (w : P) (a b c : I) :
    put f u v w a b c ∘ Equiv.swap u v = put f u v w b a c := by
  funext p
  simp only [Function.comp_apply, put]
  by_cases hpu : p = u
  · subst hpu
    simp [huv.symm]
  by_cases hpv : p = v
  · subst hpv
    simp [huv.symm]
  simp [Equiv.swap_apply_of_ne_of_ne hpu hpv, hpu, hpv]

/-- Exchanging the last two of three distinct positions exchanges the letters written there. -/
theorem put_swap_right (f : P → I) {u v w : P} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (a b c : I) : put f u v w a b c ∘ Equiv.swap v w = put f u v w a c b := by
  funext p
  simp only [Function.comp_apply, put]
  by_cases hpv : p = v
  · subst hpv
    simp [huv.symm, huw.symm, hvw.symm]
  by_cases hpw : p = w
  · subst hpw
    simp [huv.symm, huw.symm, hvw.symm]
  by_cases hpu : p = u
  · subst hpu
    simp [Equiv.swap_apply_of_ne_of_ne hpv hpw]
  simp [Equiv.swap_apply_of_ne_of_ne hpv hpw, hpu, hpv, hpw]

end Words

section Operators

variable {R : Type*} [CommRing R] {I : Type*} [LinearOrder I] {P : Type*} [DecidableEq P]

/-- The diagonal coefficient of the exchange operator on a pair of letters. -/
def alpha (q : R) (c : I → R) (a b : I) : R :=
  if a = b then c a else if a < b then 0 else q - 1

/-- The off-diagonal coefficient of the exchange operator on a pair of letters. -/
def beta (s : R) (a b : I) : R := if a = b then 0 else s

/-- On a pair of equal letters the diagonal coefficient is the value of `c` at the letter. -/
theorem alpha_self (q : R) (c : I → R) (a : I) : alpha q c a a = c a := by simp [alpha]

/-- The diagonal coefficient vanishes on an increasing pair of letters. -/
theorem alpha_of_lt (q : R) (c : I → R) {a b : I} (h : a < b) : alpha q c a b = 0 := by
  simp [alpha, h.ne, h]

/-- The diagonal coefficient is `q - 1` on a decreasing pair of letters. -/
theorem alpha_of_gt (q : R) (c : I → R) {a b : I} (h : b < a) : alpha q c a b = q - 1 := by
  simp [alpha, h.ne', h.not_gt]

/-- The off-diagonal coefficient vanishes on a pair of equal letters. -/
theorem beta_self (s : R) (a : I) : beta s a a = 0 := by simp [beta]

/-- The off-diagonal coefficient is `s` on a pair of distinct letters. -/
theorem beta_of_ne (s : R) {a b : I} (h : a ≠ b) : beta s a b = s := by simp [beta, h]

/-- The off-diagonal coefficient is `s` on an increasing pair of letters. -/
theorem beta_of_lt (s : R) {a b : I} (h : a < b) : beta s a b = s := beta_of_ne s h.ne

/-- The off-diagonal coefficient is `s` on a decreasing pair of letters. -/
theorem beta_of_gt (s : R) {a b : I} (h : b < a) : beta s a b = s := beta_of_ne s h.ne'

/-- The off-diagonal coefficient is symmetric in the two letters. -/
theorem beta_comm (s : R) (a b : I) : beta s a b = beta s b a := by
  simp [beta, eq_comm]

/-- The exchange operator for the ordered pair of positions `u`, `v`: on a word with letters
`a` at `u` and `b` at `v` it is `c a` times the word if `a = b`, `s` times the exchanged word if
`a < b`, and `s` times the exchanged word plus `q - 1` times the word if `a > b`. -/
noncomputable def op (q s : R) (c : I → R) (u v : P) :
    ((P → I) →₀ R) →ₗ[R] ((P → I) →₀ R) :=
  Finsupp.linearCombination R fun f : P → I =>
    alpha q c (f u) (f v) • bas f + beta s (f u) (f v) • bas (f ∘ Equiv.swap u v)

/-- The value of the exchange operator on a basis vector. -/
theorem op_bas (q s : R) (c : I → R) (u v : P) (f : P → I) :
    op q s c u v (bas f) =
      alpha q c (f u) (f v) • bas f + beta s (f u) (f v) • bas (f ∘ Equiv.swap u v) := by
  simp [op, bas]

/-- The quadratic relation of the exchange operators. -/
theorem op_quadratic (q s : R) (c : I → R) (hs : s * s = q)
    (hc : ∀ i, c i * c i = (q - 1) * c i + q) (u v : P) :
    op q s c u v ∘ₗ op q s c u v = (q - 1) • op q s c u v + q • LinearMap.id := by
  apply hom_ext_bas
  intro f
  subst hs
  simp only [LinearMap.comp_apply, op_bas, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, comp_swap_swap]
  rcases lt_trichotomy (f u) (f v) with h | h | h
  · simp only [alpha_of_lt _ _ h, alpha_of_gt _ _ h, beta_of_ne _ h.ne, beta_of_ne _ h.ne']
    module
  · rw [h]
    simp only [alpha_self, beta_self]
    have := hc (f v)
    linear_combination (norm := module) this • bas f
  · simp only [alpha_of_lt _ _ h, alpha_of_gt _ _ h, beta_of_ne _ h.ne, beta_of_ne _ h.ne']
    module

/-- Exchange operators at two disjoint pairs of positions commute. -/
theorem op_comm (q s : R) (c : I → R) {u v w x : P} (hwu : w ≠ u) (hwv : w ≠ v) (hxu : x ≠ u)
    (hxv : x ≠ v) :
    op q s c u v ∘ₗ op q s c w x = op q s c w x ∘ₗ op q s c u v := by
  apply hom_ext_bas
  intro f
  simp only [LinearMap.comp_apply, op_bas, map_add, map_smul, Function.comp_apply,
    Equiv.swap_apply_of_ne_of_ne hwu hwv, Equiv.swap_apply_of_ne_of_ne hxu hxv,
    Equiv.swap_apply_of_ne_of_ne hwu.symm hxu.symm, Equiv.swap_apply_of_ne_of_ne hwv.symm hxv.symm,
    comp_swap_comm f hwu hwv hxu hxv]
  module

/-- The exchange operator at the first two of three distinct positions, on a word whose letters
at these positions are given. -/
theorem op_left_put (q s : R) (c : I → R) (f : P → I) {u v : P} (huv : u ≠ v) (w : P)
    (x y z : I) :
    op q s c u v (bas (put f u v w x y z)) =
      alpha q c x y • bas (put f u v w x y z) + beta s x y • bas (put f u v w y x z) := by
  rw [op_bas, put_swap_left f huv]
  simp [put, huv.symm]

/-- The exchange operator at the last two of three distinct positions, on a word whose letters
at these positions are given. -/
theorem op_right_put (q s : R) (c : I → R) (f : P → I) {u v w : P} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (x y z : I) :
    op q s c v w (bas (put f u v w x y z)) =
      alpha q c y z • bas (put f u v w x y z) + beta s y z • bas (put f u v w x z y) := by
  rw [op_bas, put_swap_right f huv huw hvw]
  simp [put, huv.symm, huw.symm, hvw.symm]

/-- The braid relation of the exchange operators at three distinct positions. -/
theorem op_braid (q s : R) (c : I → R) (hs : s * s = q) (hc : ∀ i, c i = q ∨ c i = -1)
    {u v w : P} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    op q s c u v ∘ₗ op q s c v w ∘ₗ op q s c u v =
      op q s c v w ∘ₗ op q s c u v ∘ₗ op q s c v w := by
  apply hom_ext_bas
  intro f
  subst hs
  rw [← put_self f u v w]
  generalize f u = x
  generalize f v = y
  generalize f w = z
  simp only [LinearMap.comp_apply, op_left_put _ _ _ _ huv, op_right_put _ _ _ _ huv huw hvw,
    map_add, map_smul]
  rcases lt_trichotomy x y with h1 | h1 | h1 <;> rcases lt_trichotomy y z with h2 | h2 | h2 <;>
    rcases lt_trichotomy x z with h3 | h3 | h3
  all_goals first
    | (exfalso; order)
    | (simp only [alpha_self, beta_self, alpha_of_lt, alpha_of_gt, beta_of_lt, beta_of_gt, *]
       module)
    | (rcases hc x with hx | hx <;> rcases hc y with hy | hy <;> rcases hc z with hz | hz <;>
       subst_vars <;>
       simp only [alpha_self, beta_self, alpha_of_lt, alpha_of_gt, beta_of_lt, beta_of_gt, *] <;>
       module)

end Operators

section Representation

variable {R : Type*} [CommRing R] {I : Type*} [LinearOrder I]

/-- The position of the left strand of the `i`-th generator among `n` strands. -/
def posL {n : ℕ} (i : Fin (n - 1)) : Fin n := ⟨i.val, by omega⟩

/-- The position of the right strand of the `i`-th generator among `n` strands. -/
def posR {n : ℕ} (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by omega⟩

/-- The quadratic relation for the operator attached to a generator, in the endomorphism
algebra. -/
theorem gen_quadratic (q s : R) (c : I → R) (hs : s * s = q) (hc : ∀ i, c i = q ∨ c i = -1)
    {n : ℕ} (i : Fin (n - 1)) :
    (op q s c (posL i) (posR i) : Module.End R ((Fin n → I) →₀ R)) * op q s c (posL i) (posR i) =
      (q - 1) • op q s c (posL i) (posR i) + algebraMap R _ q := by
  rw [Module.algebraMap_end_eq_smul_id, Module.End.mul_eq_comp]
  refine op_quadratic q s c hs (fun a => ?_) _ _
  rcases hc a with h | h <;> rw [h] <;> ring

/-- The braid relation for the operators attached to two neighbouring generators, in the
endomorphism algebra. -/
theorem gen_braid (q s : R) (c : I → R) (hs : s * s = q) (hc : ∀ i, c i = q ∨ c i = -1)
    {n : ℕ} (i j : Fin (n - 1)) (hij : j.val = Nat.succ i.val) :
    (op q s c (posL i) (posR i) : Module.End R ((Fin n → I) →₀ R)) * op q s c (posL j) (posR j) *
        op q s c (posL i) (posR i) =
      op q s c (posL j) (posR j) * op q s c (posL i) (posR i) * op q s c (posL j) (posR j) := by
  have h1 : posL i ≠ posR i := by simp [posL, posR, Fin.ext_iff]
  have h2 : posL i ≠ posR j := by simp [posL, posR, Fin.ext_iff]; omega
  have h3 : posR i ≠ posR j := by simp [posR, Fin.ext_iff]; omega
  have h4 : posL j = posR i := by simp [posL, posR, Fin.ext_iff]; omega
  rw [h4, Module.End.mul_eq_comp, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    Module.End.mul_eq_comp, LinearMap.comp_assoc, LinearMap.comp_assoc]
  exact op_braid q s c hs hc h1 h2 h3

/-- The operators attached to two distant generators commute, in the endomorphism algebra. -/
theorem gen_comm (q s : R) (c : I → R) {n : ℕ} (i j : Fin (n - 1)) (hij : i.val + 2 ≤ j.val) :
    (op q s c (posL i) (posR i) : Module.End R ((Fin n → I) →₀ R)) * op q s c (posL j) (posR j) =
      op q s c (posL j) (posR j) * op q s c (posL i) (posR i) := by
  have h1 : posL j ≠ posL i := by simp [posL, Fin.ext_iff]; omega
  have h2 : posL j ≠ posR i := by simp [posL, posR, Fin.ext_iff]; omega
  have h3 : posR j ≠ posL i := by simp [posL, posR, Fin.ext_iff]; omega
  have h4 : posR j ≠ posR i := by simp [posR, Fin.ext_iff]; omega
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  exact op_comm q s c h1 h2 h3 h4

/-- The representation of the Hecke algebra with parameter `q = s * s` on the free module on
words of length `n`: the `i`-th generator acts by the exchange operator at the positions `i`,
`i + 1`. -/
noncomputable def rep (q s : R) (c : I → R) (hs : s * s = q) (hc : ∀ i, c i = q ∨ c i = -1)
    (n : ℕ) : HeckeAlgebraB R (q - 1) q n →ₐ[R] Module.End R ((Fin n → I) →₀ R) :=
  lift (q - 1) q (fun i => op q s c (posL i) (posR i)) (gen_quadratic q s c hs hc)
    (gen_braid q s c hs hc) (gen_comm q s c)

/-- The representation sends a generator to the exchange operator at its two strands. -/
theorem rep_T (q s : R) (c : I → R) (hs : s * s = q) (hc : ∀ i, c i = q ∨ c i = -1) {n : ℕ}
    (i : Fin (n - 1)) : rep q s c hs hc n (T (q - 1) q i) = op q s c (posL i) (posR i) :=
  lift_T _ _ _ _ _ _ i

end Representation

end TensorRep

end HeckeAlgebraB

namespace HeckeAlgebraB
namespace TensorRep

section Entries

variable {R : Type*} [CommRing R] {I : Type*} {P : Type*}

/-- The coefficients of a basis vector. -/
theorem bas_apply [DecidableEq (P → I)] (f g : P → I) :
    (bas f : (P → I) →₀ R) g = if f = g then 1 else 0 := by
  simp [bas, Finsupp.single_apply]

/-- A coefficient of the image of a vector under a linear map is the combination of the
corresponding coefficients of the images of the basis vectors. -/
theorem apply_eq_sum (A : ((P → I) →₀ R) →ₗ[R] ((P → I) →₀ R)) (y : (P → I) →₀ R) (f : P → I) :
    A y f = y.sum fun g r => r * A (bas g) f := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.sum_add_index']
    · intro g
      simp
    · intro g r r'
      ring
  | single g r =>
    have h : (Finsupp.single g r : (P → I) →₀ R) = r • bas g := by simp [bas]
    rw [Finsupp.sum_single_index (by simp), h, map_smul, Finsupp.smul_apply, smul_eq_mul]

end Entries

section OpApply

variable {R : Type*} [CommRing R] {I : Type*} [LinearOrder I] {P : Type*} [DecidableEq P]

/-- The coefficients of the image of a vector under the exchange operator. -/
theorem op_apply (q s : R) (c : I → R) (u v : P) (y : (P → I) →₀ R) (f : P → I) :
    op q s c u v y f =
      alpha q c (f u) (f v) * y f + beta s (f u) (f v) * y (f ∘ Equiv.swap u v) := by
  classical
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, Finsupp.add_apply, hx, hy]
    ring
  | single g r =>
    have h : (Finsupp.single g r : (P → I) →₀ R) = r • bas g := by simp [bas]
    rw [h, map_smul, op_bas]
    simp only [Finsupp.smul_apply, Finsupp.add_apply, bas_apply, smul_eq_mul]
    have h1 : g ∘ Equiv.swap u v = f ↔ g = f ∘ Equiv.swap u v := by
      constructor
      · rintro rfl
        rw [comp_swap_swap]
      · rintro rfl
        rw [comp_swap_swap]
    by_cases hgf : g = f
    · subst hgf
      by_cases hg : g = g ∘ Equiv.swap u v
      · have hg' : g ∘ Equiv.swap u v = g := hg.symm
        simp only [if_true, if_pos hg, if_pos hg']
        ring
      · have hg' : ¬ g ∘ Equiv.swap u v = g := fun h => hg h.symm
        simp only [if_true, if_neg hg, if_neg hg']
        ring
    · by_cases hg : g = f ∘ Equiv.swap u v
      · have hg' : g ∘ Equiv.swap u v = f := h1.2 hg
        subst hg
        simp only [if_neg hgf, if_true, if_pos hg', Function.comp_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right, beta_comm s (f v) (f u)]
        ring
      · have hg' : ¬ g ∘ Equiv.swap u v = f := fun h => hg (h1.1 h)
        simp only [if_neg hgf, if_neg hg, if_neg hg']
        ring

end OpApply

section Append

variable {R : Type*} [CommRing R] {I : Type*}

/-- Appending a letter to every word, as a linear map on the free modules. -/
noncomputable def app (n : ℕ) (i : I) : ((Fin n → I) →₀ R) →ₗ[R] ((Fin (n + 1) → I) →₀ R) :=
  Finsupp.lmapDomain R R fun f => (Fin.snoc f i : Fin (n + 1) → I)

/-- Appending a letter sends basis vectors to basis vectors. -/
theorem app_bas {n : ℕ} (i : I) (f : Fin n → I) :
    app n i (bas f : (Fin n → I) →₀ R) = bas (Fin.snoc f i : Fin (n + 1) → I) := by
  simp [app, bas]

/-- The coefficient of an appended vector at an appended word. -/
theorem app_apply_snoc {n : ℕ} (i : I) (y : (Fin n → I) →₀ R) (f : Fin n → I) :
    app n i y (Fin.snoc f i : Fin (n + 1) → I) = y f :=
  Finsupp.mapDomain_apply (Fin.snoc_left_injective (α := fun _ => I) i) y f

/-- An appended vector has no coefficient at a word ending in another letter. -/
theorem app_apply_of_ne {n : ℕ} (i : I) (y : (Fin n → I) →₀ R) (g : Fin (n + 1) → I)
    (h : g (Fin.last n) ≠ i) : app n i y g = 0 := by
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨f, rfl⟩
  exact h (by simp)

/-- Exchanging two of the first positions commutes with appending a letter. -/
theorem snoc_comp_swap {n : ℕ} (f : Fin n → I) (i : I) (u v : Fin n) :
    (Fin.snoc f i : Fin (n + 1) → I) ∘ Equiv.swap u.castSucc v.castSucc =
      Fin.snoc (f ∘ Equiv.swap u v) i := by
  funext p
  cases p using Fin.lastCases with
  | last =>
    have h1 : Fin.last n ≠ u.castSucc := (Fin.castSucc_lt_last u).ne'
    have h2 : Fin.last n ≠ v.castSucc := (Fin.castSucc_lt_last v).ne'
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  | cast p =>
    have h : Equiv.swap u.castSucc v.castSucc p.castSucc = (Equiv.swap u v p).castSucc := by
      by_cases hpu : p = u
      · subst hpu
        simp
      by_cases hpv : p = v
      · subst hpv
        simp
      rw [Equiv.swap_apply_of_ne_of_ne hpu hpv, Equiv.swap_apply_of_ne_of_ne]
      · simpa using hpu
      · simpa using hpv
    simp only [Function.comp_apply, h, Fin.snoc_castSucc]

variable [LinearOrder I]

/-- The exchange operator at two of the first positions commutes with appending a letter. -/
theorem op_app (q s : R) (c : I → R) {n : ℕ} (i : I) (u v : Fin n) (y : (Fin n → I) →₀ R) :
    op q s c u.castSucc v.castSucc (app n i y) = app n i (op q s c u v y) := by
  have h : op q s c u.castSucc v.castSucc ∘ₗ app n i = app n i ∘ₗ op q s c u v := by
    apply hom_ext_bas
    intro f
    simp only [LinearMap.comp_apply, app_bas, op_bas, map_add, map_smul, snoc_comp_swap,
      Fin.snoc_castSucc]
  exact congrArg (fun A => A y) h

/-- The representation of an element of a smaller Hecke algebra commutes with appending a
letter. -/
theorem rep_incl_app (q s : R) (c : I → R) (hs : s * s = q) (hc : ∀ i, c i = q ∨ c i = -1) {n : ℕ}
    (x : HeckeAlgebraB R (q - 1) q n) (i : I) (y : (Fin n → I) →₀ R) :
    rep q s c hs hc (n + 1) (incl (q - 1) q (Nat.le_succ n) x) (app n i y) =
      app n i (rep q s c hs hc n x y) := by
  induction x using Induced.induction_left generalizing y with
  | h1 => simp
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | hmul j x hx =>
    rw [map_mul, map_mul, incl_T, rep_T, map_mul, rep_T, Module.End.mul_apply, hx,
      Module.End.mul_apply]
    exact op_app q s c i (posL j) (posR j) _

end Append

end TensorRep
end HeckeAlgebraB

namespace HeckeAlgebraB
namespace TensorRep

section Faithful

variable {K : Type*} [Field K] {I : Type*} [LinearOrder I]

/-- The orbit map of a word under the tensor-space representation. -/
noncomputable def orbit (q s : K) (c : I → K) (hs : s * s = q) (hc : ∀ i, c i = q ∨ c i = -1)
    {n : ℕ} (f₀ : Fin n → I) : HeckeAlgebraB K (q - 1) q n →ₗ[K] ((Fin n → I) →₀ K) :=
  (LinearMap.applyₗ (bas f₀)).comp (rep q s c hs hc n).toLinearMap

/-- The value of the orbit map. -/
theorem orbit_apply (q s : K) (c : I → K) (hs : s * s = q) (hc : ∀ i, c i = q ∨ c i = -1)
    {n : ℕ} (f₀ : Fin n → I) (x : HeckeAlgebraB K (q - 1) q n) :
    orbit q s c hs hc f₀ x = rep q s c hs hc n x (bas f₀) := rfl

/-- The orbit of a word with distinct letters contains the basis vectors of all its
rearrangements. -/
theorem bas_comp_mem_range_orbit (q s : K) (c : I → K) (hs : s * s = q)
    (hc : ∀ i, c i = q ∨ c i = -1) (hs0 : s ≠ 0) {n : ℕ} (f₀ : Fin n → I)
    (hf₀ : Function.Injective f₀) (π : Equiv.Perm (Fin n)) :
    bas (f₀ ∘ π) ∈ LinearMap.range (orbit q s c hs hc f₀) := by
  cases n with
  | zero =>
    refine ⟨1, ?_⟩
    rw [orbit_apply, map_one, Module.End.one_apply]
    congr 1
    funext u
    exact u.elim0
  | succ m =>
    induction π using Submonoid.induction_of_closure_eq_top_right
      (Equiv.Perm.mclosure_swap_castSucc_succ m) with
    | one =>
      refine ⟨1, ?_⟩
      rw [orbit_apply, map_one, Module.End.one_apply]
      rfl
    | mul_right π σ hσ ih =>
      obtain ⟨i, rfl⟩ := hσ
      obtain ⟨x, hx⟩ := ih
      have hne : (f₀ ∘ π) i.castSucc ≠ (f₀ ∘ π) i.succ := by
        intro h
        have := π.injective (hf₀ h)
        exact (Fin.castSucc_lt_succ (i := i)).ne this
      have hL : (posL (n := m + 1) i : Fin (m + 1)) = i.castSucc := rfl
      have hR : (posR (n := m + 1) i : Fin (m + 1)) = i.succ := rfl
      refine ⟨s⁻¹ • (T (q - 1) q (n := m + 1) i * x -
        alpha q c ((f₀ ∘ π) i.castSucc) ((f₀ ∘ π) i.succ) • x), ?_⟩
      rw [map_smul, map_sub, map_smul, orbit_apply, orbit_apply, map_mul, rep_T,
        Module.End.mul_apply, ← orbit_apply, hx, op_bas, hL, hR, beta_of_ne s hne,
        add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs0, one_smul]
      rfl

set_option backward.isDefEq.respectTransparency false in
/-- The tensor-space representation of the Hecke algebra over a field is faithful on the basis
vector of any word with distinct letters. -/
theorem orbit_injective (q s : K) (c : I → K) (hs : s * s = q) (hc : ∀ i, c i = q ∨ c i = -1)
    (hs0 : s ≠ 0) {n : ℕ} (f₀ : Fin n → I) (hf₀ : Function.Injective f₀) :
    Function.Injective (orbit q s c hs hc f₀) := by
  classical
  have := HeckeAlgebraB.finite K (q - 1) q n
  have hind : LinearIndependent K fun π : Equiv.Perm (Fin n) =>
      (⟨bas (f₀ ∘ π), bas_comp_mem_range_orbit q s c hs hc hs0 f₀ hf₀ π⟩ :
        LinearMap.range (orbit q s c hs hc f₀)) := by
    refine LinearIndependent.of_comp (LinearMap.range (orbit q s c hs hc f₀)).subtype ?_
    have hinj : Function.Injective fun π : Equiv.Perm (Fin n) => f₀ ∘ π := by
      intro π π' h
      ext u
      exact congrArg Fin.val (hf₀ (congrFun h u))
    exact (Finsupp.linearIndependent_single_one K (Fin n → I)).comp _ hinj
  have hcard := hind.fintype_card_le_finrank
  rw [Fintype.card_perm, Fintype.card_fin] at hcard
  have hrk := LinearMap.finrank_range_add_finrank_ker (orbit q s c hs hc f₀)
  rw [finrank_eq_factorial K (q - 1) q n] at hrk
  have hker : Module.finrank K (LinearMap.ker (orbit q s c hs hc f₀)) = 0 := by omega
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.finrank_eq_zero.mp hker

end Faithful

end TensorRep
end HeckeAlgebraB
