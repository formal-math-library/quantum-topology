/-
Isotropic roots of a Lie superalgebra with non-degenerate Killing form.
-/
import Canon.Lemmas.LieSuper.Kac.CartanDerivation
import Canon.Lemmas.LieSuper.Kac.EvenRoot
import Canon.Lemmas.LieSuper.Kac.OddRoot
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Isotropic roots

Let `g` be a finite-dimensional Lie superalgebra over a field of characteristic zero with a
Cartan subspace `H`, metrized by a form `B` of which the Killing form is a non-zero multiple.
Let `α ≠ 0` be a linear form on `H` with `(α, α) = 0` and with a non-zero weight space.  Then the
weight space of `α` is an odd line, and the only multiples of `α` with a non-zero weight space
are `0` and `±α`.

The proof is a computation with supertraces.  Two pairs of odd operators `X, Y` and `X', Y'`
that anticommute with each other, with `X Y + Y X = T` and `X' Y' + Y' X' = s T` for an even
diagonalisable operator `T` that commutes with all of them and a scalar `s ≠ 0`, satisfy
`str (T ^ n X Y) = 0` for `n ≥ 1` by the cyclicity of the supertrace, and then `str (X Y) = 0`
when `X ^ 2 = 0`.  For a second root vector, or a root vector of a multiple of `α`, this makes
the Killing form vanish on a pair of root vectors on which `B` does not.

## Main statements

* `LieSuper.supertrace_eq_zero_of_forall_pow_mul`, `LieSuper.supertrace_pow_mul_eq_zero`: the
  two computations with supertraces.
* `LieSuperalgebraB.IsCartanSubspace.weightSpace_le_part_one_of_weightForm_self_eq_zero`: the
  weight space of an isotropic root is odd.
* `LieSuperalgebraB.IsCartanSubspace.finrank_weightSpace_eq_one_of_weightForm_self_eq_zero`: it
  is a line.
* `LieSuperalgebraB.IsCartanSubspace.eq_of_weightSpace_smul_ne_bot_of_weightForm_self_eq_zero`:
  the multiples of an isotropic root.
-/

open Polynomial

namespace LieSuper

variable {k : Type*} {V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- A polynomial in `T` commutes with every endomorphism that commutes with `T`. -/
theorem commute_aeval_of_commute {T A : Module.End k V} (h : Commute T A) (p : k[X]) :
    Commute (aeval T p) A := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_left hq
  | monomial n a =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_left a A).mul_left (h.pow_left n)

variable [FiniteDimensional k V] (part : ZMod 2 → Submodule k V)
  (hc : IsCompl (part 0) (part 1))

/-- Let `T` and `A` be commuting even endomorphisms of a finite-dimensional super vector space
with `T` diagonalisable and `A ^ 2 = T A`.  If the supertraces of `T ^ n A`, `n ≥ 1`, all vanish,
then so does the supertrace of `A`. -/
theorem supertrace_eq_zero_of_forall_pow_mul {T A : Module.End k V}
    (hT : ∀ (a : ZMod 2) (x : V), x ∈ part a → T x ∈ part a)
    (hA : ∀ (a : ZMod 2) (x : V), x ∈ part a → A x ∈ part a)
    (hTA : Commute T A) (hAA : A * A = T * A)
    (hdiag : ⨆ μ : k, Module.End.eigenspace T μ = ⊤)
    (hpow : ∀ n : ℕ, supertrace part hc (T ^ (n + 1) * A) = 0) : supertrace part hc A = 0 := by
  classical
  set S : Finset k := (Module.End.finite_hasEigenvalue T).toFinset.erase 0 with hS
  set q : k[X] := ∏ μ ∈ S, (C (-μ)⁻¹ * (X - C μ)) with hq
  have hq0 : q.eval 0 = 1 := by
    rw [hq, eval_prod]
    refine Finset.prod_eq_one fun μ hμ => ?_
    have hμ0 : μ ≠ 0 := (Finset.mem_erase.mp hμ).1
    rw [eval_mul, eval_C, eval_sub, eval_X, eval_C, zero_sub, inv_mul_cancel₀ (neg_ne_zero.mpr hμ0)]
  have hqμ : ∀ μ : k, T.HasEigenvalue μ → μ ≠ 0 → q.eval μ = 0 := by
    intro μ hμ hμ0
    rw [hq, eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hμ0, (Set.Finite.mem_toFinset _).mpr hμ⟩) ?_
    rw [eval_mul, eval_sub, eval_X, eval_C, eval_C, sub_self, mul_zero]
  have hTq : T * aeval T q = 0 := by
    have h1 : T * aeval T q = aeval T (X * q) := by rw [map_mul, aeval_X]
    rw [h1]
    ext v
    have hv : v ∈ ⨆ μ : k, Module.End.eigenspace T μ := by
      rw [hdiag]
      exact Submodule.mem_top
    refine Submodule.iSup_induction _
      (motive := fun v => aeval T (X * q) v = (0 : Module.End k V) v)
      hv (fun μ w hw => ?_) (by rw [map_zero, map_zero])
      fun a b ha hb => by rw [map_add, ha, hb, map_add]
    rw [LinearMap.zero_apply]
    by_cases hw0 : w = 0
    · rw [hw0, map_zero]
    · have hev : T.HasEigenvector μ w := ⟨hw, hw0⟩
      rw [Module.End.aeval_apply_of_hasEigenvector hev, eval_mul, eval_X]
      by_cases hμ0 : μ = 0
      · rw [hμ0, zero_mul, zero_smul]
      · rw [hqμ μ (Module.End.hasEigenvalue_of_hasEigenvector hev) hμ0, mul_zero, zero_smul]
  obtain ⟨r, hr⟩ : X ∣ (1 - q) := by
    rw [X_dvd_iff, coeff_sub, coeff_one_zero, coeff_zero_eq_eval_zero, hq0, sub_self]
  have hone : (1 : Module.End k V) = aeval T q + T * aeval T r := by
    have h1 := congrArg (aeval T) hr
    rw [map_sub, map_one, map_mul, aeval_X] at h1
    rw [← h1]
    abel
  have hAdec : A = aeval T q * A + T * aeval T r * A := by
    rw [← add_mul, ← hone, one_mul]
  have hP : Commute T (parityOperator part hc) := by
    have h1 := parityOperator_mul_of_degree part hc (i := 0) (f := T)
      (fun a x hx => by simpa using hT a x hx)
    rw [ZMod.val_zero, pow_zero, one_smul] at h1
    exact h1.symm
  have hPA : Commute (parityOperator part hc) A := by
    have h1 := parityOperator_mul_of_degree part hc (i := 0) (f := A)
      (fun a x hx => by simpa using hA a x hx)
    rw [ZMod.val_zero, pow_zero, one_smul] at h1
    exact h1
  have h1 : supertrace part hc (aeval T q * A) = 0 := by
    have hqA : Commute (aeval T q) A := commute_aeval_of_commute hTA q
    have hsq : (aeval T q * A) ^ 2 = 0 := by
      rw [hqA.mul_pow, pow_two A, hAA, pow_two, mul_assoc, ← mul_assoc (aeval T q) T,
        (commute_aeval_of_commute (Commute.refl T) q).eq, hTq, zero_mul, mul_zero]
    have hPN : Commute (parityOperator part hc) (aeval T q * A) :=
      (commute_aeval_of_commute hP q).symm.mul_right hPA
    have hnil : IsNilpotent (parityOperator part hc * (aeval T q * A)) :=
      ⟨2, by rw [hPN.mul_pow, hsq, mul_zero]⟩
    rw [supertrace_apply]
    exact (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  have h2 : supertrace part hc (T * aeval T r * A) = 0 := by
    rw [aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, ← pow_succ', map_smul, hpow i, smul_zero]
  rw [hAdec, map_add, h1, h2, add_zero]

omit [FiniteDimensional k V] in
/-- Let `X`, `Y`, `X'`, `Y'` be odd endomorphisms of a super vector space and `T` an even one,
with `X' Y' + Y' X' = s T` for a scalar `s ≠ 0`, such that `X'` anticommutes with `X` and with
`Y` and `T` commutes with `X Y` and with `X'`.  Then the supertrace of `T ^ (n + 1) X Y`
vanishes: the two terms of `T ^ n X Y (X' Y' + Y' X')` cancel by the cyclicity of the
supertrace. -/
theorem supertrace_pow_mul_eq_zero {T X Y X' Y' : Module.End k V}
    (hT : ∀ (a : ZMod 2) (x : V), x ∈ part a → T x ∈ part a)
    (hX : ∀ (a : ZMod 2) (x : V), x ∈ part a → X x ∈ part (a + 1))
    (hY : ∀ (a : ZMod 2) (x : V), x ∈ part a → Y x ∈ part (a + 1))
    (hX' : ∀ (a : ZMod 2) (x : V), x ∈ part a → X' x ∈ part (a + 1))
    (hY' : ∀ (a : ZMod 2) (x : V), x ∈ part a → Y' x ∈ part (a + 1))
    {s : k} (hs : s ≠ 0) (hTXY : Commute T (X * Y)) (hTX' : Commute T X')
    (h1 : X' * Y' + Y' * X' = s • T) (h2 : X * X' + X' * X = 0) (h3 : Y * X' + X' * Y = 0)
    (n : ℕ) : supertrace part hc (T ^ (n + 1) * (X * Y)) = 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hTn : ∀ (a : ZMod 2) (x : V), x ∈ part a → (T ^ n) x ∈ part a := by
    intro a x hx
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact hT a _ ih
  have hf : ∀ (a : ZMod 2) (x : V), x ∈ part a → (T ^ n * (X * Y) * Y') x ∈ part (a + 1) := by
    intro a x hx
    have h4 := hX _ _ (hY _ _ (hY' a x hx))
    rw [add_assoc, add_assoc, h11, add_zero] at h4
    exact hTn _ _ h4
  have hcomm : X' * (X * Y) = X * Y * X' := by
    rw [← mul_assoc, eq_neg_of_add_eq_zero_right h2, neg_mul, mul_assoc,
      eq_neg_of_add_eq_zero_right h3, mul_neg, neg_neg, mul_assoc]
  have hmove : X' * (T ^ n * (X * Y) * Y') = T ^ n * (X * Y) * (X' * Y') := by
    rw [← mul_assoc, ← mul_assoc, ← (hTX'.pow_left n).eq, mul_assoc (T ^ n), hcomm]
    simp only [mul_assoc]
  have hcyc := supertrace_mul_comm part hc hf hX'
  rw [ZMod.val_one, mul_one, pow_one, neg_one_mul, hmove] at hcyc
  have key : s • (T ^ (n + 1) * (X * Y)) =
      T ^ n * (X * Y) * (X' * Y') + T ^ n * (X * Y) * Y' * X' := by
    rw [mul_assoc (T ^ n * (X * Y)) Y' X', ← mul_add, h1, mul_smul_comm, pow_succ,
      mul_assoc (T ^ n) T, hTXY.eq]
    simp only [mul_assoc]
  have h5 : s * supertrace part hc (T ^ (n + 1) * (X * Y)) = 0 := by
    rw [← smul_eq_mul, ← map_smul, key, map_add, hcyc, add_neg_cancel]
  exact (mul_eq_zero.mp h5).resolve_left hs

end LieSuper

namespace LieSuperalgebraB

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
  [FiniteDimensional K L] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}
  {H : Submodule K L}

/-- Let `x`, `y` be an odd pair for a linear form `α` with `(α, α) = 0` and `[x, x] = 0`, and let
`x'`, `y'` be odd elements with `[x', y'] = s t_α`, `s ≠ 0`, such that `x'` commutes with `x`,
with `y` and with `t_α`.  Then the Killing form vanishes on `x`, `y`. -/
theorem IsOddPair.supertrace_bracket_comp_bracket_eq_zero (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) {α : Module.Dual K H} {x y : L} (P : g.IsOddPair B H α x y)
    (hαα : weightForm B H α α = 0) (hxx : g.bracket x x = 0) {x' y' : L} (hx' : x' ∈ g.part 1)
    (hy' : y' ∈ g.part 1) {s : K} (hs : s ≠ 0)
    (hxy' : g.bracket x' y' = s • (coweight B H α : L)) (h1 : g.bracket x x' = 0)
    (h2 : g.bracket y x' = 0) (htx' : g.bracket (coweight B H α : L) x' = 0) :
    g.supertrace (g.bracket x ∘ₗ g.bracket y) = 0 := by
  have ht : (coweight B H α : L) ∈ g.part 0 := hH.le_part_zero (coweight B H α).2
  have rXY : g.bracket x * g.bracket y + g.bracket y * g.bracket x =
      g.bracket (coweight B H α : L) := by
    rw [← P.bracket_eq hH h, bracket_bracket_of_mem_part_one P.odd_left P.odd_right]
    rfl
  have rX'Y' : g.bracket x' * g.bracket y' + g.bracket y' * g.bracket x' =
      s • g.bracket (coweight B H α : L) := by
    rw [← map_smul, ← hxy', bracket_bracket_of_mem_part_one hx' hy']
    rfl
  have rXX' : g.bracket x * g.bracket x' + g.bracket x' * g.bracket x = 0 := by
    have h3 := bracket_bracket_of_mem_part_one (g := g) P.odd_left hx'
    rw [h1, map_zero] at h3
    exact h3.symm
  have rYX' : g.bracket y * g.bracket x' + g.bracket x' * g.bracket y = 0 := by
    have h3 := bracket_bracket_of_mem_part_one (g := g) P.odd_right hx'
    rw [h2, map_zero] at h3
    exact h3.symm
  have rXX : g.bracket x * g.bracket x = 0 := by
    have h3 := bracket_bracket_of_mem_part_one (g := g) P.odd_left P.odd_left
    rw [hxx, map_zero] at h3
    have h4 : (2 : K) • (g.bracket x * g.bracket x) = 0 := by
      rw [two_smul]
      exact h3.symm
    exact (smul_eq_zero.mp h4).resolve_left two_ne_zero
  have hcomm : ∀ v : L, g.bracket (coweight B H α : L) v = 0 →
      Commute (g.bracket (coweight B H α : L)) (g.bracket v) := by
    intro v hv
    have h3 := g.lie_bracket_of_mem_part_zero ht v
    rw [hv, map_zero, Ring.lie_def, sub_eq_zero] at h3
    exact h3
  have TX : Commute (g.bracket (coweight B H α : L)) (g.bracket x) :=
    hcomm x (by rw [P.bracket_coweight_left, hαα, zero_smul])
  have TY : Commute (g.bracket (coweight B H α : L)) (g.bracket y) :=
    hcomm y (by rw [P.bracket_coweight_right, hαα, zero_smul, neg_zero])
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hT : ∀ (a : ZMod 2) (v : L), v ∈ g.part a → g.bracket (coweight B H α : L) v ∈ g.part a :=
    fun a v hv => by simpa using g.bracket_mem 0 a _ v ht hv
  have hodd : ∀ u : L, u ∈ g.part 1 → ∀ (a : ZMod 2) (v : L), v ∈ g.part a →
      g.bracket u v ∈ g.part (a + 1) := fun u hu a v hv => by
    rw [add_comm]
    exact g.bracket_mem 1 a u v hu hv
  have hA : ∀ (a : ZMod 2) (v : L), v ∈ g.part a →
      (g.bracket x * g.bracket y) v ∈ g.part a := fun a v hv => by
    have h3 := hodd x P.odd_left _ _ (hodd y P.odd_right a v hv)
    rwa [add_assoc, h11, add_zero] at h3
  have hTA : Commute (g.bracket (coweight B H α : L)) (g.bracket x * g.bracket y) :=
    TX.mul_right TY
  have hAA : g.bracket x * g.bracket y * (g.bracket x * g.bracket y) =
      g.bracket (coweight B H α : L) * (g.bracket x * g.bracket y) := by
    have h3 : g.bracket y * g.bracket x =
        g.bracket (coweight B H α : L) - g.bracket x * g.bracket y :=
      eq_sub_of_add_eq' rXY
    rw [mul_assoc, ← mul_assoc (g.bracket y), h3, sub_mul, mul_sub, ← mul_assoc (g.bracket x)
      (g.bracket x * g.bracket y), ← mul_assoc (g.bracket x) (g.bracket x), rXX, zero_mul,
      zero_mul, sub_zero, ← mul_assoc, ← TX.eq, mul_assoc]
  have hdiag : ⨆ μ : K, Module.End.eigenspace (g.bracket (coweight B H α : L)) μ = ⊤ := by
    rw [eq_top_iff, ← hH.iSup_weightSpace]
    exact iSup_le fun β => le_iSup_of_le (β (coweight B H α)) fun v hv =>
      Module.End.mem_eigenspace_iff.mpr (hv (coweight B H α))
  exact LieSuper.supertrace_eq_zero_of_forall_pow_mul g.part g.isCompl hT hA hTA hAA hdiag
    fun n => LieSuper.supertrace_pow_mul_eq_zero g.part g.isCompl hT (hodd x P.odd_left)
      (hodd y P.odd_right) (hodd x' hx') (hodd y' hy') hs hTA (hcomm x' htx') rX'Y' rXX' rYX' n

omit [CharZero K] [FiniteDimensional K L] in
/-- If the Killing form is a non-zero multiple of a metrizing form, then no non-zero element has
zero adjoint action. -/
theorem IsMetrized.eq_zero_of_bracket_eq_zero (h : g.IsMetrized B) {c : K} (hc : c ≠ 0)
    (hκ : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = c * B x y) {x : L}
    (hx : g.bracket x = 0) : x = 0 :=
  h.nondegenerate.1 x fun y => by
    have h1 := hκ x y
    rw [hx, LinearMap.zero_comp, map_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hc

namespace IsCartanSubspace

variable {α : Module.Dual K H}

omit [CharZero K] in
/-- The pairing of two multiples of linear forms on a Cartan subspace. -/
theorem weightForm_smul_smul (hH : g.IsCartanSubspace H) (h : g.IsMetrized B) (a b : K)
    (α β : Module.Dual K H) :
    weightForm B H (a • α) (b • β) = a * b * weightForm B H α β := by
  unfold weightForm
  rw [hH.coweight_smul h, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- The weight space of an isotropic root has no non-zero even vector. -/
theorem weightSpace_inf_part_zero_eq_bot_of_weightForm_self_eq_zero (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (hz : ∀ x : L, g.bracket x = 0 → x = 0) (hα : α ≠ 0)
    (hαα : weightForm B H α α = 0) : g.weightSpace H α ⊓ g.part 0 = ⊥ := by
  by_contra hev
  exact hH.weightForm_self_ne_zero h hz hα hev hαα

/-- The weight space of an isotropic root is odd. -/
theorem weightSpace_le_part_one_of_weightForm_self_eq_zero (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (hz : ∀ x : L, g.bracket x = 0 → x = 0) (hα : α ≠ 0)
    (hαα : weightForm B H α α = 0) : g.weightSpace H α ≤ g.part 1 := by
  intro v hv
  obtain ⟨v₀, hv₀, v₁, hv₁, rfl⟩ :=
    Submodule.mem_sup.mp (weightSpace_le_inf_part_sup_inf_part hH.le_part_zero α hv)
  rw [hH.weightSpace_inf_part_zero_eq_bot_of_weightForm_self_eq_zero h hz hα hαα,
    Submodule.mem_bot] at hv₀
  rw [hv₀, zero_add]
  exact hv₁.2

/-- Two odd weight vectors of multiples `a α`, `b α` of an isotropic root `α` with `a + b ≠ 0`
commute. -/
theorem bracket_eq_zero_of_weightForm_self_eq_zero (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (hz : ∀ x : L, g.bracket x = 0 → x = 0) (hα : α ≠ 0)
    (hαα : weightForm B H α α = 0) {a b : K} (hab : a + b ≠ 0) {v w : L}
    (hv : v ∈ g.weightSpace H (a • α)) (hv1 : v ∈ g.part 1) (hw : w ∈ g.weightSpace H (b • α))
    (hw1 : w ∈ g.part 1) : g.bracket v w = 0 := by
  have h1 : g.bracket v w ∈ g.weightSpace H ((a + b) • α) ⊓ g.part 0 := by
    refine ⟨?_, g.bracket_mem_part_zero_of_mem_part_one hv1 hw1⟩
    rw [add_smul]
    exact g.bracket_mem_weightSpace hH.le_part_zero hv hw
  rwa [hH.weightSpace_inf_part_zero_eq_bot_of_weightForm_self_eq_zero h hz (smul_ne_zero hab hα)
    (by rw [hH.weightForm_smul_smul h, hαα, mul_zero]), Submodule.mem_bot] at h1

/-- For an isotropic root `α` of a Lie superalgebra whose Killing form is a non-zero multiple of
the metrizing form, an odd pair `x`, `y` for `α` and an odd pair `x'`, `y'` for a multiple `r α`
with `r ≠ 0`: then `r = -1`, or `r = 1` and `B x' y ≠ 0`. -/
theorem eq_of_isOddPair_smul (hH : g.IsCartanSubspace H) (h : g.IsMetrized B) {c : K}
    (hc : c ≠ 0) (hκ : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = c * B x y)
    (hα : α ≠ 0) (hαα : weightForm B H α α = 0) {x y x' y' : L} (P : g.IsOddPair B H α x y)
    {r : K} (hr : r ≠ 0) (P' : g.IsOddPair B H (r • α) x' y') :
    r = -1 ∨ (r = 1 ∧ B x' y ≠ 0) := by
  have hz : ∀ x : L, g.bracket x = 0 → x = 0 := fun x hx => h.eq_zero_of_bracket_eq_zero hc hκ hx
  by_contra hcon
  have hx : x ∈ g.weightSpace H ((1 : K) • α) := by rw [one_smul]; exact P.mem_left
  have hy : y ∈ g.weightSpace H ((-1 : K) • α) := by
    have h1 : (-1 : K) • α = -α := neg_one_smul K α
    rw [h1]
    exact P.mem_right
  have hr1 : r ≠ -1 := fun h1 => hcon (Or.inl h1)
  have hκxy : g.supertrace (g.bracket x ∘ₗ g.bracket y) = 0 := by
    refine P.supertrace_bracket_comp_bracket_eq_zero hH h hαα ?_ P'.odd_left P'.odd_right hr ?_
      ?_ ?_ ?_
    · exact hH.bracket_eq_zero_of_weightForm_self_eq_zero h hz hα hαα
        (by norm_num : (1 : K) + 1 ≠ 0) hx P.odd_left hx P.odd_left
    · rw [P'.bracket_eq hH h, hH.coweight_smul h, Submodule.coe_smul]
    · exact hH.bracket_eq_zero_of_weightForm_self_eq_zero h hz hα hαα
        (fun h1 => hr1 (by linear_combination h1)) hx P.odd_left P'.mem_left P'.odd_left
    · by_cases hr' : r = 1
      · have hx' : x' ∈ g.weightSpace H (-(-α)) := by
          have h1 := P'.mem_left
          rwa [hr', one_smul, ← neg_neg α] at h1
        have hB : B x' y = 0 := by
          by_contra hB
          exact hcon (Or.inr ⟨hr', hB⟩)
        rw [hH.bracket_eq_form_smul_coweight h P.mem_right hx',
          h.form_eq_zero_symm P.odd_right hB, zero_smul]
      · exact hH.bracket_eq_zero_of_weightForm_self_eq_zero h hz hα hαα
          (fun h1 => hr' (by linear_combination h1)) hy P.odd_right P'.mem_left P'.odd_left
    · rw [P'.mem_left (coweight B H α), LinearMap.smul_apply,
        show α (coweight B H α) = 0 from hαα, smul_zero, zero_smul]
  rw [hκ, P.form_eq, mul_one] at hκxy
  exact hc hκxy

/-- **An isotropic root has multiplicity one**, when the Killing form is a non-zero multiple of
the metrizing form: the weight space of a non-zero linear form `α` with `(α, α) = 0` has
dimension one if it is not zero. -/
theorem finrank_weightSpace_eq_one_of_weightForm_self_eq_zero (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) {c : K} (hc : c ≠ 0)
    (hκ : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = c * B x y) (hα : α ≠ 0)
    (hαα : weightForm B H α α = 0) (hne : g.weightSpace H α ≠ ⊥) :
    Module.finrank K (g.weightSpace H α) = 1 := by
  have hz : ∀ x : L, g.bracket x = 0 → x = 0 := fun x hx => h.eq_zero_of_bracket_eq_zero hc hκ hx
  have hodd := hH.weightSpace_le_part_one_of_weightForm_self_eq_zero h hz hα hαα
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨y, P⟩ := IsOddPair.exists_of_mem hH h hx (hodd hx) hx0
  have claim : ∀ v ∈ g.weightSpace H α, v = B v y • x := by
    intro v hv
    by_contra hv'
    have hx' : v - B v y • x ∈ g.weightSpace H α :=
      Submodule.sub_mem _ hv (Submodule.smul_mem _ _ hx)
    have hB : B (v - B v y • x) y = 0 := by
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, P.form_eq, smul_eq_mul,
        mul_one, sub_self]
    obtain ⟨y', P0⟩ := IsOddPair.exists_of_mem hH h hx' (hodd hx') (sub_ne_zero.mpr hv')
    have P' : g.IsOddPair B H ((1 : K) • α) (v - B v y • x) y' := by
      rw [one_smul]
      exact P0
    rcases hH.eq_of_isOddPair_smul h hc hκ hα hαα P one_ne_zero P' with h1 | ⟨_, h2⟩
    · have h3 : (2 : K) = 0 := by linear_combination h1
      exact two_ne_zero h3
    · exact h2 hB
  exact (finrank_eq_one_iff_of_nonzero' (⟨x, hx⟩ : g.weightSpace H α)
    (fun h0 => hx0 (congrArg Subtype.val h0))).mpr fun w =>
      ⟨B w y, Subtype.ext (claim w w.2).symm⟩

/-- **The multiples of an isotropic root**, when the Killing form is a non-zero multiple of the
metrizing form: if `α ≠ 0`, `(α, α) = 0` and the weight space of `α` is not zero, then the only
multiples `r α` with a non-zero weight space are `0` and `±α`. -/
theorem eq_of_weightSpace_smul_ne_bot_of_weightForm_self_eq_zero (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) {c : K} (hc : c ≠ 0)
    (hκ : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = c * B x y) (hα : α ≠ 0)
    (hαα : weightForm B H α α = 0) (hne : g.weightSpace H α ≠ ⊥) {r : K}
    (hr : g.weightSpace H (r • α) ≠ ⊥) : r = 0 ∨ r = 1 ∨ r = -1 := by
  have hz : ∀ x : L, g.bracket x = 0 → x = 0 := fun x hx => h.eq_zero_of_bracket_eq_zero hc hκ hx
  by_cases hr0 : r = 0
  · exact Or.inl hr0
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨y, P⟩ := IsOddPair.exists_of_mem hH h hx
    (hH.weightSpace_le_part_one_of_weightForm_self_eq_zero h hz hα hαα hx) hx0
  obtain ⟨x', hx', hx'0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr
  obtain ⟨y', P'⟩ := IsOddPair.exists_of_mem hH h hx'
    (hH.weightSpace_le_part_one_of_weightForm_self_eq_zero h hz (smul_ne_zero hr0 hα)
      (by rw [hH.weightForm_smul_smul h, hαα, mul_zero]) hx') hx'0
  rcases hH.eq_of_isOddPair_smul h hc hκ hα hαα P hr0 P' with h1 | ⟨h1, _⟩
  · exact Or.inr (Or.inr h1)
  · exact Or.inr (Or.inl h1)

end IsCartanSubspace

end LieSuperalgebraB
