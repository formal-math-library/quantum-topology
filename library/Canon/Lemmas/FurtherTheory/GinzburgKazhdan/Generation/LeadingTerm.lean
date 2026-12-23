/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.PolyAction
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.PrincipalGrading

/-!
# Equivariant polynomials with a prescribed leading term

Let `V` be a finite-dimensional representation of a semisimple Lie algebra, `v` a vector of weight
`κ` and `e` a principal nilpotent element with `e ^ (n + 1) v = 0`.  Then there is a polynomial map
`φ` of degree `n` from the nilradical of the Borel subalgebra to `V`, equivariant for the Borel
subalgebra up to the character `κ`, whose value at `e` is `e ^ n v`.

Let `θ` be the element of the Cartan subalgebra at which each root takes its height.  For `y` in the
nilradical, `θ + y` has exactly one eigenvector that differs from `v` by vectors of larger degree,
and it is polynomial in `y`.  The Borel subalgebra acts on its homogeneous parts by first order
operators; those of degree larger than `n` vanish at `e`, hence everywhere.

## Main definitions

* `upperPart K V θ c m`: the sum of the eigenspaces of `θ` for the eigenvalues `c + i`, `m ≤ i`.
* `expansion x v T m`: the homogeneous part of degree `m` of this eigenvector.

## Main results

* `exists_linearMap_of_pow_eq_zero`: the equivariant polynomial map.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module LieAlgebra MvPolynomial

namespace FurtherTheory.GinzburgKazhdan.Generation

section Filtration

variable {K L V : Type*} [Field K] [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V]
  [LieRingModule L V] [LieModule K L V] (θ : L) (c : K)

variable (K V) in
/-- The sum of the eigenspaces of `θ` for the eigenvalues `c + i`, `m ≤ i`. -/
def upperPart (m : ℕ) : Submodule K V :=
  ⨆ i : ℕ, (toEnd K L V θ).eigenspace (c + (m + i : ℕ))

variable {θ c}

/-- Elements of degree at least `a` raise the filtration by `a`. -/
theorem lie_mem_upperPart {S : Set ℤ} {a m : ℕ} (hS : ∀ n ∈ S, (a : ℤ) ≤ n) {y : L}
    (hy : y ∈ gradedPart (K := K) θ S) {w : V} (hw : w ∈ upperPart K V θ c m) :
    ⁅y, w⁆ ∈ upperPart K V θ c (m + a) := by
  refine gradedPart_induction (p := fun y ↦ ⁅y, w⁆ ∈ upperPart K V θ c (m + a))
    (by rw [zero_lie]; exact zero_mem _) (fun y y' hy hy' ↦ by rw [add_lie]; exact add_mem hy hy')
    (fun n hn y hy ↦ ?_) hy
  obtain ⟨d, rfl⟩ := Int.le.dest (hS n hn)
  refine Submodule.iSup_induction (fun i : ℕ ↦ (toEnd K L V θ).eigenspace (c + (m + i : ℕ)))
    (motive := fun w ↦ ⁅y, w⁆ ∈ upperPart K V θ c (m + a)) hw (fun i w hw ↦ ?_)
    (by rw [lie_zero]; exact zero_mem _) (fun w w' hw hw' ↦ by rw [lie_add]; exact add_mem hw hw')
  refine Submodule.mem_iSup_of_mem (d + i) ?_
  rw [End.mem_eigenspace_iff, toEnd_apply_apply] at hw ⊢
  rw [leibniz_lie, hy, hw, smul_lie, lie_smul, ← add_smul]
  congr 1
  push_cast
  ring

/-- The eigenvectors for `c` lie in the filtration. -/
theorem mem_upperPart_zero {v : V} (hv : ⁅θ, v⁆ = c • v) : v ∈ upperPart K V θ c 0 :=
  Submodule.mem_iSup_of_mem 0 <| by
    rwa [Nat.add_zero, Nat.cast_zero, add_zero, End.mem_eigenspace_iff]

variable [CharZero K]

/-- On the part of positive degree `θ - c` is injective. -/
theorem eq_zero_of_mem_upperPart {w : V} (hw : w ∈ upperPart K V θ c 1) (h : ⁅θ, w⁆ = c • w) :
    w = 0 := by
  have hle : upperPart K V θ c 1 ≤ ⨆ μ ≠ c, (toEnd K L V θ).eigenspace μ := iSup_le fun i ↦ by
    refine le_iSup₂_of_le (c + (1 + i : ℕ)) ?_ le_rfl
    rw [Ne, add_eq_left]
    exact_mod_cast (by omega : 1 + i ≠ 0)
  exact Submodule.disjoint_def.1 ((End.eigenspaces_iSupIndep (toEnd K L V θ)) c) w
    (End.mem_eigenspace_iff.2 h) (hle hw)

omit [CharZero K] in
/-- The filtration decreases. -/
theorem upperPart_le {m n : ℕ} (h : m ≤ n) : upperPart K V θ c n ≤ upperPart K V θ c m :=
  iSup_le fun i ↦ le_iSup_of_le (n - m + i) (by rw [← add_assoc, Nat.add_sub_cancel' h])

variable [FiniteDimensional K V]

/-- On the part of positive degree `θ - c` is onto. -/
theorem exists_mem_upperPart {m : ℕ} (hm : 1 ≤ m) {w : V} (hw : w ∈ upperPart K V θ c m) :
    ∃ w' ∈ upperPart K V θ c m, ⁅θ, w'⁆ - c • w' = w := by
  have hθ : ∀ w ∈ upperPart K V θ c m, (toEnd K L V θ - c • 1) w ∈ upperPart K V θ c m := by
    intro w hw
    refine sub_mem ?_ (Submodule.smul_mem _ _ hw)
    refine Submodule.iSup_induction' (p := fun i : ℕ ↦ (toEnd K L V θ).eigenspace (c + (m + i : ℕ)))
      (motive := fun w _ ↦ toEnd K L V θ w ∈ upperPart K V θ c m) (fun i w hw ↦ ?_)
      (by rw [map_zero]; exact zero_mem _)
      (fun w w' _ _ hw hw' ↦ by rw [map_add]; exact add_mem hw hw') hw
    rw [End.mem_eigenspace_iff.1 hw]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem i hw)
  have hinj : Function.Injective ((toEnd K L V θ - c • 1).restrict hθ) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw ↦ Subtype.ext ?_
    exact eq_zero_of_mem_upperPart (upperPart_le hm w.2) (sub_eq_zero.1 (congrArg Subtype.val hw))
  obtain ⟨w', hw'⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨w, hw⟩
  exact ⟨w', w'.2, congrArg Subtype.val hw'⟩

/-- The filtration ends. -/
theorem exists_upperPart_eq_bot : ∃ m, upperPart K V θ c m = ⊥ := by
  have hfin : {i : ℕ | (toEnd K L V θ).HasEigenvalue (c + i)}.Finite :=
    (End.finite_hasEigenvalue (toEnd K L V θ)).preimage fun i _ j _ h ↦ by
      exact_mod_cast add_left_cancel h
  obtain ⟨m, hm⟩ := hfin.bddAbove
  refine ⟨m + 1, iSup_eq_bot.2 fun i ↦ ?_⟩
  by_contra h
  have := hm (show m + 1 + i ∈ {i : ℕ | (toEnd K L V θ).HasEigenvalue (c + i)} from h)
  omega

variable (V θ c) in
/-- An inverse of `θ - c` on the part of positive degree. -/
theorem exists_inverse : ∃ T : V →ₗ[K] V, ∀ m, 1 ≤ m → ∀ w ∈ upperPart K V θ c m,
    T w ∈ upperPart K V θ c m ∧ ⁅θ, T w⁆ - c • T w = w := by
  let D : upperPart K V θ c 1 →ₗ[K] V := (toEnd K L V θ - c • 1) ∘ₗ (upperPart K V θ c 1).subtype
  obtain ⟨g, hg⟩ := D.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun w hw ↦
    Subtype.ext (eq_zero_of_mem_upperPart w.2 (sub_eq_zero.1 hw)))
  refine ⟨(upperPart K V θ c 1).subtype ∘ₗ g, fun m hm w hw ↦ ?_⟩
  obtain ⟨w', hw', rfl⟩ := exists_mem_upperPart hm hw
  rw [show ((upperPart K V θ c 1).subtype ∘ₗ g) (⁅θ, w'⁆ - c • w') = w' from
    congrArg Subtype.val (LinearMap.congr_fun hg ⟨w', upperPart_le hm hw'⟩)]
  exact ⟨hw', rfl⟩

end Filtration

section Polynomials

variable {K L J : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype J]

/-- A linear map that intertwines enough derivations and vanishes at the power of a variable
vanishes. -/
theorem eq_zero_of_linearForm_pow [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]
    [DecidableEq J] {x : J → L} {ξ : J → Dual K L} (hξ : ∀ j k, ξ k (x j) = if k = j then 1 else 0)
    {e : L} (he : e ∈ Submodule.span K (Set.range x)) {k : ℕ}
    {G : MvPolynomial J K →ₗ[K] V} (hG : ∀ j, ∃ z, linearForm ξ ⁅z, e⁆ = X j ∧ ∃ B : V →ₗ[K] V,
      ∀ q, q.IsHomogeneous k → G (polyDerivation x ξ z q) = B (G q))
    (h0 : G (linearForm ξ e ^ k) = 0) {q : MvPolynomial J K} (hq : q.IsHomogeneous k) :
    G q = 0 := by
  suffices h : ∀ i j, i + j = k → ∀ p : MvPolynomial J K, p.IsHomogeneous i →
      G (p * linearForm ξ e ^ j) = 0 by
    simpa using h k 0 rfl q hq
  intro i
  induction i with
  | zero =>
    rintro j rfl p hp
    rw [totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous J).2 hp),
      ← smul_eq_C_mul, map_smul, ← zero_add j, h0, smul_zero]
  | succ i ih =>
    intro j hj p hp
    have h1 (l : J) : G (X l * pderiv l p * linearForm ξ e ^ j) = 0 := by
      obtain ⟨z, hz, B, hB⟩ := hG l
      have hp' : (pderiv l p).IsHomogeneous i := hp.pderiv
      have h2 : polyDerivation x ξ z (pderiv l p * linearForm ξ e ^ (j + 1)) =
          (j + 1) • (X l * pderiv l p * linearForm ξ e ^ j) +
            polyDerivation x ξ z (pderiv l p) * linearForm ξ e ^ (j + 1) := by
        rw [Derivation.leibniz, Derivation.leibniz_pow, polyDerivation_linearForm hξ z he, hz,
          Nat.add_sub_cancel]
        simp only [smul_eq_mul, nsmul_eq_mul]
        ring
      have h3 := hB (pderiv l p * linearForm ξ e ^ (j + 1)) (by
        rw [← hj, add_assoc, add_comm 1]
        exact hp'.mul (by simpa using (isHomogeneous_linearForm ξ e).pow (j + 1)))
      rw [h2, map_add, ih (j + 1) (by omega) _ hp',
        ih (j + 1) (by omega) _ (isHomogeneous_polyDerivation x ξ z hp'), add_zero, map_zero,
        map_nsmul, ← Nat.cast_smul_eq_nsmul K] at h3
      exact (smul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 j.succ_ne_zero)
    have h4 := congrArg (fun p ↦ G (p * linearForm ξ e ^ j)) hp.sum_X_mul_pderiv
    simp only [Finset.sum_mul, map_sum, h1, Finset.sum_const_zero, smul_mul_assoc, map_smul,
      ← Nat.cast_smul_eq_nsmul K] at h4
    exact (smul_eq_zero.1 h4.symm).resolve_left (Nat.cast_ne_zero.2 i.succ_ne_zero)

end Polynomials

section Recursion

variable {K L V J : Type*} [Field K] [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V]
  [LieRingModule L V] [LieModule K L V] [Fintype J] (x : J → L) (v : V) (T : V →ₗ[K] V)

/-- The homogeneous parts of the eigenvector of `θ + y` with constant term `v`, as linear maps on
the polynomials; `T` inverts `θ - c` on vectors of larger degree. -/
def expansion : ℕ → MvPolynomial J K →ₗ[K] V
  | 0 => LinearMap.toSpanSingleton K V v ∘ₗ (aeval (0 : J → K)).toLinearMap
  | m + 1 => -∑ j, T ∘ₗ toEnd K L V (x j) ∘ₗ expansion m ∘ₗ (pderiv j).toLinearMap

/-- The constant term. -/
theorem expansion_zero (q : MvPolynomial J K) : expansion x v T 0 q = aeval (0 : J → K) q • v :=
  rfl

/-- The recursion. -/
theorem expansion_succ (m : ℕ) (q : MvPolynomial J K) :
    expansion x v T (m + 1) q = -T (∑ j, ⁅x j, expansion x v T m (pderiv j q)⁆) := by
  simp [expansion]

variable {x} in
/-- A vector of the subspace acts through its coordinates. -/
theorem sum_lie_smul {ξ : J → Dual K L} {y : L} (hy : ∑ i, ξ i y • x i = y) (w : V) :
    ∑ j, ⁅x j, ξ j y • w⁆ = ⁅y, w⁆ := by
  conv_rhs => rw [← hy, sum_lie]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [lie_smul, smul_lie]

variable {x v T} {θ : L} {c : K} (hx : ∀ j, x j ∈ gradedPart (K := K) θ {n | 0 < n})
  (hv : ⁅θ, v⁆ = c • v) (hT : ∀ m, 1 ≤ m → ∀ w ∈ upperPart K V θ c m,
    T w ∈ upperPart K V θ c m ∧ ⁅θ, T w⁆ - c • T w = w)
include hx hv hT

/-- The parts of degree `m` lie in the part of degree `m` of the filtration. -/
theorem expansion_mem (m : ℕ) (q : MvPolynomial J K) :
    expansion x v T m q ∈ upperPart K V θ c m := by
  induction m generalizing q with
  | zero =>
    exact Submodule.smul_mem _ _ (mem_upperPart_zero hv)
  | succ m ih =>
    rw [expansion_succ]
    exact neg_mem (hT _ m.succ_pos _ (sum_mem fun j _ ↦
      lie_mem_upperPart (a := 1) (fun n hn ↦ hn) (hx j) (ih _))).1

/-- The parts solve the eigenvector equation recursively. -/
theorem lie_expansion_succ (m : ℕ) (q : MvPolynomial J K) :
    ⁅θ, expansion x v T (m + 1) q⁆ - c • expansion x v T (m + 1) q =
      -∑ j, ⁅x j, expansion x v T m (pderiv j q)⁆ := by
  rw [expansion_succ, lie_neg, smul_neg, neg_sub_neg, ← neg_sub, (hT (m + 1) m.succ_pos _ (sum_mem
    fun j _ ↦ lie_mem_upperPart (a := 1) (fun n hn ↦ hn) (hx j)
      (expansion_mem hx hv hT m _))).2]

/-- The value at the power of the variable of a vector of degree one. -/
theorem expansion_linearForm_pow [CharZero K] {ξ : J → Dual K L} {e : L}
    (he : ∑ i, ξ i e • x i = e) (hθe : ⁅θ, e⁆ = e) (m : ℕ) :
    expansion x v T m (linearForm ξ e ^ m) = (-1 : K) ^ m • (toEnd K L V e ^ m) v := by
  have hpow (m : ℕ) : ⁅θ, (toEnd K L V e ^ m) v⁆ = (c + m) • (toEnd K L V e ^ m) v := by
    induction m with
    | zero => simpa using hv
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, toEnd_apply_apply, leibniz_lie, hθe, ih, lie_smul]
      push_cast
      module
  induction m with
  | zero => simp [expansion_zero]
  | succ m ih =>
    refine sub_eq_zero.1 (eq_zero_of_mem_upperPart (θ := θ) (c := c) (sub_mem
      (upperPart_le (by omega) (expansion_mem hx hv hT (m + 1) _)) (Submodule.smul_mem _ _
        (Submodule.mem_iSup_of_mem m (End.mem_eigenspace_iff.2 ?_)))) ?_)
    · rw [toEnd_apply_apply, hpow, add_comm m 1]
    · have h := lie_expansion_succ hx hv hT m (linearForm ξ e ^ (m + 1))
      have h1 : ∑ j, ⁅x j, expansion x v T m (pderiv j (linearForm ξ e ^ (m + 1)))⁆ =
          ((m + 1 : K) * (-1) ^ m) • (toEnd K L V e ^ (m + 1)) v := by
        rw [pow_succ' (toEnd K L V e), Module.End.mul_apply, toEnd_apply_apply, mul_smul,
          ← lie_smul, ← ih, ← lie_smul, ← sum_lie_smul he]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Derivation.leibniz_pow, pderiv_linearForm, Nat.add_sub_cancel, smul_eq_mul, mul_comm,
          ← smul_eq_C_mul, map_nsmul, map_smul, smul_comm, ← Nat.cast_smul_eq_nsmul K]
        push_cast
        rfl
      rw [h1, sub_eq_iff_eq_add] at h
      rw [lie_sub, h, lie_smul, hpow]
      push_cast
      module

variable {ξ : J → Dual K L} {z : L} {k : K} (hz : z ∈ gradedPart (K := K) θ {n | 0 ≤ n})
  (hzx : ∀ j, ∑ i, ξ i ⁅z, x j⁆ • x i = ⁅z, x j⁆) (hzθ : ∑ i, ξ i ⁅z, θ⁆ • x i = ⁅z, θ⁆)
  (hzv : ⁅z, v⁆ - k • v ∈ upperPart K V θ c 1)
include hz hzx hzθ hzv

/-- An element of the parabolic subalgebra acts on the homogeneous parts by a first order
operator. -/
theorem lie_expansion [CharZero K] {m : ℕ} {q : MvPolynomial J K} (hq : q.IsHomogeneous m) :
    ⁅z, expansion x v T m q⁆ - k • expansion x v T m q =
      expansion x v T (m + 1) (linearForm ξ ⁅z, θ⁆ * q) +
        expansion x v T m (polyDerivation x ξ z q) := by
  have hstep (w : V) : ⁅θ, ⁅z, w⁆ - k • w⁆ - c • (⁅z, w⁆ - k • w) =
      (⁅z, ⁅θ, w⁆ - c • w⁆ - k • (⁅θ, w⁆ - c • w)) - ⁅⁅z, θ⁆, w⁆ := by
    rw [lie_sub, lie_smul, leibniz_lie, ← lie_skew, neg_lie, lie_sub, lie_smul]
    module
  have hmul (m : ℕ) (q : MvPolynomial J K) :
      ∑ j, ⁅x j, expansion x v T m (pderiv j (linearForm ξ ⁅z, θ⁆ * q))⁆ =
        ∑ j, ⁅x j, expansion x v T m (linearForm ξ ⁅z, θ⁆ * pderiv j q)⁆ +
          ⁅⁅z, θ⁆, expansion x v T m q⁆ := by
    rw [← sum_lie_smul hzθ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Derivation.leibniz, pderiv_linearForm, smul_eq_mul, smul_eq_mul, mul_comm q,
      ← smul_eq_C_mul, map_add, map_smul, lie_add]
  have hmem {m n : ℕ} (h : n ≤ m) (q) : expansion x v T m q ∈ upperPart K V θ c n :=
    upperPart_le h (expansion_mem hx hv hT m q)
  have hlie {m n : ℕ} (h : n ≤ m) (q) : ⁅z, expansion x v T m q⁆ ∈ upperPart K V θ c n :=
    lie_mem_upperPart (a := 0) (fun n hn ↦ hn) hz (hmem h q)
  have hsub {a b : V} (h : ⁅θ, a⁆ - c • a = ⁅θ, b⁆ - c • b) : ⁅θ, a - b⁆ = c • (a - b) := by
    rw [lie_sub, smul_sub, sub_eq_sub_iff_sub_eq_sub, h]
  rw [← sub_eq_zero]
  induction m generalizing q with
  | zero =>
    have h0 (y : L) (p : MvPolynomial J K) : expansion x v T 0 (linearForm ξ y * p) = 0 := by
      rw [expansion_zero, map_mul, linearForm, map_sum]
      simp
    have h1 : expansion x v T 0 (polyDerivation x ξ z q) = 0 := by
      rw [polyDerivation_apply, map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ h0 ..
    refine eq_zero_of_mem_upperPart (θ := θ) (c := c) ?_ (hsub ?_)
    · rw [h1, add_zero, expansion_zero, lie_smul, smul_comm, ← smul_sub]
      exact sub_mem (Submodule.smul_mem _ _ hzv) (hmem le_rfl _)
    · have h2 : ⁅θ, expansion x v T 0 q⁆ - c • expansion x v T 0 q = 0 := by
        rw [expansion_zero, lie_smul, hv, smul_comm, sub_self]
      rw [h1, add_zero, hstep, lie_expansion_succ hx hv hT, hmul, h2]
      simp [h0]
  | succ m ih =>
    refine eq_zero_of_mem_upperPart (θ := θ) (c := c) ?_ (hsub ?_)
    · exact sub_mem (sub_mem (hlie (by omega) q) (Submodule.smul_mem _ _ (hmem (by omega) q)))
        (add_mem (hmem (by omega) _) (hmem (by omega) _))
    · rw [hstep, lie_expansion_succ hx hv hT, lie_add, smul_add, add_sub_add_comm,
        lie_expansion_succ hx hv hT, lie_expansion_succ hx hv hT, hmul]
      have h3 : ∑ j, ⁅x j, expansion x v T m (pderiv j (polyDerivation x ξ z q))⁆ =
          ∑ j, ⁅x j, expansion x v T m (polyDerivation x ξ z (pderiv j q))⁆ +
            ∑ j, ⁅⁅z, x j⁆, expansion x v T m (pderiv j q)⁆ := by
        have h (j : J) : pderiv j (polyDerivation x ξ z q) = polyDerivation x ξ z (pderiv j q) +
            ∑ k, ξ j ⁅z, x k⁆ • pderiv k q := by
          have h := congrArg Subtype.val (derivPoly_polyAction x ξ m z j ⟨q, hq⟩)
          rwa [Submodule.coe_add, AddSubmonoidClass.coe_finsetSum] at h
        simp_rw [h, map_add, lie_add, Finset.sum_add_distrib, map_sum, map_smul, lie_sum]
        rw [Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ sum_lie_smul (hzx j) _
      have h4 (j : J) : ⁅z, ⁅x j, expansion x v T m (pderiv j q)⁆⁆ -
          k • ⁅x j, expansion x v T m (pderiv j q)⁆ =
          ⁅x j, expansion x v T (m + 1) (linearForm ξ ⁅z, θ⁆ * pderiv j q)⁆ +
          ⁅x j, expansion x v T m (polyDerivation x ξ z (pderiv j q))⁆ +
            ⁅⁅z, x j⁆, expansion x v T m (pderiv j q)⁆ := by
        rw [← lie_add, ← sub_eq_zero.1 (ih hq.pderiv), leibniz_lie, lie_sub, lie_smul]
        abel
      have h5 := Finset.sum_congr (rfl : Finset.univ = (Finset.univ : Finset J)) fun j _ ↦ h4 j
      rw [Finset.sum_sub_distrib, ← lie_sum, ← Finset.smul_sum, Finset.sum_add_distrib,
        Finset.sum_add_distrib] at h5
      rw [h3, lie_neg, smul_neg, sub_eq_iff_eq_add.1 h5]
      abel

end Recursion

section Cartan

open LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (rootSystem H).Base}
  {V : Type*} [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
  {κ : Dual K H} {v : V}

/-- The parabolic subalgebra preserves a weight vector up to vectors of larger degree, and moves
the principal element by vectors of positive degree. -/
theorem lie_sub_smul_mem_upperPart (hv : ∀ h : H, ⁅(h : L), v⁆ = κ h • v) {z : L}
    (hz : z ∈ parabolic (K := K) (principalElement b : L)) :
    ⁅z, (principalElement b : L)⁆ ∈ gradedPart (K := K) (principalElement b : L) {n | 0 < n} ∧
      ⁅z, v⁆ - cartanForm κ z • v ∈
        upperPart K V (principalElement b : L) (κ (principalElement b)) 1 := by
  refine gradedPart_induction (p := fun z ↦
      ⁅z, (principalElement b : L)⁆ ∈ gradedPart (K := K) (principalElement b : L) {n | 0 < n} ∧
      ⁅z, v⁆ - cartanForm κ z • v ∈
        upperPart K V (principalElement b : L) (κ (principalElement b)) 1)
    (by simp) (fun z z' h h' ↦ ?_) (fun n hn z hz ↦ ?_) hz
  · rw [add_lie, add_lie, map_add, add_smul, add_sub_add_comm]
    exact ⟨add_mem h.1 h'.1, add_mem h.2 h'.2⟩
  · rcases (show 0 ≤ n from hn).eq_or_lt with rfl | hn
    · rw [Int.cast_zero, zero_smul] at hz
      lift z to H using mem_of_lie_principalElement_eq_zero hz
      rw [← lie_skew, hz, hv, cartanForm_coe, sub_self, neg_zero]
      exact ⟨zero_mem _, zero_mem _⟩
    · have hz' : z ∈ gradedPart (K := K) (principalElement b : L) {n | 0 < n} :=
        Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hn (End.mem_eigenspace_iff.2 hz))
      have h0 : cartanForm κ z = 0 := by
        have h1 : ⁅(((cartanEquivDual H).symm κ : H) : L), (principalElement b : L)⁆ = 0 :=
          congrArg Subtype.val (trivial_lie_zero H H _ (principalElement b))
        have h2 := traceForm_apply_lie_apply K L L ((cartanEquivDual H).symm κ : L)
          (principalElement b : L) z
        rw [h1, hz, map_zero, LinearMap.zero_apply, map_smul, eq_comm, smul_eq_zero] at h2
        exact h2.resolve_left (Int.cast_ne_zero.2 hn.ne')
      rw [← lie_skew, hz, h0, zero_smul, sub_zero]
      exact ⟨neg_mem (Submodule.smul_mem _ _ hz'),
        lie_mem_upperPart (a := 1) (m := 0) (fun n hn ↦ hn) hz' (mem_upperPart_zero (hv _))⟩

/-- **Polynomials with a prescribed leading term.** If a principal nilpotent element `e` takes a
weight vector to zero in `n + 1` steps, its image in `n` steps is the value at `e` of a homogeneous
polynomial map of degree `n` on the nilradical, equivariant for the Borel subalgebra up to the
weight. -/
theorem exists_linearMap_of_pow_eq_zero {J : Type*} [Fintype J] [DecidableEq J] {x : J → L}
    {ξ : J → Dual K L} (hξ : ∀ j k, ξ k (x j) = if k = j then 1 else 0)
    (hx : Submodule.span K (Set.range x) = gradedPart (principalElement b : L) {n | 0 < n})
    {e : L} {c : H.root → L} (hc : ∀ i ∈ b.support, c i ∈ rootSpace H (i.1 : H → K) ∧ c i ≠ 0)
    (he : e = ∑ i ∈ b.support, c i) [FiniteDimensional K V]
    (hv : ∀ h : H, ⁅(h : L), v⁆ = κ h • v) {n : ℕ} (hn : (toEnd K L V e ^ (n + 1)) v = 0) :
    ∃ φ : Poly K J n →ₗ[K] V,
      (∀ z ∈ parabolic (K := K) (principalElement b : L), ∀ q,
        ⁅z, φ q⁆ = φ (polyAction x ξ n z q) + cartanForm κ z • φ q) ∧
      φ ⟨linearForm ξ e ^ n, by simpa using (isHomogeneous_linearForm ξ e).pow n⟩ =
        (toEnd K L V e ^ n) v := by
  have hspan {y : L} (hy : y ∈ gradedPart (K := K) (principalElement b : L) {n | 0 < n}) :
      ∑ i, ξ i y • x i = y :=
    sum_smul_eq_of_mem_span hξ (hx ▸ hy)
  have hxm (j : J) : x j ∈ gradedPart (K := K) (principalElement b : L) {n | 0 < n} :=
    hx ▸ Submodule.subset_span ⟨j, rfl⟩
  have hθe : ⁅(principalElement b : L), e⁆ = e := by
    rw [he, lie_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [lie_principalElement (hc i hi).1, b.height_one_of_mem_support hi, Int.cast_one, one_smul]
  have hem : e ∈ gradedPart (K := K) (principalElement b : L) {n | 0 < n} :=
    Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (show (0 : ℤ) < 1 from one_pos)
      (End.mem_eigenspace_iff.2 (by simpa using hθe)))
  obtain ⟨T, hT⟩ := exists_inverse V (principalElement b : L) (κ (principalElement b))
  have hE {z : L} (hz : z ∈ parabolic (K := K) (principalElement b : L)) {m : ℕ}
      {q : MvPolynomial J K} (hq : q.IsHomogeneous m) : ⁅z, expansion x v T m q⁆ =
        expansion x v T (m + 1) (linearForm ξ ⁅z, (principalElement b : L)⁆ * q) +
          expansion x v T m (polyDerivation x ξ z q) + cartanForm κ z • expansion x v T m q := by
    have hz' := lie_sub_smul_mem_upperPart hv hz
    rw [← lie_expansion hxm (hv _) hT hz (fun j ↦ hspan ?_) (hspan hz'.1) hz'.2 hq,
      sub_add_cancel]
    exact lie_mem_gradedPart (fun m hm n hn ↦ add_pos_of_nonneg_of_pos hm hn) hz (hxm j)
  obtain ⟨M, hM⟩ := exists_upperPart_eq_bot (K := K) (V := V) (θ := (principalElement b : L))
    (c := κ (principalElement b))
  have hvan (d : ℕ) : ∀ m, n < m → M ≤ m + d → ∀ q : MvPolynomial J K, q.IsHomogeneous m →
      expansion x v T m q = 0 := by
    induction d with
    | zero =>
      intro m _ hm q _
      have h := upperPart_le hm (expansion_mem hxm (hv _) hT m q)
      rwa [hM] at h
    | succ d ih =>
      intro m hnm hm q hq
      refine eq_zero_of_linearForm_pow hξ (hx ▸ hem) (fun j ↦ ?_) ?_ hq
      · obtain ⟨z, hz, hzj⟩ := exists_mem_parabolic_lie_eq hc (hxm j)
        refine ⟨z, ?_, toEnd K L V z - cartanForm κ z • 1, fun q hq ↦ ?_⟩
        · rw [he, hzj]
          simp [linearForm, hξ]
        · have h := ih (m + 1) (by omega) (by omega)
            (linearForm ξ ⁅z, (principalElement b : L)⁆ * q) (by
              rw [add_comm]; exact (isHomogeneous_linearForm ξ _).mul hq)
          rw [LinearMap.sub_apply, toEnd_apply_apply, hE hz hq, h, zero_add]
          exact (add_sub_cancel_right _ _).symm
      · rw [expansion_linearForm_pow hxm (hv _) hT (hspan hem) hθe, ← Nat.sub_add_cancel hnm,
          pow_add (toEnd K L V e), Module.End.mul_apply, hn, map_zero, smul_zero]
  refine ⟨(-1 : K) ^ n • expansion x v T n ∘ₗ (homogeneousSubmodule J K n).subtype,
    fun z hz q ↦ ?_, ?_⟩
  · have h := hvan M (n + 1) n.lt_succ_self (by omega)
      (linearForm ξ ⁅z, (principalElement b : L)⁆ * q) (by
        rw [add_comm]; exact (isHomogeneous_linearForm ξ _).mul q.2)
    change ⁅z, (-1 : K) ^ n • expansion x v T n q⁆ = (-1 : K) ^ n • expansion x v T n
      (polyDerivation x ξ z q) + cartanForm κ z • (-1 : K) ^ n • expansion x v T n q
    rw [lie_smul, hE hz q.2, h, zero_add, smul_add, smul_comm (cartanForm κ z)]
  · change (-1 : K) ^ n • expansion x v T n (linearForm ξ e ^ n) = _
    rw [expansion_linearForm_pow hxm (hv _) hT (hspan hem) hθe, smul_smul, ← mul_pow, neg_one_mul,
      neg_neg, one_pow, one_smul]

end Cartan

end FurtherTheory.GinzburgKazhdan.Generation
