import Canon.Lemmas.GradedModule.SimpleBasic
import Mathlib.Data.Int.LeastGreatest

/-!
# The corner of a graded simple module

Let `M` be a graded simple module over a graded ring `A` and `f` an idempotent of degree `0`.
The corner ring `f A f` acts on `f M = {x | f x = x}`.

* `GradedModuleCatB.IsSimple.corner`: a homogeneous subgroup of `f M` that is stable under the
  corner ring is `0` or `f M`, so that `f M` is graded simple over `f A f` when it is not zero.
* `GradedModuleCatB.IsSimple.corner_smul_eq_zero`: over a ring that is bounded below, an element
  `z` of positive degree that commutes with `f` and whose image `z (f M)` is stable under the
  corner ring kills `f M`. The image is `0` or `f M`; in the second case a nonzero homogeneous
  element of `f M` of the lowest degree would be `z` times an element of lower degree.
-/

universe u w

open DirectSum

namespace GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜] {M : GradedModuleCatB 𝒜}

/-- The components of the product of a homogeneous element `a` of degree `i` of the ring with an
element `x` of the module: the component of degree `i + n` of `a • x` is `a` times the component
of degree `n` of `x`. -/
theorem decompose_smul_of_mem_left [Decomposition M.deg] {i : ℤ} {a : A} (ha : a ∈ 𝒜 i) (x : M)
    (n : ℤ) : (decompose M.deg (a • x) (i + n) : M) = a • (decompose M.deg x n : M) := by
  induction x using DirectSum.Decomposition.inductionOn M.deg with
  | zero => simp
  | @homogeneous l y =>
    by_cases h : n = l
    · subst h
      rw [decompose_of_mem_same M.deg (M.smul_mem ha y.2), decompose_of_mem_same M.deg y.2]
    · rw [decompose_of_mem_ne M.deg (M.smul_mem ha y.2) (by omega),
        decompose_of_mem_ne M.deg y.2 (Ne.symm h), smul_zero]
  | add y y' hy hy' =>
    rw [smul_add, decompose_add, DirectSum.add_apply, AddMemClass.coe_add, hy, hy',
      decompose_add, DirectSum.add_apply, AddMemClass.coe_add, smul_add]

set_option linter.unusedVariables false in
/-- Let `f` be an idempotent of degree `0`. A homogeneous subgroup of `f M` that is stable under
the corner ring `f A f` is `0` or `f M`, when `M` is graded simple. (The proof uses of `f` only
that it fixes the subgroup.) -/
theorem IsSimple.corner (hM : M.IsSimple) {f : A} (hf : f * f = f) (hf0 : f ∈ 𝒜 0)
    (N : AddSubgroup M) (hN : ∀ x ∈ N, f • x = x)
    (hhom : ∀ x ∈ N, x ∈ AddSubgroup.closure {y : M | y ∈ N ∧ ∃ n, y ∈ M.deg n})
    (hstab : ∀ (r : A), ∀ x ∈ N, (f * r * f) • x ∈ N) :
    N = ⊥ ∨ ∀ x : M, f • x = x → x ∈ N := by
  have hNP : ∀ x ∈ N, x ∈ Submodule.span A {y : M | y ∈ N ∧ ∃ n, y ∈ M.deg n} := fun x hx =>
    (AddSubgroup.closure_le (K := (Submodule.span A _).toAddSubgroup)).2 Submodule.subset_span
      (hhom x hx)
  rcases hM.2 _ (isHomogeneous_span (s := {y : M | y ∈ N ∧ ∃ n, y ∈ M.deg n})
    fun x hx => hx.2) with h | h
  · exact Or.inl ((AddSubgroup.eq_bot_iff_forall _).2 fun x hx =>
      (Submodule.mem_bot A).1 (h ▸ hNP x hx))
  · refine Or.inr fun x hx => ?_
    have key : ∀ y ∈ Submodule.span A {y : M | y ∈ N ∧ ∃ n, y ∈ M.deg n}, ∀ r : A,
        (f * r) • y ∈ N := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        intro r
        have h1 := hstab r y hy.1
        rwa [mul_smul, hN y hy.1] at h1
      | zero => intro r; rw [smul_zero]; exact zero_mem _
      | add y y' _ _ hy hy' => intro r; rw [smul_add]; exact add_mem (hy r) (hy' r)
      | smul a y _ hy =>
        intro r
        rw [← mul_smul, mul_assoc]
        exact hy (r * a)
    have h1 := key x (h ▸ Submodule.mem_top) 1
    rwa [mul_one, hx] at h1

/-- An element `z` of positive degree that commutes with `f` and whose image `z (f M)` is stable
under the corner ring kills `f M`, when `M` is graded simple and the ring is bounded below. -/
theorem IsSimple.corner_smul_eq_zero (hM : M.IsSimple)
    (hbdd : ∃ n₀ : ℤ, ∀ n < n₀, ∀ a ∈ 𝒜 n, a = 0)
    {f : A} (hf : f * f = f) (hf0 : f ∈ 𝒜 0) {z : A} {d : ℤ} (hd : 0 < d) (hz : z ∈ 𝒜 d)
    (hzf : z * f = f * z)
    (hstab : ∀ r : A, ∀ x : M, f • x = x →
      ∃ x' : M, f • x' = x' ∧ (f * r * f) • (z • x) = z • x') :
    ∀ x : M, f • x = x → z • x = 0 := by
  classical
  let _ : Decomposition M.deg := M.isInternal.chooseDecomposition
  -- the components of an element of `f M` lie in `f M`
  have hcomp : ∀ x : M, f • x = x → ∀ n,
      f • (decompose M.deg x n : M) = (decompose M.deg x n : M) := fun x hx n => by
    have h1 := decompose_smul_of_mem_left hf0 x n
    rw [hx, zero_add] at h1
    exact h1.symm
  -- the subgroup `z (f M)`
  let N : AddSubgroup M :=
    { carrier := {y | ∃ x : M, f • x = x ∧ z • x = y}
      zero_mem' := ⟨0, smul_zero f, smul_zero z⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩
        exact ⟨x + x', by rw [smul_add, hx, hx'], smul_add z x x'⟩
      neg_mem' := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨-x, by rw [smul_neg, hx], smul_neg z x⟩ }
  have hN : ∀ y ∈ N, f • y = y := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← mul_smul, ← hzf, mul_smul, hx]
  have hhom : ∀ y ∈ N, y ∈ AddSubgroup.closure {y : M | y ∈ N ∧ ∃ n, y ∈ M.deg n} := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← sum_support_decompose M.deg x, Finset.smul_sum]
    exact sum_mem fun n _ => AddSubgroup.subset_closure
      ⟨⟨_, hcomp x hx n, rfl⟩, d + n, M.smul_mem hz (decompose M.deg x n).2⟩
  have hstabN : ∀ (r : A), ∀ y ∈ N, (f * r * f) • y ∈ N := by
    rintro r _ ⟨x, hx, rfl⟩
    obtain ⟨x', hx', h⟩ := hstab r x hx
    exact ⟨x', hx', h.symm⟩
  rcases hM.corner hf hf0 N hN hhom hstabN with h | h
  · intro x hx
    have h1 : z • x ∈ N := ⟨x, hx, rfl⟩
    rw [h] at h1
    exact AddSubgroup.mem_bot.1 h1
  · -- `f M = z (f M)`: a nonzero homogeneous element of `f M` of the lowest degree is `z` times
    -- an element of lower degree
    have hzero : ∀ x : M, f • x = x → x = 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨x₀, hx₀, hne⟩ := hcon
      obtain ⟨n₁, hn₁⟩ := hM.exists_deg_eq_bot hbdd
      have hex : ∃ m : ℤ, ∃ y ∈ M.deg m, f • y = y ∧ y ≠ 0 := by
        by_contra hcon'
        push Not at hcon'
        refine hne ?_
        rw [← sum_support_decompose M.deg x₀]
        exact Finset.sum_eq_zero fun n _ =>
          hcon' n _ (decompose M.deg x₀ n).2 (hcomp x₀ hx₀ n)
      have hbd : ∃ b : ℤ, ∀ m : ℤ, (∃ y ∈ M.deg m, f • y = y ∧ y ≠ 0) → b ≤ m := by
        refine ⟨n₁, fun m ⟨y, hy, _, hy0⟩ => ?_⟩
        by_contra hlt
        rw [hn₁ m (not_le.1 hlt)] at hy
        exact hy0 (AddSubgroup.mem_bot.1 hy)
      obtain ⟨m, ⟨y, hy, hfy, hy0⟩, hmin⟩ := Int.exists_least_of_bdd hbd hex
      obtain ⟨x, hx, hzx⟩ := h y hfy
      have h1 := decompose_smul_of_mem_left hz x (m - d)
      rw [hzx, add_sub_cancel, decompose_of_mem_same M.deg hy] at h1
      have h2 := hmin (m - d) ⟨_, (decompose M.deg x (m - d)).2, hcomp x hx _, fun h0 => hy0 ?_⟩
      · omega
      · rw [h1, h0, smul_zero]
    intro x hx
    rw [hzero x hx, smul_zero]

end GradedModuleCatB
