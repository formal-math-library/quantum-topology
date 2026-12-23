/-
C*-norms on finite-dimensional algebras with an adjoint.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# The C*-norm of a finite-dimensional star algebra

A finite-dimensional algebra over `ℝ` or `ℂ` with an adjoint has at most one C*-norm, by comparing
the powers of `star a * a` under two norms.  It has one as soon as it has an inner product for
which left multiplication by `star a` is adjoint to left multiplication by `a`: the operator norm
of left multiplication.

## Main results

* `FurtherTheory.cStarNorm_unique`: two C*-norms are equal.
* `FurtherTheory.exists_cStarNorm_of_inner`: the operator norm of left multiplication.
-/

universe u w

namespace FurtherTheory

variable {𝕜 : Type w} [RCLike 𝕜] {A : Type u} [Ring A] [Algebra 𝕜 A] [StarRing A]

/-- The axioms of a C*-norm, for a function on an algebra with an adjoint. -/
structure IsCStarNorm (𝕜 : Type w) [RCLike 𝕜] [Algebra 𝕜 A] (N : A → ℝ) : Prop where
  eq_zero : ∀ x, N x = 0 ↔ x = 0
  add_le : ∀ x y, N (x + y) ≤ N x + N y
  smul : ∀ (c : 𝕜) (x : A), N (c • x) = ‖c‖ * N x
  mul_le : ∀ x y, N (x * y) ≤ N x * N y
  star_mul_self : ∀ x, N (star x * x) = N x ^ 2

namespace IsCStarNorm

variable {N M : A → ℝ}

/-- A C*-norm does not see the sign. -/
theorem neg (hN : IsCStarNorm 𝕜 N) (x : A) : N (-x) = N x := by
  rw [show -x = (-1 : 𝕜) • x by rw [neg_one_smul], hN.smul, norm_neg, norm_one, one_mul]

/-- A C*-norm is not negative. -/
theorem nonneg (hN : IsCStarNorm 𝕜 N) (x : A) : 0 ≤ N x := by
  have h := hN.add_le x (-x)
  rw [add_neg_cancel, (hN.eq_zero 0).2 rfl, hN.neg] at h
  linarith

/-- In finite dimension one C*-norm is bounded by a multiple of any other. -/
theorem exists_le_mul [FiniteDimensional 𝕜 A] (hN : IsCStarNorm 𝕜 N) (hM : IsCStarNorm 𝕜 M) :
    ∃ C, 0 < C ∧ ∀ x, N x ≤ C * M x := by
  let g : AddGroupNorm A :=
    { toFun := M
      map_zero' := (hM.eq_zero 0).2 rfl
      add_le' := hM.add_le
      neg' := hM.neg
      eq_zero_of_map_eq_zero' := fun x h => (hM.eq_zero x).1 h }
  let : NormedAddCommGroup A := g.toNormedAddCommGroup
  let : NormedSpace 𝕜 A :=
    { norm_smul_le := fun c x => (hM.smul c x).le }
  let b := Module.finBasis 𝕜 A
  refine ⟨(∑ i, ‖LinearMap.toContinuousLinearMap (b.coord i)‖ * N (b i)) + 1, ?_, fun x => ?_⟩
  · have : (0 : ℝ) ≤ ∑ i, ‖LinearMap.toContinuousLinearMap (b.coord i)‖ * N (b i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hN.nonneg _)
    linarith
  · have hsum : ∀ (s : Finset (Fin (Module.finrank 𝕜 A))) (f : Fin (Module.finrank 𝕜 A) → A),
        N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := fun s f =>
      Finset.le_sum_of_subadditive N ((hN.eq_zero 0).2 rfl).le hN.add_le s f
    calc N x = N (∑ i, b.coord i x • b i) := congrArg N (b.sum_repr x).symm
      _ ≤ ∑ i, N (b.coord i x • b i) := hsum _ _
      _ ≤ ∑ i, ‖LinearMap.toContinuousLinearMap (b.coord i)‖ * N (b i) * M x := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hN.smul, mul_right_comm]
        exact mul_le_mul_of_nonneg_right
          ((LinearMap.toContinuousLinearMap (b.coord i)).le_opNorm x) (hN.nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hM.nonneg x)

/-- A self-adjoint element's powers with exponent a power of two have the powers of its norm. -/
theorem pow_two_pow (hN : IsCStarNorm 𝕜 N) {a : A} (ha : star a = a) (n : ℕ) :
    N (a ^ 2 ^ n) = N a ^ 2 ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_one, pow_one]
  | succ n ih =>
    rw [pow_succ 2 n, pow_mul, pow_two]
    nth_rewrite 1 [show a ^ 2 ^ n = star (a ^ 2 ^ n) by rw [star_pow, ha]]
    rw [hN.star_mul_self, ih, ← pow_mul]

/-- Of two C*-norms the first is at most the second. -/
theorem le [FiniteDimensional 𝕜 A] (hN : IsCStarNorm 𝕜 N) (hM : IsCStarNorm 𝕜 M) (x : A) :
    N x ≤ M x := by
  obtain ⟨C, hC, hle⟩ := hN.exists_le_mul hM
  have key : ∀ a : A, star a = a → N a ≤ M a := by
    intro a ha
    by_contra h
    rw [not_le] at h
    rcases eq_or_lt_of_le (hM.nonneg a) with h0 | h0
    · rw [(hN.eq_zero a).2 ((hM.eq_zero a).1 h0.symm), ← h0] at h
      exact lt_irrefl _ h
    · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C ((one_lt_div h0).2 h)
      have hn' : C < (N a / M a) ^ 2 ^ n :=
        hn.trans_le (pow_le_pow_right₀ ((one_lt_div h0).2 h).le n.lt_two_pow_self.le)
      rw [div_pow, lt_div_iff₀ (pow_pos h0 _), ← hM.pow_two_pow ha, ← hN.pow_two_pow ha] at hn'
      exact absurd (hle _) (not_le.2 hn')
  have h2 : N x ^ 2 ≤ M x ^ 2 := by
    rw [← hN.star_mul_self, ← hM.star_mul_self]
    exact key _ (by rw [star_mul, star_star])
  exact (pow_le_pow_iff_left₀ (hN.nonneg x) (hM.nonneg x) two_ne_zero).1 h2

end IsCStarNorm

/-- A finite-dimensional algebra with an adjoint has at most one C*-norm. -/
theorem cStarNorm_unique [FiniteDimensional 𝕜 A] {N M : A → ℝ} (hN : IsCStarNorm 𝕜 N)
    (hM : IsCStarNorm 𝕜 M) : N = M :=
  funext fun x => le_antisymm (hN.le hM x) (hM.le hN x)

/-- A finite-dimensional algebra with an adjoint and an inner product for which multiplication by
`star a` is adjoint to multiplication by `a` has exactly one C*-norm. -/
theorem exists_cStarNorm_of_inner [FiniteDimensional 𝕜 A]
    (c : InnerProductSpace.Core 𝕜 A)
    (hadj : ∀ a x y : A, c.inner (star a * x) y = c.inner x (a * y)) :
    ∃! N : A → ℝ, IsCStarNorm 𝕜 N := by
  let : NormedAddCommGroup A := c.toNormedAddCommGroup
  let : InnerProductSpace 𝕜 A := InnerProductSpace.ofCore c.toCore
  have : CompleteSpace A := FiniteDimensional.complete 𝕜 A
  let π : A → (A →L[𝕜] A) := fun a => LinearMap.toContinuousLinearMap (LinearMap.mulLeft 𝕜 a)
  have hπ : ∀ a x, π a x = a * x := fun _ _ => rfl
  have hstar : ∀ a, π (star a) = ContinuousLinearMap.adjoint (π a) := fun a =>
    (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => by
      rw [hπ, hπ]
      exact hadj a x y
  refine existsUnique_of_exists_of_unique ⟨fun a => ‖π a‖, ⟨fun a => ?_, fun a b => ?_,
    fun r a => ?_, fun a b => ?_, fun a => ?_⟩⟩ fun N M hN hM => cStarNorm_unique hN hM
  · rw [norm_eq_zero]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 := congrArg (fun T : A →L[𝕜] A => T 1) h
      simpa [hπ] using h1
    · ext x
      simp [hπ, h]
  · refine le_of_eq_of_le (congrArg _ ?_) (norm_add_le (π a) (π b))
    ext x
    simp [hπ, add_mul]
  · refine (congrArg _ ?_).trans (norm_smul r (π a))
    ext x
    simp [hπ]
  · refine le_of_eq_of_le (congrArg _ ?_) ((π a).opNorm_comp_le (π b))
    ext x
    simp [hπ, mul_assoc]
  · rw [pow_two, ← ContinuousLinearMap.norm_adjoint_comp_self (π a), ← hstar]
    refine congrArg _ ?_
    ext x
    simp [hπ, mul_assoc]

end FurtherTheory
