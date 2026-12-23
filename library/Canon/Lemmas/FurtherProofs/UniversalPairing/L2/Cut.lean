/-
Cutting vectors that are close to a sequence of subspaces along an equivalence relation.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Vectors close to a sequence of subspaces

An infinite set `N` is mapped to finite sets `Q k` such that every finite subset of `N` is
eventually embedded, and each `ℝ ^ Q k` carries a subspace `E k`.  Suppose that the orthogonal
projections onto the `E k` are approximated, on every basis vector, by functions on `N` which are
supported in one class of an equivalence relation.  Then a finitely supported function on `N`
whose images are close to the `E k` stays so when it is cut down to a union of classes.

## Main definitions

* `Canon.ProfiniteBoundary.pushVec f`: the vector of sums of a finitely supported function over the
  fibres of `f`.

## Main results

* `Canon.ProfiniteBoundary.eventually_norm_filter_sub_starProjection_le`: cutting along the
  relation.
-/

open Filter

open scoped RealInnerProductSpace

noncomputable section

namespace Canon.ProfiniteBoundary

variable {N : Type*}

/-- A linear map on finitely supported functions is given by its values on the basis. -/
theorem map_eq_sum_smul_single {V : Type*} [AddCommMonoid V] [Module ℝ V] (T : (N →₀ ℝ) →ₗ[ℝ] V)
    {s : Finset N} {z : N →₀ ℝ} (hz : z.support ⊆ s) :
    T z = ∑ n ∈ s, z n • T (Finsupp.single n 1) := by
  conv_lhs => rw [← z.sum_single, Finsupp.sum_of_support_subset _ hz _ (by simp)]
  rw [map_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [← map_smul, Finsupp.smul_single_one]

section Push

variable {Q : Type*}

open scoped Classical in
/-- The sums of a finitely supported function over the fibres of a map to a finite set, as a
vector. -/
def pushVec (f : N → Q) : (N →₀ ℝ) →ₗ[ℝ] EuclideanSpace ℝ Q :=
  Finsupp.linearCombination ℝ fun n => EuclideanSpace.single (f n) (1 : ℝ)

theorem pushVec_single [DecidableEq Q] (f : N → Q) (n : N) (a : ℝ) :
    pushVec f (Finsupp.single n a) = a • EuclideanSpace.single (f n) (1 : ℝ) := by
  rw [pushVec, Finsupp.linearCombination_single]
  congr!

variable [Fintype Q]

/-- The inner product of the images under a map which is injective on the supports. -/
theorem inner_pushVec {f : N → Q} {s : Finset N} (hf : Set.InjOn f s) {y z : N →₀ ℝ}
    (hy : y.support ⊆ s) (hz : z.support ⊆ s) :
    ⟪pushVec f y, pushVec f z⟫ = ∑ n ∈ s, y n * z n := by
  classical
  rw [map_eq_sum_smul_single _ hy, map_eq_sum_smul_single _ hz, sum_inner]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [inner_sum, Finset.sum_eq_single n]
  · simp [real_inner_smul_left, real_inner_smul_right, pushVec_single, mul_comm]
  · intro m hm hmn
    have : f m ≠ f n := fun h => hmn (hf hm hn h)
    simp [real_inner_smul_left, real_inner_smul_right, pushVec_single,
      EuclideanSpace.inner_single_left, this.symm]
  · exact fun h => absurd hn h

/-- Cutting down a function makes its image shorter. -/
theorem norm_pushVec_filter_le {f : N → Q} {y : N →₀ ℝ} (hf : Set.InjOn f y.support)
    (p : N → Prop) [DecidablePred p] : ‖pushVec f (y.filter p)‖ ≤ ‖pushVec f y‖ := by
  have hy' : (y.filter p).support ⊆ y.support := Finsupp.support_filter p y ▸
    Finset.filter_subset _ _
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_pushVec hf hy' hy',
    inner_pushVec hf subset_rfl subset_rfl]
  refine Finset.sum_le_sum fun n _ => ?_
  by_cases h : p n
  · rw [Finsupp.filter_apply_pos _ _ h]
  · rw [Finsupp.filter_apply_neg _ _ h, mul_zero]
    exact mul_self_nonneg _

end Push

variable {Q : ℕ → Type*} [∀ k, Fintype (Q k)] {π : ∀ k, N → Q k}
  {E : ∀ k, Submodule ℝ (EuclideanSpace ℝ (Q k))} {r : Setoid N}

/-- Cutting commutes with a combination of functions which are supported in the classes of their
indices. -/
theorem filter_linearCombination {u : N → N →₀ ℝ} (hu : ∀ n, ∀ m ∈ (u n).support, r n m)
    {H : N → Prop} [DecidablePred H] (hH : ∀ m n, r m n → (H m ↔ H n)) (y : N →₀ ℝ) :
    (Finsupp.linearCombination ℝ u y).filter H = Finsupp.linearCombination ℝ u (y.filter H) := by
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero, Finsupp.filter_zero, map_zero]
  | add y z hy hz => rw [map_add, Finsupp.filter_add, hy, hz, ← map_add, ← Finsupp.filter_add]
  | single n a =>
    by_cases hn : H n
    · rw [Finsupp.filter_single_of_pos _ hn, Finsupp.linearCombination_single,
        Finsupp.filter_eq_self_iff]
      exact fun m hm => (hH n m (hu n m (Finsupp.mem_support_iff.2 fun h => hm (by simp [h])))).1 hn
    · rw [Finsupp.filter_single_of_neg _ hn, Finsupp.linearCombination_single, map_zero,
        Finsupp.filter_eq_zero_iff]
      intro m hm
      by_contra h
      exact hn ((hH n m (hu n m (Finsupp.mem_support_iff.2 fun h' => h (by simp [h'])))).2 hm)

/-- **Cutting along a relation.**  If the projections onto the subspaces are approximated on every
basis vector by functions supported in its class, then a function close to the subspaces stays so
when it is cut down to a union of classes. -/
theorem eventually_norm_filter_sub_starProjection_le
    (hπ : ∀ s : Finset N, ∀ᶠ k in atTop, Set.InjOn (π k) s)
    (hE : ∀ n : N, ∀ ε > 0, ∃ u : N →₀ ℝ, (∀ m ∈ u.support, r n m) ∧ ∀ᶠ k in atTop,
      ‖(E k).starProjection (pushVec (π k) (Finsupp.single n 1)) - pushVec (π k) u‖ ≤ ε)
    {y : N →₀ ℝ} {η η' : ℝ} (hη : η < η')
    (hy : ∀ᶠ k in atTop, ‖pushVec (π k) y - (E k).starProjection (pushVec (π k) y)‖ ≤ η)
    {H : N → Prop} [DecidablePred H] (hH : ∀ m n, r m n → (H m ↔ H n)) :
    ∀ᶠ k in atTop, ‖pushVec (π k) (y.filter H) -
      (E k).starProjection (pushVec (π k) (y.filter H))‖ ≤ η' := by
  classical
  set t : ℝ := ∑ n ∈ y.support, |y n| with ht
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set ε : ℝ := (η' - η) / (2 * (t + 1)) with hε
  have hε0 : 0 < ε := div_pos (sub_pos.2 hη) (by positivity)
  have hεt : 2 * (ε * t) ≤ η' - η := by
    have h : ε * (2 * (t + 1)) = η' - η := div_mul_cancel₀ _ (by positivity)
    nlinarith
  choose u hu hu' using fun n => hE n ε hε0
  set W := Finsupp.linearCombination ℝ u with hW
  -- the combination is close to the projection
  have key (z : N →₀ ℝ) (hz : z.support ⊆ y.support) (hzy : ∀ n, |z n| ≤ |y n|) :
      ∀ᶠ k in atTop, ‖(E k).starProjection (pushVec (π k) z) - pushVec (π k) (W z)‖ ≤ ε * t := by
    filter_upwards [(Finset.eventually_all y.support).2 fun n _ => hu' n] with k hk
    have h1 := map_eq_sum_smul_single
      ((E k).starProjection.toLinearMap ∘ₗ pushVec (π k) - pushVec (π k) ∘ₗ W) hz
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hW,
      Finsupp.linearCombination_single, one_smul] at h1
    rw [hW, h1, ht, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul (hk n hn) (hzy n) (abs_nonneg _) hε0.le
  have hs : (y.filter H).support ⊆ y.support := Finsupp.support_filter H y ▸
    Finset.filter_subset _ _
  have hH' : (y - W y).filter H = y.filter H - W (y.filter H) := by
    rw [Finsupp.filter_sub, filter_linearCombination hu hH]
  filter_upwards [hy, key y subset_rfl fun _ => le_rfl, key (y.filter H) hs fun n => by
      by_cases h : H n
      · rw [Finsupp.filter_apply_pos _ _ h]
      · rw [Finsupp.filter_apply_neg _ _ h, abs_zero]
        exact abs_nonneg _, hπ (y - W y).support] with k h1 h2 h3 h4
  have h5 := norm_pushVec_filter_le h4 H
  rw [hH', map_sub, map_sub] at h5
  have h6 := norm_sub_le_norm_sub_add_norm_sub (pushVec (π k) (y.filter H))
    (pushVec (π k) (W (y.filter H))) ((E k).starProjection (pushVec (π k) (y.filter H)))
  have h7 := norm_sub_le_norm_sub_add_norm_sub (pushVec (π k) y)
    ((E k).starProjection (pushVec (π k) y)) (pushVec (π k) (W y))
  rw [norm_sub_rev] at h3
  linarith

end Canon.ProfiniteBoundary
