/-
Times of finitely many events, up to translation.
-/
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Times of events

Finitely many events have times, which are counted up to translation.  If they consist of two parts,
the times of both parts, up to translation, and one more number determine the times of all.

## Main definitions

* `FurtherProofs.SingularCube.Times A`: the times of the events in `A`, up to translation.
* `FurtherProofs.SingularCube.IsCut A B C`: the events `C` are the events `A` and, later, `B`.
* `FurtherProofs.SingularCube.IsCut.equiv`: the times of both parts and their distance.
-/

open Finset

noncomputable section

namespace FurtherProofs.SingularCube

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The times of the events in `A`, with the mean value zero.  The other events have the time
zero. -/
def Times (A : Finset E) : Submodule ℝ (E → ℝ) where
  carrier := {τ | (∀ i ∉ A, τ i = 0) ∧ ∑ i, τ i = 0}
  zero_mem' := by simp
  add_mem' ha hb := ⟨fun i hi => by simp [ha.1 i hi, hb.1 i hi], by
    simp [sum_add_distrib, ha.2, hb.2]⟩
  smul_mem' c _ ha := ⟨fun i hi => by simp [ha.1 i hi], by simp [← mul_sum, ha.2]⟩

/-- The events `C` are the events `A` and, later, the events `B`. -/
structure IsCut (A B C : Finset E) : Prop where
  nonempty_left : A.Nonempty
  nonempty_right : B.Nonempty
  disjoint : Disjoint A B
  union_eq : A ∪ B = C

/-- The mean value of the times of the events in `A`. -/
def mean (A : Finset E) : (E → ℝ) →ₗ[ℝ] ℝ := (A.card : ℝ)⁻¹ • ∑ i ∈ A, LinearMap.proj i

/-- The times of the events in `A` up to translation. -/
def part (A : Finset E) : (E → ℝ) →ₗ[ℝ] Times A where
  toFun τ := ⟨fun i => if i ∈ A then τ i - mean A τ else 0, fun i hi => if_neg hi, by
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    · have h : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
      rw [← sum_filter, sum_sub_distrib]
      simp [mean, h]⟩
  map_add' τ τ' := by
    ext i
    by_cases hi : i ∈ A
    · simp [hi]
      ring
    · simp [hi]
  map_smul' c τ := by
    ext i
    by_cases hi : i ∈ A
    · simp [hi]
      ring
    · simp [hi]

variable {A B C : Finset E} {i : E}

omit [Fintype E] [DecidableEq E] in
theorem mean_apply (τ : E → ℝ) : mean A τ = (A.card : ℝ)⁻¹ * ∑ i ∈ A, τ i := by
  simp [mean]

omit [Fintype E] [DecidableEq E] in
theorem mean_eq_add (hA : A.Nonempty) {τ τ' : E → ℝ} {c : ℝ} (h : ∀ i ∈ A, τ i = τ' i + c) :
    mean A τ = mean A τ' + c := by
  have h1 : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  rw [mean_apply, mean_apply, sum_congr rfl h, sum_add_distrib, sum_const, nsmul_eq_mul, mul_add,
    inv_mul_cancel_left₀ h1]

theorem part_apply_of_mem (τ : E → ℝ) (hi : i ∈ A) : (part A τ).1 i = τ i - mean A τ := if_pos hi

/-- Times which differ by a constant are the same up to translation. -/
theorem part_congr {τ τ' : E → ℝ} {c : ℝ} (h : ∀ i ∈ A, τ i = τ' i + c) : part A τ = part A τ' := by
  ext i
  by_cases hi : i ∈ A
  · rw [part_apply_of_mem τ hi, part_apply_of_mem τ' hi, mean_eq_add ⟨i, hi⟩ h, h i hi,
      add_sub_add_right_eq_sub]
  · rw [(part A τ).2.1 i hi, (part A τ').2.1 i hi]

omit [DecidableEq E] in
theorem mean_coe (τ : Times A) : mean A τ.1 = 0 := by
  rw [mean_apply, sum_subset (subset_univ A) fun i _ hi => τ.2.1 i hi, τ.2.2, mul_zero]

@[simp]
theorem part_coe (τ : Times A) : part A τ.1 = τ := by
  ext i
  by_cases hi : i ∈ A
  · rw [part_apply_of_mem _ hi, mean_coe, sub_zero]
  · rw [(part A τ.1).2.1 i hi, τ.2.1 i hi]

/-- **The times of the earlier and of the later events**, up to translation, and the difference of
their mean values. -/
def IsCut.equiv (h : IsCut A B C) : ((Times A × Times B) × ℝ) ≃L[ℝ] Times C :=
  let f : (Times A × Times B) × ℝ →ₗ[ℝ] E → ℝ := ((Times A).subtype.coprod (Times B).subtype).coprod
    (.toSpanSingleton ℝ _ fun i => if i ∈ B then 1 else 0)
  have hf (x : (Times A × Times B) × ℝ) : (∀ i ∈ A, f x i = x.1.1.1 i) ∧
      ∀ i ∈ B, f x i = x.1.2.1 i + x.2 := by
    have h1 (i : E) : f x i = x.1.1.1 i + x.1.2.1 i + x.2 * if i ∈ B then 1 else 0 := rfl
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have h2 := disjoint_left.1 h.disjoint hi
      rw [h1, if_neg h2, x.1.2.2.1 i h2]
      ring
    · have h2 := disjoint_right.1 h.disjoint hi
      rw [h1, if_pos hi, x.1.1.2.1 i h2]
      ring
  have hC (τ : E → ℝ) : ∀ i ∈ C, (part C τ).1 i = τ i + -mean C τ := fun i hi => by
    rw [part_apply_of_mem τ hi, sub_eq_add_neg]
  have hAC : A ⊆ C := h.union_eq ▸ subset_union_left
  have hBC : B ⊆ C := h.union_eq ▸ subset_union_right
  LinearEquiv.toContinuousLinearEquiv <| .ofLinearMap (part C ∘ₗ f)
    (((part A).prod (part B)).prod (mean B - mean A) ∘ₗ (Times C).subtype)
    (LinearMap.ext fun τ => (part_congr (c := -mean A τ.1) fun i hi => by
      rcases mem_union.1 (h.union_eq.symm ▸ hi) with hi | hi
      · exact ((hf _).1 i hi).trans ((part_apply_of_mem τ.1 hi).trans (sub_eq_add_neg _ _))
      · refine ((hf _).2 i hi).trans ((congrArg (· + _) (part_apply_of_mem τ.1 hi)).trans ?_)
        show τ.1 i - mean B τ.1 + (mean B τ.1 - mean A τ.1) = _
        ring).trans (part_coe τ))
    (LinearMap.ext fun x => by
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · exact (part_congr fun i hi => hC _ i (hAC hi)).trans ((part_congr (c := 0) fun i hi =>
          ((hf x).1 i hi).trans (add_zero _).symm).trans (part_coe _))
      · exact (part_congr fun i hi => hC _ i (hBC hi)).trans ((part_congr (hf x).2).trans
          (part_coe _))
      · show mean B (part C (f x)).1 - mean A (part C (f x)).1 = x.2
        rw [mean_eq_add h.nonempty_left fun i hi => hC _ i (hAC hi),
          mean_eq_add h.nonempty_right fun i hi => hC _ i (hBC hi),
          mean_eq_add h.nonempty_right (hf x).2, mean_eq_add (c := 0) h.nonempty_left fun i hi =>
            ((hf x).1 i hi).trans (add_zero _).symm, mean_coe, mean_coe]
        ring)

theorem IsCut.equiv_symm_apply (h : IsCut A B C) (τ : Times C) :
    h.equiv.symm τ = ((part A τ.1, part B τ.1), mean B τ.1 - mean A τ.1) := rfl

end FurtherProofs.SingularCube
