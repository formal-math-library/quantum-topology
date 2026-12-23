import Canon.Lemmas.KLR.Extremal.LoopSpan
import Canon.Lemmas.KLR.Extremal.Retraction

/-!
# Degrees of diagrams in the cyclotomic ideal

The cyclotomic ideal of a quiver Hecke algebra is spanned by homogeneous elements, also beside
vertical strands.

## Main definitions

* `KLR.Extremal.homogeneousPart`: the combinations of the homogeneous elements of an ideal.

## Main results

* `KLR.Extremal.mem_homogeneousPart_of_mem_cycIdeal`: the cyclotomic ideal.
* `KLR.Extremal.mem_homogeneousPart_of_mem_beside`: an ideal beside vertical strands.
-/

open scoped TensorProduct

namespace KLR.Extremal

open KLRAlgebra FurtherNotions.Webster

variable {I k : Type*} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k} {ν : Multiset I}

section Ideal

variable (c : I → I → ℤ)

/-- The combinations of the homogeneous elements of an ideal. -/
def homogeneousPart (J : Ideal (KLRAlgebra Q ν)) : Submodule k (KLRAlgebra Q ν) :=
  Submodule.span k {y | y ∈ J ∧ ∃ d, y ∈ grading c Q ν d}

variable {c} [Fact (IsHomogeneous c Q)]

/-- **An element of one degree** in the span of homogeneous elements is a combination of those of
its degree. -/
theorem mem_span_inter_grading {S : Set (KLRAlgebra Q ν)} (hS : ∀ y ∈ S, ∃ d, y ∈ grading c Q ν d)
    {d : ℤ} {x : KLRAlgebra Q ν} (hx : x ∈ grading c Q ν d) (h : x ∈ Submodule.span k S) :
    x ∈ Submodule.span k (S ∩ grading c Q ν d) := by
  suffices key : GradedAlgebra.proj (grading c Q ν) d x ∈
      Submodule.span k (S ∩ grading c Q ν d) by
    rwa [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same _ hx] at key
  clear hx
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨e, he⟩ := hS y hy
    rw [GradedAlgebra.proj_apply]
    rcases eq_or_ne e d with rfl | h
    · rw [DirectSum.decompose_of_mem_same _ he]
      exact Submodule.subset_span ⟨hy, he⟩
    · rw [DirectSum.decompose_of_mem_ne _ he h]
      exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul a y _ hy => rw [map_smul]; exact Submodule.smul_mem _ a hy

/-- An induction over sums of homogeneous elements. -/
theorem induction_homogeneous {p : KLRAlgebra Q ν → Prop}
    (h : ∀ d, ∀ x ∈ grading c Q ν d, p x) (hadd : ∀ x y, p x → p y → p (x + y))
    (x : KLRAlgebra Q ν) : p x :=
  DirectSum.Decomposition.inductionOn (grading c Q ν) (h 0 0 (zero_mem _))
    (fun {d} x => h d x x.2) hadd x

/-- The parts of one degree of such combinations are in the ideal. -/
theorem proj_mem_of_mem_homogeneousPart {J : Ideal (KLRAlgebra Q ν)} {x : KLRAlgebra Q ν}
    (hx : x ∈ homogeneousPart c J) (d : ℤ) : GradedAlgebra.proj (grading c Q ν) d x ∈ J := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨hy, e, he⟩ := hy
    rw [GradedAlgebra.proj_apply]
    rcases eq_or_ne e d with rfl | h
    · rwa [DirectSum.decompose_of_mem_same _ he]
    · rw [DirectSum.decompose_of_mem_ne _ he h]
      exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul a y _ hy => rw [map_smul]; exact Submodule.smul_of_tower_mem J a hy

/-- These combinations are stable under multiplication. -/
theorem mul_mem_homogeneousPart {J : Ideal (KLRAlgebra Q ν)} (a : KLRAlgebra Q ν)
    {x : KLRAlgebra Q ν} (hx : x ∈ homogeneousPart c J) : a * x ∈ homogeneousPart c J := by
  refine mul_mem_of_forall_mem Q a ?_ hx
  rintro y ⟨hy, e, he⟩
  refine induction_homogeneous (c := c) (p := fun a => a * y ∈ homogeneousPart c J)
    (fun d a ha => ?_) (fun a b ha hb => by rw [add_mul]; exact add_mem ha hb) a
  exact Submodule.subset_span ⟨J.mul_mem_left a hy, d + e, mul_mem_grading c Q ν ha he⟩

/-- **The cyclotomic ideal is spanned by homogeneous elements.** -/
theorem mem_homogeneousPart_of_mem_cycIdeal {lam : I → ℕ} {x : KLRAlgebra Q ν}
    (hx : x ∈ cycIdeal Q lam ν) : x ∈ homogeneousPart c (cycIdeal Q lam ν) := by
  refine cycIdeal_induction (p := fun x => x ∈ homogeneousPart c (cycIdeal Q lam ν))
    (fun a b => ?_) (zero_mem _) (fun x y hx hy => add_mem hx hy) hx
  rw [mul_assoc]
  refine mul_mem_homogeneousPart a ?_
  refine induction_homogeneous (c := c) (p := fun b => firstDots Q lam ν * b ∈
    homogeneousPart c (cycIdeal Q lam ν)) (fun d b hb => ?_)
    (fun a b ha hb => by rw [mul_add]; exact add_mem ha hb) b
  rw [← one_mul b, ← sum_idem, Finset.sum_mul, Finset.mul_sum]
  refine Submodule.sum_mem _ fun s _ => ?_
  rcases firstDots_mul_idem_or (Q := Q) (lam := lam) s with h0 | ⟨a, ha, h1⟩
  · rw [h0, zero_mul]
    exact zero_mem _
  · have h2 : 0 < Multiset.card ν := by
      by_contra h
      rw [label_of_le s (by omega)] at ha
      exact absurd ha (by simp)
    refine Submodule.subset_span ⟨?_, lam a * c (s ⟨0, h2⟩) (s ⟨0, h2⟩) + d, ?_⟩
    · exact one_mul (firstDots Q lam ν) ▸ mul_firstDots_mul_mem 1 _
    · rw [← mul_assoc, h1, dotAt_of_lt Q h2]
      exact mul_mem_grading c Q ν (dotSum_pow_mul_idem_mem_grading Q c _ _ _) hb

/-- The diagrams that begin with one of such an ideal beside vertical strands are spanned by
homogeneous ones, too. -/
theorem mem_homogeneousPart_of_mem_beside {J : Ideal (KLRAlgebra Q ν)}
    (hJ : ∀ x ∈ J, x ∈ homogeneousPart c J) {ν' : Multiset I}
    {x : KLRAlgebra Q (ν + ν')} (hx : x ∈ beside J ν') : x ∈ homogeneousPart c (beside J ν') := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, y, rfl⟩ := hx
    refine induction_homogeneous (c := c) (p := fun y => juxt Q ν ν' (b ⊗ₜ[k] y) ∈
      homogeneousPart c (beside J ν')) (fun d y hy => ?_) (fun y z hy hz => by
        rw [TensorProduct.tmul_add, map_add]; exact add_mem hy hz) y
    have h := hJ b hb
    clear hb
    induction h using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨hb, e, he⟩ := hb
      exact Submodule.subset_span ⟨juxt_mem_beside hb y, _, juxt_mem_grading Q c he hy⟩
    | zero => rw [TensorProduct.zero_tmul, map_zero]; exact zero_mem _
    | add b b' _ _ h h' => rw [TensorProduct.add_tmul, map_add]; exact add_mem h h'
    | smul a b _ h => rw [← TensorProduct.smul_tmul', map_smul]; exact Submodule.smul_mem _ a h
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact mul_mem_homogeneousPart a hx

end Ideal

end KLR.Extremal
