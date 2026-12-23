/-
An `sl₂` triple in the Lie algebra of the symplectic group.
-/
import Canon.Lemmas.Gauge.Sl2Examples
import Canon.Lemmas.Gauge.Sl2Span
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# An `sl₂` triple in the Lie algebra of the symplectic group

The complex symplectic group `Sp(2n, ℂ)`, Mathlib's `Matrix.symplecticGroup l ℂ` in the matrices
indexed by `l ⊕ l`, has type `C`.  For an index `a` the block matrices

`h = fromBlocks E 0 0 (-E)`, `e = fromBlocks 0 E 0 0`, `f = fromBlocks 0 0 E 0`, `E = E_{aa}`,

form an `sl₂` triple, that of a long root, with `tr (h * h) = 2`; the triple of a short root
has `tr (h * h) = 4`.

* `Gauge.isSl2Triple_fromBlocks_single`: the triple.
* `Gauge.exists_isSl2Triple_span_lieAlgebra_symplecticGroup`: it lies in the complex span of the
  Lie algebra of the symplectic group: `exp (t e) = 1 + t e` and `exp (t f) = 1 + t f` are
  symplectic, and `h = e - f - (1 + f) e (1 - f)`, the last term being of square zero, with
  symplectic exponentials as well.
* `Gauge.exists_isSl2Triple_span_lieAlgebra_symplecticGroup_four`: for two distinct indices
  `a`, `b` the span also contains the triple of a short root, the block diagonal matrices
  `fromBlocks X 0 0 (-Xᵀ)` for `X = E_{aa} - E_{bb}`, `E_{ab}`, `E_{ba}`, with
  `tr (h * h) = 4`.
-/

open scoped Matrix.Norms.L2Operator
open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Gauge

variable {l : Type*} [Fintype l] [DecidableEq l]

/-- For an index `a` and the matrix unit `E = E_{aa}`, the block matrices
`fromBlocks E 0 0 (-E)`, `fromBlocks 0 E 0 0`, `fromBlocks 0 0 E 0` form an `sl₂` triple. -/
theorem isSl2Triple_fromBlocks_single (a : l) :
    IsSl2Triple (fromBlocks (single a a (1 : ℂ)) 0 0 (-single a a 1))
      (fromBlocks 0 (single a a 1) 0 0) (fromBlocks 0 0 (single a a 1) 0) where
  h_ne_zero := by
    intro h
    have := congrFun (congrFun h (Sum.inl a)) (Sum.inl a)
    simp at this
  lie_e_f := by
    rw [Ring.lie_def]
    simp [fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  lie_h_e_nsmul := by
    rw [Ring.lie_def]
    simp [fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, two_smul]
  lie_h_f_nsmul := by
    rw [Ring.lie_def]
    simp [fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, two_smul]

/-- The block matrix `fromBlocks 0 E 0 0`, `E = E_{aa}`, of square zero, lies in the Lie algebra
of the symplectic group. -/
theorem fromBlocks_single_mem_lieAlgebra_symplecticGroup_upper (a : l) :
    (fromBlocks 0 (single a a (1 : ℂ)) 0 0 : Matrix (l ⊕ l) (l ⊕ l) ℂ) ∈
      lieAlgebra (symplecticGroup l ℂ) := by
  intro t
  rw [exp_eq_one_add_of_mul_self_eq_zero (by simp [fromBlocks_multiply, fromBlocks_smul]),
    SymplecticGroup.mem_iff, J, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add,
    fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp

/-- The block matrix `fromBlocks 0 0 E 0`, `E = E_{aa}`, of square zero, lies in the Lie algebra
of the symplectic group. -/
theorem fromBlocks_single_mem_lieAlgebra_symplecticGroup_lower (a : l) :
    (fromBlocks 0 0 (single a a (1 : ℂ)) 0 : Matrix (l ⊕ l) (l ⊕ l) ℂ) ∈
      lieAlgebra (symplecticGroup l ℂ) := by
  intro t
  rw [exp_eq_one_add_of_mul_self_eq_zero (by simp [fromBlocks_multiply, fromBlocks_smul]),
    SymplecticGroup.mem_iff, J, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add,
    fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp

/-- The block matrix `fromBlocks (-E) E (-E) E`, `E = E_{aa}`, of square zero, the conjugate of
`fromBlocks 0 E 0 0` by `1 + fromBlocks 0 0 E 0`, lies in the Lie algebra of the symplectic
group. -/
theorem fromBlocks_single_mem_lieAlgebra_symplecticGroup_conj (a : l) :
    (fromBlocks (-single a a (1 : ℂ)) (single a a 1) (-single a a 1) (single a a 1) :
      Matrix (l ⊕ l) (l ⊕ l) ℂ) ∈ lieAlgebra (symplecticGroup l ℂ) := by
  intro t
  rw [exp_eq_one_add_of_mul_self_eq_zero (by simp [fromBlocks_multiply, fromBlocks_smul]),
    SymplecticGroup.mem_iff, J, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add,
    fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp [mul_add, add_mul]
  exact ⟨by abel, by abel⟩

/-- **An `sl₂` triple of index one in the symplectic group.**  The complex span of the Lie
algebra of `Sp(2n, ℂ)`, `n ≥ 1`, contains an `sl₂` triple with `tr (h * h) = 2`. -/
theorem exists_isSl2Triple_span_lieAlgebra_symplecticGroup [Nonempty l] :
    ∃ h ∈ Submodule.span ℂ (lieAlgebra (symplecticGroup l ℂ)),
      ∃ e ∈ Submodule.span ℂ (lieAlgebra (symplecticGroup l ℂ)),
      ∃ f ∈ Submodule.span ℂ (lieAlgebra (symplecticGroup l ℂ)),
        IsSl2Triple h e f ∧ (h * h).trace = 2 := by
  obtain ⟨a⟩ := ‹Nonempty l›
  have he := Submodule.subset_span (s := lieAlgebra (symplecticGroup l ℂ)) (R := ℂ)
    (fromBlocks_single_mem_lieAlgebra_symplecticGroup_upper a)
  have hf := Submodule.subset_span (s := lieAlgebra (symplecticGroup l ℂ)) (R := ℂ)
    (fromBlocks_single_mem_lieAlgebra_symplecticGroup_lower a)
  have hc := Submodule.subset_span (s := lieAlgebra (symplecticGroup l ℂ)) (R := ℂ)
    (fromBlocks_single_mem_lieAlgebra_symplecticGroup_conj a)
  have hh : (fromBlocks (single a a (1 : ℂ)) 0 0 (-single a a 1) : Matrix (l ⊕ l) (l ⊕ l) ℂ) =
      fromBlocks 0 (single a a 1) 0 0 - fromBlocks 0 0 (single a a 1) 0 -
        fromBlocks (-single a a 1) (single a a 1) (-single a a 1) (single a a 1) := by
    simp [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  refine ⟨_, ?_, _, he, _, hf, isSl2Triple_fromBlocks_single a, ?_⟩
  · rw [hh]
    exact sub_mem (sub_mem he hf) hc
  · simp [fromBlocks_multiply, Matrix.trace, Fintype.sum_sum_type, Matrix.single_apply]
    norm_num


/-- For a matrix `W` of square zero the block matrix `fromBlocks W 0 0 (-Wᵀ)` lies in the Lie
algebra of the symplectic group. -/
theorem fromBlocks_neg_transpose_mem_lieAlgebra_symplecticGroup {W : Matrix l l ℂ}
    (hW : W * W = 0) :
    (fromBlocks W 0 0 (-Wᵀ) : Matrix (l ⊕ l) (l ⊕ l) ℂ) ∈ lieAlgebra (symplecticGroup l ℂ) := by
  have hW' : Wᵀ * Wᵀ = 0 := by rw [← transpose_mul, hW, transpose_zero]
  intro t
  rw [exp_eq_one_add_of_mul_self_eq_zero
      (by simp [fromBlocks_multiply, fromBlocks_smul, hW, hW']),
    SymplecticGroup.mem_iff, J, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add,
    fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp [mul_add, add_mul, hW, hW']

/-- The commutator of two block diagonal matrices. -/
theorem fromBlocks_mul_sub_fromBlocks_mul (X Y X' Y' : Matrix l l ℂ) :
    (fromBlocks X 0 0 X' : Matrix (l ⊕ l) (l ⊕ l) ℂ) * fromBlocks Y 0 0 Y' -
      fromBlocks Y 0 0 Y' * fromBlocks X 0 0 X' =
      fromBlocks (X * Y - Y * X) 0 0 (X' * Y' - Y' * X') := by
  simp [fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]

/-- An `sl₂` triple `(K, P, Q)` of matrices gives the `sl₂` triple of the block diagonal
matrices `fromBlocks X 0 0 (-Xᵀ)`, `X = K`, `P`, `Q`. -/
theorem isSl2Triple_fromBlocks_neg_transpose {K P Q : Matrix l l ℂ} (t : IsSl2Triple K P Q) :
    IsSl2Triple (fromBlocks K 0 0 (-Kᵀ)) (fromBlocks P 0 0 (-Pᵀ)) (fromBlocks Q 0 0 (-Qᵀ)) where
  h_ne_zero := by
    intro h
    exact t.h_ne_zero (fromBlocks_inj.mp (h.trans fromBlocks_zero.symm)).1
  lie_e_f := by
    have h := t.lie_e_f
    rw [Ring.lie_def] at h ⊢
    rw [fromBlocks_mul_sub_fromBlocks_mul, h]
    congr 1
    rw [← h]
    simp [transpose_mul]
  lie_h_e_nsmul := by
    have h := t.lie_h_e_nsmul
    rw [Ring.lie_def] at h ⊢
    rw [fromBlocks_mul_sub_fromBlocks_mul, h, fromBlocks_smul]
    congr 1
    · simp
    · simp
    · have h' := congrArg transpose h
      simp only [transpose_sub, transpose_mul, transpose_smul] at h'
      rw [smul_neg, ← h']
      simp
  lie_h_f_nsmul := by
    have h := t.lie_h_f_nsmul
    rw [Ring.lie_def] at h ⊢
    rw [fromBlocks_mul_sub_fromBlocks_mul, h, fromBlocks_smul, fromBlocks_neg]
    congr 1
    · simp
    · simp
    · have h' := congrArg transpose h
      simp only [transpose_sub, transpose_mul, transpose_smul, transpose_neg] at h'
      rw [smul_neg, neg_neg, ← neg_eq_iff_eq_neg.mpr h']
      simp

/-- **An `sl₂` triple of index two in the symplectic group.**  For two distinct indices `a`,
`b` the complex span of the Lie algebra of `Sp(2n, ℂ)` contains the `sl₂` triple of a short
root, the block diagonal matrices `fromBlocks X 0 0 (-Xᵀ)` for `X = E_{aa} - E_{bb}`, `E_{ab}`,
`E_{ba}`, and `tr (h * h) = 4`. -/
theorem exists_isSl2Triple_span_lieAlgebra_symplecticGroup_four {a b : l} (hab : a ≠ b) :
    ∃ h ∈ Submodule.span ℂ (lieAlgebra (symplecticGroup l ℂ)),
      ∃ e ∈ Submodule.span ℂ (lieAlgebra (symplecticGroup l ℂ)),
      ∃ f ∈ Submodule.span ℂ (lieAlgebra (symplecticGroup l ℂ)),
        IsSl2Triple h e f ∧ (h * h).trace = 4 := by
  have hP : single a b (1 : ℂ) * single a b 1 = 0 := by simp [hab.symm]
  have hQ : single b a (1 : ℂ) * single b a 1 = 0 := by simp [hab]
  have hW : (single a b (1 : ℂ) - (single a a 1 - single b b 1) - single b a 1) *
      (single a b (1 : ℂ) - (single a a 1 - single b b 1) - single b a 1) = 0 := by
    simp [sub_mul, mul_sub, hab, hab.symm]
    abel
  have he := Submodule.subset_span (s := lieAlgebra (symplecticGroup l ℂ)) (R := ℂ)
    (fromBlocks_neg_transpose_mem_lieAlgebra_symplecticGroup hP)
  have hf := Submodule.subset_span (s := lieAlgebra (symplecticGroup l ℂ)) (R := ℂ)
    (fromBlocks_neg_transpose_mem_lieAlgebra_symplecticGroup hQ)
  have hc := Submodule.subset_span (s := lieAlgebra (symplecticGroup l ℂ)) (R := ℂ)
    (fromBlocks_neg_transpose_mem_lieAlgebra_symplecticGroup hW)
  have hh : (fromBlocks (single a a (1 : ℂ) - single b b 1) 0 0
      (-(single a a (1 : ℂ) - single b b 1)ᵀ) : Matrix (l ⊕ l) (l ⊕ l) ℂ) =
      fromBlocks (single a b 1) 0 0 (-(single a b (1 : ℂ))ᵀ) -
        fromBlocks (single b a 1) 0 0 (-(single b a (1 : ℂ))ᵀ) -
        fromBlocks (single a b (1 : ℂ) - (single a a 1 - single b b 1) - single b a 1) 0 0
          (-(single a b (1 : ℂ) - (single a a 1 - single b b 1) - single b a 1)ᵀ) := by
    simp [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    abel
  refine ⟨_, ?_, _, he, _, hf, isSl2Triple_fromBlocks_neg_transpose (isSl2Triple_single hab), ?_⟩
  · rw [hh]
    exact sub_mem (sub_mem he hf) hc
  · simp [fromBlocks_multiply, Matrix.trace, Fintype.sum_sum_type, Matrix.single_apply, sub_mul,
      mul_sub, hab, hab.symm, Finset.sum_add_distrib]
    norm_num

end Gauge
