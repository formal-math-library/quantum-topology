/-
A semisimple Lie algebra is spanned by the eigenvectors of brackets.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Decomposition
import Canon.Lemmas.Lie.Cohomology.Whitehead

/-!
# Eigenvectors of the brackets

The Lie algebra of a semisimple group with a root decomposition is spanned by the vectors that are
eigenvectors, of eigenvalue not zero, of the bracket with some element: the root vectors and their
images under exponentials.  These are the vectors with an exponential in the group.

## Main definitions

* `FurtherTheory.KostantSection.eigenvectorSpan k L`: the span of these eigenvectors.

## Main results

* `FurtherTheory.KostantSection.eigenvectorSpan_eq_top`: the statement.
-/

noncomputable section

open HopfAlgebra Module

namespace FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The span of the eigenvectors of the brackets, of eigenvalue not zero. -/
def eigenvectorSpan (k L : Type*) [Field k] [LieRing L] [LieAlgebra k L] : Submodule k L :=
  Submodule.span k {x | ∃ (h : L) (a : k), a ≠ 0 ∧ ⁅h, x⁆ = a • x}

/-- The neutral element of an `sl₂`-triple is a combination of three eigenvectors. -/
theorem mem_eigenvectorSpan_of_triple {k L : Type*} [Field k] [CharZero k] [LieRing L]
    [LieAlgebra k L] {h e f : L} (hef : ⁅e, f⁆ = h) (he : ⁅h, e⁆ = (2 : k) • e)
    (hf : ⁅h, f⁆ = -((2 : k) • f)) : h ∈ eigenvectorSpan k L := by
  have h1 : f + h - e ∈ eigenvectorSpan k L :=
    Submodule.subset_span ⟨h - (2 : k) • e, -2, by norm_num, by
      rw [sub_lie, smul_lie, lie_sub, lie_sub, lie_add, lie_add, lie_self, lie_self, hf, he, hef,
        ← lie_skew e h, he]
      module⟩
  have h2 : e ∈ eigenvectorSpan k L := Submodule.subset_span ⟨h, 2, two_ne_zero, he⟩
  have h3 : f ∈ eigenvectorSpan k L :=
    Submodule.subset_span ⟨h, -2, by norm_num, by rw [hf, neg_smul]⟩
  have h4 : h = f + h - e + e - f := by abel
  rw [h4]
  exact sub_mem (add_mem h1 h2) h3

universe u

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {ι Y : Type*} [AddCommGroup Y] [Finite ι] {R : RootDatum ι X Y}

/-- The brackets of root vectors are combinations of eigenvectors. -/
theorem lie_rootVec_rootVec_mem (F : RootDecomposition φ R) (i j : ι) :
    ⁅F.rootVec i, F.rootVec j⁆ ∈ eigenvectorSpan k (PointDerivation k H) := by
  have hroot : ∀ i, F.rootVec i ∈ eigenvectorSpan k (PointDerivation k H) := fun i ↦
    Submodule.subset_span ⟨_, 2, two_ne_zero, F.lie_corootMap_self i⟩
  by_cases h0 : ⁅F.rootVec i, F.rootVec j⁆ = 0
  · rw [h0]
    exact zero_mem _
  rcases F.eigen_cases h0 (x := R.root i + R.root j) (fun l ↦ by
    rw [leibniz_lie, F.lie_torus, F.lie_torus, smul_lie, lie_smul, map_add, add_smul])
    with ⟨h, -⟩ | ⟨m, -, hm⟩
  · have hj : j = R.reflectionPerm i i := R.root.injective (by
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
      exact (neg_eq_of_add_eq_zero_right h).symm)
    rw [hj, F.lie_neg]
    exact mem_eigenvectorSpan_of_triple (F.lie_neg i) (F.lie_corootMap_self i)
      (by rw [F.lie_corootMap_neg, neg_smul])
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (hroot m) hm

/-- **A semisimple Lie algebra is spanned by eigenvectors of brackets.** -/
theorem eigenvectorSpan_eq_top (F : RootDecomposition φ R)
    [FiniteDimensional k (PointDerivation k H)] [LieAlgebra.IsKilling k (PointDerivation k H)] :
    eigenvectorSpan k (PointDerivation k H) = ⊤ := by
  have := Fintype.ofFinite ι
  have hroot : ∀ i, F.rootVec i ∈ eigenvectorSpan k (PointDerivation k H) := fun i ↦
    Submodule.subset_span ⟨_, 2, two_ne_zero, F.lie_corootMap_self i⟩
  have h1 := congrArg LieSubmodule.toSubmodule
    (LieAlgebra.IsKilling.derivedSeries_one_eq_top k (PointDerivation k H))
  rw [LieSubmodule.top_toSubmodule] at h1
  rw [eq_top_iff, ← h1, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span',
    Submodule.span_le]
  rintro _ ⟨x, -, y, -, rfl⟩
  obtain ⟨l, c, rfl⟩ := F.exists_eq_add_sum x
  obtain ⟨l', c', rfl⟩ := F.exists_eq_add_sum y
  rw [add_lie, lie_add, lie_torusLie_torusLie, zero_add, lie_sum, sum_lie]
  refine add_mem (sum_mem fun i _ ↦ ?_) (sum_mem fun i _ ↦ ?_)
  · rw [lie_smul, F.lie_torus]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hroot i))
  · rw [smul_lie, lie_add, lie_sum, ← lie_skew, F.lie_torus]
    refine Submodule.smul_mem _ _ (add_mem (neg_mem (Submodule.smul_mem _ _ (hroot i)))
      (sum_mem fun j _ ↦ ?_))
    rw [lie_smul]
    exact Submodule.smul_mem _ _ (lie_rootVec_rootVec_mem F i j)

end FurtherTheory.KostantSection
