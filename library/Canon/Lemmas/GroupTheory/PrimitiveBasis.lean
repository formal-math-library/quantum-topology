/-
Primitive elements of free abelian groups are members of bases.
-/
import Canon.GroupTheory.Primitive
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Primitive elements of a free abelian group

## Main results

* `Group.isPrimitive_ofAdd_iff_exists_basis`: an element of a finitely generated free abelian group
  is primitive exactly when it is a member of a basis.
-/

namespace Group

open Module Submodule

variable {M : Type*} [AddCommGroup M]

/-- The quotient by a vector that is no proper multiple has no torsion. -/
private theorem isTorsionFree_quotient [IsTorsionFree ℤ M] {x : M}
    (h : ∀ (y : M) (n : ℤ), n • y = x → n = 1 ∨ n = -1) : IsTorsionFree ℤ (M ⧸ ℤ ∙ x) := by
  refine .of_smul_eq_zero fun r z hz => or_iff_not_imp_left.2 fun hr => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨t, ht⟩ := mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 hz)
  have hpos := Int.gcd_pos_of_ne_zero_left t hr
  obtain ⟨r', t', hg, hr', ht'⟩ := Int.exists_gcd_one hpos
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.2 hg
  have h1 : t' • x = r' • y := by
    refine smul_right_injective M (r := (Int.gcd r t : ℤ)) (by exact_mod_cast hpos.ne') ?_
    simp only [smul_smul, mul_comm _ t', mul_comm _ r', ← ht', ← hr', ht]
  have h2 : r' • (u • x + v • y) = x := by
    rw [smul_add, smul_comm r' v, ← h1, smul_smul, smul_smul, ← add_smul, mul_comm r', huv,
      one_smul]
  refine (Submodule.Quotient.mk_eq_zero _).2 (mem_span_singleton.2 ?_)
  rcases h _ _ h2 with rfl | rfl
  · exact ⟨t', by rw [h1, one_smul]⟩
  · exact ⟨-t', by rw [neg_smul, h1, neg_smul, one_smul, neg_neg]⟩

/-- **Primitive elements of free abelian groups**: an element of a finitely generated free abelian
group is no proper power exactly when it is a member of a basis. -/
theorem isPrimitive_ofAdd_iff_exists_basis [Module.Finite ℤ M] [Module.Free ℤ M] (x : M) :
    IsPrimitive (Multiplicative.ofAdd x) ↔
      ∃ (ι : Type) (b : Basis ι ℤ M), x ∈ Set.range b := by
  constructor
  · intro h
    replace h (y : M) (n : ℤ) (hy : n • y = x) : n = 1 ∨ n = -1 :=
      h (Multiplicative.ofAdd y) n (congrArg Multiplicative.ofAdd hy)
    have hx : x ≠ 0 := fun h0 => by simpa using h 0 0 (by rw [smul_zero, h0])
    have := isTorsionFree_quotient h
    have : Module.Free ℤ (M ⧸ ℤ ∙ x) := free_of_finite_type_torsion_free'
    let b := ((Basis.singleton Unit ℤ).map (LinearEquiv.toSpanNonzeroSingleton ℤ M x hx)).sumQuot
      (Module.finBasis ℤ (M ⧸ ℤ ∙ x))
    exact ⟨_, b, Sum.inl (), by simp [b]⟩
  · rintro ⟨ι, b, i, rfl⟩ y n hy
    have h : n * b.repr (Multiplicative.toAdd y) i = 1 := by
      have h1 := congrArg (fun z => b.repr (Multiplicative.toAdd z) i) hy
      simpa using h1
    exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h)

end Group
