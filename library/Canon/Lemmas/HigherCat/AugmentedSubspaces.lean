/-
The ordered monoid of unital or augmentation-killed subspaces of an augmented algebra.
-/
import Canon.Lemmas.HigherCat.BimoduleChainsComplete
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
import Mathlib.Algebra.FreeAlgebra
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Algebras and bimodules of subspaces over a ring of scalars

Let `R` be an algebra over `k` with an augmentation `ε`.  The subspaces of `R` that contain `1` or
are killed by `ε` are closed under the product of subspaces and so form an ordered monoid.  Its
algebras are the unital subalgebras of `R`, a bimodule is a subspace closed under multiplication by
the two algebras, and the composite of two bimodules is the span of the products.  A bimodule with
an inverse is the identity bimodule of a subalgebra, so the higher Morita category is the 2-fold
Segal space underlying the chains of chains of bimodules.

In the free algebra on two letters the two polynomial subalgebras are different, and the product
of the first by the second is a bimodule from the first to the second and not from the second to
the first: the product is not commutative.

## Main definitions and results

* `HigherCat.augmentedSubspaces ε`: the submonoid of subspaces, with
  `HigherCat.ofSubalgebra ε` for its algebras.
* `HigherCat.invertibleBimodulesTrivial_augmentedSubspaces`: invertible bimodules are identities.
* `HigherCat.polynomialSubspace_ne_one`, `HigherCat.polynomialSubspace_zero_ne_one`: the algebras `k`,
  `k[x]`, `k[y]` of the free algebra differ.
* `HigherCat.polynomialSubspace_bimodule`: `k[x]k[y]` is closed under `k[x]` on the left and under
  `k[y]` on the right, but not under `k[y]` on the left.
-/

universe u

open FreeAlgebra

namespace HigherCat

section Augmented

variable {k R : Type u} [CommSemiring k] [Semiring R] [Algebra k R] (ε : R →ₐ[k] k)

/-- The subspaces of an augmented algebra that contain `1` or are killed by the augmentation, as a
submonoid of the subspaces under the product. -/
def augmentedSubspaces : Submonoid (Submodule k R) where
  carrier := {V | (1 : R) ∈ V ∨ ∀ v ∈ V, ε v = 0}
  one_mem' := Or.inl (Submodule.mem_one.2 ⟨1, map_one _⟩)
  mul_mem' := by
    intro V W hV hW
    by_cases hk : ∀ z ∈ V * W, ε z = 0
    · exact Or.inr hk
    · rcases hV with hV | hV
      · rcases hW with hW | hW
        · exact Or.inl (by simpa using Submodule.mul_mem_mul hV hW)
        · refine (hk fun z hz => ?_).elim
          refine Submodule.mul_induction_on hz (fun v _ w hw => ?_) fun a b ha hb => ?_
          · rw [map_mul, hW w hw, mul_zero]
          · rw [map_add, ha, hb, add_zero]
      · refine (hk fun z hz => ?_).elim
        refine Submodule.mul_induction_on hz (fun v hv w _ => ?_) fun a b ha hb => ?_
        · rw [map_mul, hV v hv, zero_mul]
        · rw [map_add, ha, hb, add_zero]

/-- The product of these subspaces is monotone in the right factor. -/
instance mulLeftMono_augmentedSubspaces : MulLeftMono ↥(augmentedSubspaces ε) :=
  ⟨fun a _ _ h => mul_le_mul_right (α := Submodule k R) h a.1⟩

/-- The product of these subspaces is monotone in the left factor. -/
instance mulRightMono_augmentedSubspaces : MulRightMono ↥(augmentedSubspaces ε) :=
  ⟨fun a _ _ h => mul_le_mul_left (α := Submodule k R) h a.1⟩

variable {ε} in
/-- The unit subspace lies below a subspace exactly when the subspace contains `1`. -/
theorem one_le_augmentedSubspaces_iff (V : ↥(augmentedSubspaces ε)) : 1 ≤ V ↔ (1 : R) ∈ V.1 := by
  show (1 : Submodule k R) ≤ V.1 ↔ _
  exact Submodule.one_le

/-- A unital subalgebra as one of the subspaces. -/
def ofSubalgebra (S : Subalgebra k R) : ↥(augmentedSubspaces ε) :=
  ⟨Subalgebra.toSubmodule S, Or.inl S.one_mem⟩

/-- A unital subalgebra is an algebra of the ordered monoid: above the unit and idempotent. -/
theorem one_le_ofSubalgebra_and_mul_self (S : Subalgebra k R) :
    1 ≤ ofSubalgebra ε S ∧ ofSubalgebra ε S * ofSubalgebra ε S = ofSubalgebra ε S :=
  ⟨(one_le_augmentedSubspaces_iff _).2 S.one_mem, Subtype.ext (Subalgebra.isIdempotentElem_toSubmodule S).eq⟩

/-- An algebra of the ordered monoid is a unital subalgebra. -/
theorem exists_ofSubalgebra_eq {V : ↥(augmentedSubspaces ε)} (h₁ : 1 ≤ V) (h₂ : V * V = V) :
    ∃ S : Subalgebra k R, ofSubalgebra ε S = V :=
  ⟨V.1.toSubalgebra ((one_le_augmentedSubspaces_iff V).1 h₁) fun _ _ ha hb =>
      (congrArg Subtype.val h₂).le (Submodule.mul_mem_mul ha hb),
    Subtype.ext (Submodule.toSubalgebra_toSubmodule _ _ _)⟩

/-- A bimodule with an inverse is the identity bimodule of an algebra: both it and its inverse
contain `1`, as the augmentation does not kill their product. -/
theorem invertibleBimodulesTrivial_augmentedSubspaces [Nontrivial k] :
    InvertibleBimodulesTrivial ↥(augmentedSubspaces ε) := by
  intro a b m n ha _ hb _ ham hmb _ _ hmn hnm
  have h1 : ¬ ∀ v ∈ (m * n).1, ε v = 0 := fun h => one_ne_zero
    ((map_one ε).symm.trans (h 1 (hmn ▸ (one_le_augmentedSubspaces_iff a).1 ha)))
  have hm : 1 ≤ m := (one_le_augmentedSubspaces_iff m).2 <| m.2.resolve_right fun h => h1 fun v hv =>
    Submodule.mul_induction_on hv (fun x hx y _ => by rw [map_mul, h x hx, zero_mul])
      fun x y hx hy => by rw [map_add, hx, hy, add_zero]
  have hn : 1 ≤ n := (one_le_augmentedSubspaces_iff n).2 <| n.2.resolve_right fun h => h1 fun v hv =>
    Submodule.mul_induction_on hv (fun x _ y hy => by rw [map_mul, h y hy, mul_zero])
      fun x y hx hy => by rw [map_add, hx, hy, add_zero]
  have hma : m = a := le_antisymm ((le_mul_of_one_le_right' hn).trans hmn.le)
    ((le_mul_of_one_le_right' hm).trans ham.le)
  have hmb' : m = b := le_antisymm ((le_mul_of_one_le_left' hn).trans hnm.le)
    ((le_mul_of_one_le_left' hm).trans hmb.le)
  exact ⟨hma.symm.trans hmb', hma⟩

end Augmented

section FreeAlgebra

variable (k : Type u) [CommRing k]

/-- The augmentation of the free algebra on two letters, which kills both letters. -/
noncomputable def freeAugmentation : FreeAlgebra k (Fin 2) →ₐ[k] k :=
  FreeAlgebra.lift k fun _ => 0

/-- The subalgebra of polynomials in one of the two letters, as one of the subspaces. -/
noncomputable def polynomialSubspace (i : Fin 2) :
    ↥(augmentedSubspaces (freeAugmentation k)) :=
  ofSubalgebra _ (Algebra.adjoin k {ι k i})

/-- The representation of the free algebra by upper triangular matrices that separates `y * x`
from the products of polynomials in `x` by polynomials in `y`. -/
private noncomputable def triangularRep :
    FreeAlgebra k (Fin 2) →ₐ[k] Matrix (Fin 3) (Fin 3) k :=
  FreeAlgebra.lift k ![!![0, 0, 0; 0, 0, 1; 0, 0, 0], !![0, 1, 0; 0, 0, 0; 0, 0, 0]]

private theorem triangularRep_adjoin_zero {z : FreeAlgebra k (Fin 2)}
    (hz : z ∈ Algebra.adjoin k {ι k (0 : Fin 2)}) :
    triangularRep k z 0 1 = 0 ∧ triangularRep k z 0 2 = 0 := by
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain rfl : z = ι k 0 := hz
    simp [triangularRep]
  | algebraMap r => simp [Matrix.algebraMap_matrix_apply]
  | add _ _ _ _ h h' => simp [h.1, h.2, h'.1, h'.2]
  | mul _ _ _ _ h h' => simp [Matrix.mul_apply, Fin.sum_univ_three, h.1, h.2, h'.1, h'.2]

private theorem triangularRep_adjoin_one {z : FreeAlgebra k (Fin 2)}
    (hz : z ∈ Algebra.adjoin k {ι k (1 : Fin 2)}) :
    triangularRep k z 0 2 = 0 ∧ triangularRep k z 1 2 = 0 := by
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain rfl : z = ι k 1 := hz
    simp [triangularRep]
  | algebraMap r => simp [Matrix.algebraMap_matrix_apply]
  | add _ _ _ _ h h' => simp [h.1, h.2, h'.1, h'.2]
  | mul _ _ _ _ h h' => simp [Matrix.mul_apply, Fin.sum_univ_three, h.1, h.2, h'.1, h'.2]

variable [Nontrivial k]

/-- The polynomials in `x` and those in `y` form different algebras. -/
theorem polynomialSubspace_zero_ne_one : polynomialSubspace k 0 ≠ polynomialSubspace k 1 := by
  intro h
  have hx : ι k (0 : Fin 2) ∈ (polynomialSubspace k 1).1 :=
    h ▸ Algebra.self_mem_adjoin_singleton k _
  simpa [triangularRep] using (triangularRep_adjoin_one k hx).2

/-- The scalars and the polynomials in a letter form different algebras. -/
theorem polynomialSubspace_ne_one (i : Fin 2) : polynomialSubspace k i ≠ 1 := by
  intro h
  have hx : ι k i ∈ ((1 : ↥(augmentedSubspaces (freeAugmentation k))) : Submodule k _) :=
    h ▸ Algebra.self_mem_adjoin_singleton k _
  obtain ⟨r, hr⟩ := Submodule.mem_one.1 hx
  have h' := congrArg (triangularRep k) hr
  fin_cases i
  · simpa [triangularRep, Matrix.algebraMap_matrix_apply] using
      congrFun (congrFun h' 1) 2
  · simpa [triangularRep, Matrix.algebraMap_matrix_apply] using
      congrFun (congrFun h' 0) 1

/-- The product of the polynomials in `x` by those in `y` is a bimodule from the first algebra to
the second, and not from the second to the first: `y * x` is no sum of products `p(x) * q(y)`. -/
theorem polynomialSubspace_bimodule :
    polynomialSubspace k 0 * (polynomialSubspace k 0 * polynomialSubspace k 1) =
        polynomialSubspace k 0 * polynomialSubspace k 1 ∧
      polynomialSubspace k 0 * polynomialSubspace k 1 * polynomialSubspace k 1 =
        polynomialSubspace k 0 * polynomialSubspace k 1 ∧
      polynomialSubspace k 1 * (polynomialSubspace k 0 * polynomialSubspace k 1) ≠
        polynomialSubspace k 0 * polynomialSubspace k 1 := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [← mul_assoc, polynomialSubspace, (one_le_ofSubalgebra_and_mul_self _ _).2]
  · rw [mul_assoc, polynomialSubspace, polynomialSubspace,
      (one_le_ofSubalgebra_and_mul_self _ _).2]
  · have hyx : ι k (1 : Fin 2) * (ι k (0 : Fin 2) * 1) ∈
        (polynomialSubspace k 1 * (polynomialSubspace k 0 * polynomialSubspace k 1)).1 :=
      Submodule.mul_mem_mul (Algebra.self_mem_adjoin_singleton k _)
        (Submodule.mul_mem_mul (Algebra.self_mem_adjoin_singleton k _) (Subalgebra.one_mem _))
    rw [h] at hyx
    have hzero : ∀ z ∈ (polynomialSubspace k 0 * polynomialSubspace k 1).1,
        triangularRep k z 0 2 = 0 := fun z hz => by
      refine Submodule.mul_induction_on hz (fun p hp q hq => ?_) fun a b ha hb => ?_
      · obtain ⟨h01, h02⟩ := triangularRep_adjoin_zero k hp
        obtain ⟨g02, g12⟩ := triangularRep_adjoin_one k hq
        simp [Matrix.mul_apply, Fin.sum_univ_three, h01, h02, g02]
      · simp [ha, hb]
    simpa [triangularRep, Matrix.mul_apply, Fin.sum_univ_three] using hzero _ hyx

end FreeAlgebra

end HigherCat
