/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.Lemmas.Hopf.BorelTwoUnipotent
import Canon.Lemmas.Hopf.QuotientPoints
import Canon.Lemmas.Hopf.SubgroupPoints

/-!
# Base change of the unipotent subgroup of the group of upper triangular `2 × 2` matrices

Let `B` be the group of the invertible upper triangular matrices `(a, b; 0, d)` over a field `k`
and `U` its subgroup of the matrices `(1, b; 0, 1)`.  After base change to an extension `K` of
`k` the subgroup `U` is again smooth, connected and normal, and over an algebraically closed `K`
it contains every smooth subgroup of the base change of `B` all of whose points are unipotent.

* `HopfPoint.isHopfIdeal_map_includeRight`, `HopfPoint.smooth_quotient_map_includeRight`: the
  base change of a closed subgroup is a closed subgroup, smooth if the subgroup is.
* `HopfPoint.mul_apply_of_isGroupLikeElem`, `HopfPoint.conj_apply_of_isGroupLikeElem`: a
  group-like function is a character of the group of points.
* `BorelTwo.isGroupLikeElem_one_tmul_y_zero`, `BorelTwo.isGroupLikeElem_one_tmul_y_two`: the
  diagonal entries are group-like.
* `BorelTwo.isPrime_map_span`, `BorelTwo.conj_apply_eq_zero_of_mem_map_span`: the base change of
  `U` is connected and normal.
* `BorelTwo.map_span_le_of_unipotent`: the base change of `U` contains every smooth subgroup with
  unipotent points.
* `BorelTwo.one_tmul_y_one_notMem_map_span`: the function `b` does not vanish on the base change
  of `U`.
-/

open scoped TensorProduct Polynomial

open WithConv

noncomputable section

namespace HopfPoint

section BaseChangeSubgroup

variable (k : Type*) [Field k] {A : Type*} [CommRing A] [HopfAlgebra k A] (I : Ideal A)
  [I.IsHopfIdeal k] (K : Type*) [Field K] [Algebra k K]

/-- The base change of a closed subgroup is a closed subgroup: the base change of a Hopf ideal
is a Hopf ideal. -/
theorem isHopfIdeal_map_includeRight :
    (I.map (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A)).IsHopfIdeal K := by
  have h : I.map (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A) =
      RingHom.ker (baseChangeMk k I K : K ⊗[k] A →ₐ[K] K ⊗[k] (A ⧸ I)) :=
    Ideal.ext fun b => (baseChangeMk_eq_zero_iff k I K b).symm
  rw [h]
  exact BorelTwo.isHopfIdeal_ker K (baseChangeMk k I K : K ⊗[k] A →ₐ[K] K ⊗[k] (A ⧸ I))
    (Bialgebra.comulAlgHom K _) (BialgHom.map_comp_comulAlgHom _)
    (Bialgebra.counitAlgHom K _) (BialgHom.counitAlgHom_comp _)
    (HopfAlgebra.antipodeAlgHom K _)
    (AlgHom.ext fun b => Hopf.bialgHom_antipode (baseChangeMk k I K) b)

/-- The base change of a smooth closed subgroup is smooth. -/
theorem smooth_quotient_map_includeRight [Algebra.Smooth k (A ⧸ I)] :
    Algebra.Smooth K
      ((K ⊗[k] A) ⧸ I.map (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A)) :=
  have : Algebra.Smooth K (K ⊗[k] (A ⧸ I)) := ⟨inferInstance, inferInstance⟩
  Algebra.Smooth.of_equiv (quotientBaseChangeEquiv k I K).symm

end BaseChangeSubgroup

section GroupLikeEval

variable {K : Type*} [Field K] {B : Type*} [CommRing B] [HopfAlgebra K B]
  {R : Type*} [CommRing R] [Algebra K R]

/-- The value of a product of points at a group-like function is the product of the values. -/
theorem mul_apply_of_isGroupLikeElem {x : B} (hx : IsGroupLikeElem K x)
    (u v : (WithConv (B →ₐ[K] R))ˣ) :
    (u * v).val.ofConv x = u.val.ofConv x * v.val.ofConv x := by
  rw [Units.val_mul, AlgHom.convMul_apply, hx.comul_eq_tmul_self,
    Algebra.TensorProduct.lift_tmul]

/-- A conjugate of a point at which a group-like function takes the value `1` takes the value
`1` there as well. -/
theorem conj_apply_of_isGroupLikeElem {x : B} (hx : IsGroupLikeElem K x)
    (g h : (WithConv (B →ₐ[K] R))ˣ) (hh : h.val.ofConv x = 1) :
    (g * h * g⁻¹).val.ofConv x = 1 := by
  have h1 : (g * g⁻¹).val.ofConv x = 1 := by
    rw [mul_inv_cancel, one_apply, hx.counit_eq_one, map_one]
  rw [mul_apply_of_isGroupLikeElem hx] at h1
  rw [mul_apply_of_isGroupLikeElem hx, mul_apply_of_isGroupLikeElem hx, hh, mul_one, h1]

end GroupLikeEval

end HopfPoint

namespace BorelTwo

open HopfPoint

variable (k : Type*) [Field k] (K : Type*) [Field K] [Algebra k K]

/-- After base change, the diagonal entry `a` is a group-like function. -/
theorem isGroupLikeElem_one_tmul_y_zero :
    IsGroupLikeElem K ((1 : K) ⊗ₜ[k] (y 0 : CoordRing k)) := by
  refine ⟨?_, ?_⟩
  · rw [TensorProduct.counit_tmul, counit_y]
    simp
  · rw [TensorProduct.comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def, comul_y]
    rfl

/-- After base change, the diagonal entry `d` is a group-like function. -/
theorem isGroupLikeElem_one_tmul_y_two :
    IsGroupLikeElem K ((1 : K) ⊗ₜ[k] (y 2 : CoordRing k)) := by
  refine ⟨?_, ?_⟩
  · rw [TensorProduct.counit_tmul, counit_y]
    simp
  · rw [TensorProduct.comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def, comul_y]
    rfl

variable {k K} in
/-- A point of the base change of the group of upper triangular matrices lies in the base change
of the subgroup of the matrices `(1, b; 0, 1)` exactly if its diagonal entries are `1`. -/
theorem forall_mem_map_span_iff_apply_y {R : Type*} [CommRing R] [Algebra K R]
    (h : K ⊗[k] CoordRing k →ₐ[K] R) :
    (∀ b ∈ (Ideal.span {(y 0 : CoordRing k) - 1, y 2 - 1}).map
      (Algebra.TensorProduct.includeRight : CoordRing k →ₐ[k] K ⊗[k] CoordRing k), h b = 0) ↔
      h ((1 : K) ⊗ₜ[k] y 0) = 1 ∧ h ((1 : K) ⊗ₜ[k] y 2) = 1 := by
  rw [forall_mem_map_span_iff]
  have e : ∀ i : Fin 3, h ((1 : K) ⊗ₜ[k] ((y i : CoordRing k) - 1)) = 0 ↔
      h ((1 : K) ⊗ₜ[k] y i) = 1 := fun i => by
    rw [TensorProduct.tmul_sub, map_sub, ← Algebra.TensorProduct.one_def, map_one, sub_eq_zero]
  constructor
  · intro hh
    exact ⟨(e 0).1 (hh _ (Set.mem_insert _ _)), (e 2).1 (hh _ (Set.mem_insert_of_mem _ rfl))⟩
  · rintro ⟨h0, h2⟩ a (rfl | rfl)
    · exact (e 0).2 h0
    · exact (e 2).2 h2

/-- The base change of the subgroup of the matrices `(1, b; 0, 1)` is connected: its ideal is
prime, the quotient being a polynomial ring. -/
theorem isPrime_map_span :
    ((Ideal.span {(y 0 : CoordRing k) - 1, y 2 - 1}).map
      (Algebra.TensorProduct.includeRight : CoordRing k →ₐ[k] K ⊗[k] CoordRing k)).IsPrime := by
  have : IsDomain (K ⊗[k] k[X]) := (polyEquivTensor k K).symm.toMulEquiv.isDomain K[X]
  rw [← ker_unipotentRes_eq_span,
    ← Algebra.TensorProduct.lTensor_ker (A := K) (unipotentRes k) (unipotentRes_surjective k)]
  exact RingHom.ker_isPrime _

variable {k K} in
/-- The base change of the subgroup of the matrices `(1, b; 0, 1)` is normal: the conjugate of
one of its points by a point of the group is one of its points. -/
theorem conj_apply_eq_zero_of_mem_map_span {R : Type*} [CommRing R] [Algebra K R]
    (g h : (WithConv (K ⊗[k] CoordRing k →ₐ[K] R))ˣ)
    (hh : ∀ b ∈ (Ideal.span {(y 0 : CoordRing k) - 1, y 2 - 1}).map
      (Algebra.TensorProduct.includeRight : CoordRing k →ₐ[k] K ⊗[k] CoordRing k),
      h.val.ofConv b = 0) :
    ∀ b ∈ (Ideal.span {(y 0 : CoordRing k) - 1, y 2 - 1}).map
      (Algebra.TensorProduct.includeRight : CoordRing k →ₐ[k] K ⊗[k] CoordRing k),
      (g * h * g⁻¹).val.ofConv b = 0 := by
  obtain ⟨h0, h2⟩ := (forall_mem_map_span_iff_apply_y h.val.ofConv).1 hh
  exact (forall_mem_map_span_iff_apply_y _).2
    ⟨conj_apply_of_isGroupLikeElem (isGroupLikeElem_one_tmul_y_zero k K) g h h0,
      conj_apply_of_isGroupLikeElem (isGroupLikeElem_one_tmul_y_two k K) g h h2⟩

variable {k K} in
/-- Over an algebraically closed extension `K` of the base field, the base change of the subgroup
of the matrices `(1, b; 0, 1)` contains every smooth subgroup of the base change of the group of
upper triangular matrices all of whose points in `K` are unipotent. -/
theorem map_span_le_of_unipotent [IsAlgClosed K] {J : Ideal (K ⊗[k] CoordRing k)}
    [Algebra.Smooth K ((K ⊗[k] CoordRing k) ⧸ J)]
    (hu : ∀ h : K ⊗[k] CoordRing k →ₐ[K] K, (∀ b ∈ J, h b = 0) →
      ∀ b, ∃ n : ℕ, (((translate h).toLinearMap - 1) ^ n) b = 0) :
    (Ideal.span {(y 0 : CoordRing k) - 1, y 2 - 1}).map
      (Algebra.TensorProduct.includeRight : CoordRing k →ₐ[k] K ⊗[k] CoordRing k) ≤ J :=
  map_span_le_of_forall_algHom fun h hh =>
    (forall_mem_map_span_iff _ h).1
      ((forall_mem_map_span_iff_apply_y h).2 (apply_y_eq_one_of_unipotent h (hu h hh)))

/-- The function `b` does not vanish on the base change of the subgroup of the matrices
`(1, b; 0, 1)`. -/
theorem one_tmul_y_one_notMem_map_span :
    (1 : K) ⊗ₜ[k] (y 1 : CoordRing k) ∉ (Ideal.span {(y 0 : CoordRing k) - 1, y 2 - 1}).map
      (Algebra.TensorProduct.includeRight : CoordRing k →ₐ[k] K ⊗[k] CoordRing k) := by
  rw [← ker_unipotentRes_eq_span,
    ← Algebra.TensorProduct.lTensor_ker (A := K) (unipotentRes k) (unipotentRes_surjective k),
    RingHom.mem_ker, Algebra.TensorProduct.map_tmul, unipotentRes_y]
  intro h
  exact Polynomial.X_ne_zero (Algebra.TensorProduct.includeRight_injective
    (algebraMap k K).injective
    (h.trans (map_zero (Algebra.TensorProduct.includeRight : k[X] →ₐ[k] K ⊗[k] k[X])).symm))

/-- The function `b` vanishes at the unit matrix, after base change as well. -/
theorem one_tmul_y_one_mem_ker_counit :
    (1 : K) ⊗ₜ[k] (y 1 : CoordRing k) ∈
      RingHom.ker (Bialgebra.counitAlgHom K (K ⊗[k] CoordRing k)) := by
  rw [RingHom.mem_ker, counit_one_tmul, counit_y]
  exact map_zero _

end BorelTwo
