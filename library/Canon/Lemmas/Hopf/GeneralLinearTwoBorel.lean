/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Hopf.GeneralLinearTwoUnipotent
import Canon.Lemmas.Hopf.GeometricPoints
import Canon.Lemmas.Hopf.MatrixTwo
import Canon.Lemmas.Hopf.SubgroupPoints

/-!
# The triangular, diagonal and unitriangular subgroups of `GL₂`

The closed subgroups of `GL₂` over a field `k` that enter the structure theory of this reductive
group, given by generators of their ideals in the coordinate ring: the upper triangular
matrices `x₁₀ = 0`, the lower triangular matrices `x₀₁ = 0`, the diagonal matrices, and the
upper and the lower unitriangular matrices.  The facts proved here, on the base change to an
extension `K` of `k`, are those needed to show that the triangular subgroups are opposite Borel
subgroups whose intersection is the diagonal torus, that the unitriangular subgroups are their
unipotent radicals, and that `GL₂` is reductive.

* `HopfPoint.GLTwo.span_upper`, `span_lower`, `span_diag`, `span_upperUnipotent`,
  `span_lowerUnipotent`: these ideals are ideals of patterns of matrix entries.
* `HopfPoint.GLTwo.isSolvable_closure_upper`, `map_span_upper_le_of_isSolvable` and the same for
  `lower`: the triangular subgroups are maximal solvable.
* `HopfPoint.GLTwo.span_isGroupLikeElem_of_eq`, `span_isGroupLikeElem_ne_top_of_le`: the
  diagonal subgroup is diagonalisable, and no subgroup containing a triangular one is.
* `HopfPoint.GLTwo.ker_counit_le_of_normal_of_unipotent`: a smooth normal subgroup with unipotent
  points is trivial.
-/

open scoped TensorProduct

open WithConv

noncomputable section

namespace HopfPoint

namespace GLTwo

section Basic

variable (k : Type*) [Field k] (K : Type*) [Field K] [Algebra k K]

/-- The general linear group `GL₂` is smooth. -/
instance smooth : Algebra.Smooth k (GLTwo k) :=
  haveI : Algebra.Smooth (MvPolynomial (Fin 2 × Fin 2) k) (GLTwo k) :=
    Algebra.Smooth.of_isLocalization_Away (det k)
  haveI : Algebra.Smooth k (MvPolynomial (Fin 2 × Fin 2) k) := ⟨inferInstance, inferInstance⟩
  Algebra.Smooth.comp k (MvPolynomial (Fin 2 × Fin 2) k) (GLTwo k)

/-- The pattern of all positions cuts out the whole group. -/
theorem entryIdeal_true : entryIdeal k (fun _ _ => True) = ⊥ := by
  rw [entryIdeal, Ideal.span_eq_bot]
  rintro a ⟨i, j, h, -⟩
  exact absurd trivial h

/-- The base change of the coordinate ring of `GL₂` is a domain. -/
instance isDomain_baseChange : IsDomain (K ⊗[k] GLTwo k) := by
  have h := isDomain_quotient_map_entryIdeal (k := k) K (fun _ _ => True)
  rw [entryIdeal_true, Ideal.map_bot] at h
  exact (RingEquiv.quotientBot (K ⊗[k] GLTwo k)).symm.toMulEquiv.isDomain _

/-- The ideal of the upper triangular matrices is the ideal of a pattern. -/
theorem span_upper :
    Ideal.span {(x 1 0 : GLTwo k)} = entryIdeal k (fun i j => ¬(i = 1 ∧ j = 0)) := by
  rw [entryIdeal]
  congr 1
  ext a
  constructor
  · rintro rfl
    exact ⟨1, 0, by simp, by simp⟩
  · rintro ⟨i, j, hij, rfl⟩
    obtain ⟨rfl, rfl⟩ := not_not.1 hij
    simp

/-- The ideal of the lower triangular matrices is the ideal of a pattern. -/
theorem span_lower :
    Ideal.span {(x 0 1 : GLTwo k)} = entryIdeal k (fun i j => ¬(i = 0 ∧ j = 1)) := by
  rw [entryIdeal]
  congr 1
  ext a
  constructor
  · rintro rfl
    exact ⟨0, 1, by simp, by simp⟩
  · rintro ⟨i, j, hij, rfl⟩
    obtain ⟨rfl, rfl⟩ := not_not.1 hij
    simp

/-- The ideal of the diagonal matrices, the sum of the ideals of the upper and of the lower
triangular matrices, is the ideal of a pattern. -/
theorem span_diag :
    Ideal.span {(x 1 0 : GLTwo k)} ⊔ Ideal.span {(x 0 1 : GLTwo k)} =
      entryIdeal k (fun i j => i = j) := by
  rw [entryIdeal, ← Ideal.span_union]
  congr 1
  ext a
  constructor
  · rintro (rfl | rfl)
    · exact ⟨1, 0, by simp, by simp⟩
    · exact ⟨0, 1, by simp, by simp⟩
  · rintro ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · right
      simp
    · left
      simp
    · exact absurd rfl hij

/-- The ideal of the upper unitriangular matrices is the ideal of a pattern. -/
theorem span_upperUnipotent :
    Ideal.span {(x 1 0 : GLTwo k), x 0 0 - 1, x 1 1 - 1} =
      entryIdeal k (fun i j => i = 0 ∧ j = 1) := by
  rw [entryIdeal]
  congr 1
  ext a
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, 0, by simp, by simp⟩
    · exact ⟨0, 0, by simp, by simp⟩
    · exact ⟨1, 1, by simp, by simp⟩
  · rintro ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j
    · simp
    · exact absurd ⟨rfl, rfl⟩ hij
    · simp
    · simp

/-- The ideal of the lower unitriangular matrices is the ideal of a pattern. -/
theorem span_lowerUnipotent :
    Ideal.span {(x 0 1 : GLTwo k), x 0 0 - 1, x 1 1 - 1} =
      entryIdeal k (fun i j => i = 1 ∧ j = 0) := by
  rw [entryIdeal]
  congr 1
  ext a
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 1, by simp, by simp⟩
    · exact ⟨0, 0, by simp, by simp⟩
    · exact ⟨1, 1, by simp, by simp⟩
  · rintro ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j
    · simp
    · simp
    · exact absurd ⟨rfl, rfl⟩ hij
    · simp

end Basic

section Borel

variable {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K]

variable (k K) in
/-- The points of the upper triangular subgroup of `GL₂` form a solvable group. -/
theorem isSolvable_closure_upper :
    Group.IsSolvable (Subgroup.closure
      {h : (WithConv (K ⊗[k] GLTwo k →ₐ[K] K))ˣ |
        ∀ b ∈ (Ideal.span {(x 1 0 : GLTwo k)}).map
          (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k),
          h.val.ofConv b = 0}) :=
  haveI := MatrixTwo.isSolvable_upper K
  isSolvable_closure_of_forall_mem (matrixEquiv (k := k) (K := K) (R := K)).toMonoidHom
    matrixEquiv.injective (MatrixTwo.upper K) fun _ hh =>
      (forall_mem_map_span_iff _ _).1 hh _ rfl

variable (k K) in
/-- The points of the lower triangular subgroup of `GL₂` form a solvable group. -/
theorem isSolvable_closure_lower :
    Group.IsSolvable (Subgroup.closure
      {h : (WithConv (K ⊗[k] GLTwo k →ₐ[K] K))ˣ |
        ∀ b ∈ (Ideal.span {(x 0 1 : GLTwo k)}).map
          (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k),
          h.val.ofConv b = 0}) :=
  haveI := MatrixTwo.isSolvable_lower K
  isSolvable_closure_of_forall_mem (matrixEquiv (k := k) (K := K) (R := K)).toMonoidHom
    matrixEquiv.injective (MatrixTwo.lower K) fun _ hh =>
      MatrixTwo.mem_lower.2 ((forall_mem_map_span_iff _ _).1 hh _ rfl)

/-- The image in the group of invertible matrices of the group generated by the points of a
closed subscheme of `GL₂` whose points generate a solvable group is solvable. -/
theorem isSolvable_map_closure {J : Ideal (K ⊗[k] GLTwo k)}
    (hsol : Group.IsSolvable (Subgroup.closure
      {h : (WithConv (K ⊗[k] GLTwo k →ₐ[K] K))ˣ | ∀ b ∈ J, h.val.ofConv b = 0})) :
    Group.IsSolvable ((Subgroup.closure
      {h : (WithConv (K ⊗[k] GLTwo k →ₐ[K] K))ˣ | ∀ b ∈ J, h.val.ofConv b = 0}).map
        (matrixEquiv (k := k) (K := K) (R := K)).toMonoidHom) :=
  Group.isSolvable_of_surjective
    (f := (matrixEquiv (k := k) (K := K) (R := K)).toMonoidHom.subgroupMap _)
    (MonoidHom.subgroupMap_surjective _ _)

/-- Over an algebraically closed field, the upper triangular subgroup of `GL₂` is maximal among
the smooth subgroups with a solvable group of points: such a subgroup that contains the upper
triangular matrices is contained in them. -/
theorem map_span_upper_le_of_isSolvable [IsAlgClosed K] {J : Ideal (K ⊗[k] GLTwo k)}
    [Algebra.Smooth K ((K ⊗[k] GLTwo k) ⧸ J)]
    (hle : J ≤ (Ideal.span {(x 1 0 : GLTwo k)}).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k))
    (hsol : Group.IsSolvable (Subgroup.closure
      {h : (WithConv (K ⊗[k] GLTwo k →ₐ[K] K))ˣ | ∀ b ∈ J, h.val.ofConv b = 0})) :
    (Ideal.span {(x 1 0 : GLTwo k)}).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k) ≤ J := by
  obtain ⟨t, ht0, ht⟩ := MatrixTwo.exists_ne_zero_sq_ne_one K
  have := isSolvable_map_closure hsol
  have hup : MatrixTwo.upper K ≤ (Subgroup.closure
      {h : (WithConv (K ⊗[k] GLTwo k →ₐ[K] K))ˣ | ∀ b ∈ J, h.val.ofConv b = 0}).map
        (matrixEquiv (k := k) (K := K) (R := K)).toMonoidHom := by
    intro M hM
    refine ⟨ofAlgHom (ofMatrix (k := k) (K := K) M), Subgroup.subset_closure fun b hb => ?_,
      matrixHom_ofAlgHom_ofMatrix M⟩
    refine (forall_mem_map_span_iff _ (ofMatrix (k := k) (K := K) M)).2 ?_ b (hle hb)
    rintro a rfl
    rw [ofMatrix_one_tmul_x]
    exact hM
  have hS := MatrixTwo.le_upper_of_isSolvable ht0 ht _ hup
  refine map_span_le_of_forall_algHom fun h hh a ha => ?_
  rw [Set.mem_singleton_iff] at ha
  subst ha
  exact hS ⟨ofAlgHom h, Subgroup.subset_closure hh, rfl⟩

/-- Over an algebraically closed field, the lower triangular subgroup of `GL₂` is maximal among
the smooth subgroups with a solvable group of points. -/
theorem map_span_lower_le_of_isSolvable [IsAlgClosed K] {J : Ideal (K ⊗[k] GLTwo k)}
    [Algebra.Smooth K ((K ⊗[k] GLTwo k) ⧸ J)]
    (hle : J ≤ (Ideal.span {(x 0 1 : GLTwo k)}).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k))
    (hsol : Group.IsSolvable (Subgroup.closure
      {h : (WithConv (K ⊗[k] GLTwo k →ₐ[K] K))ˣ | ∀ b ∈ J, h.val.ofConv b = 0})) :
    (Ideal.span {(x 0 1 : GLTwo k)}).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k) ≤ J := by
  obtain ⟨t, ht0, ht⟩ := MatrixTwo.exists_ne_zero_sq_ne_one K
  have := isSolvable_map_closure hsol
  have hup : MatrixTwo.lower K ≤ (Subgroup.closure
      {h : (WithConv (K ⊗[k] GLTwo k →ₐ[K] K))ˣ | ∀ b ∈ J, h.val.ofConv b = 0}).map
        (matrixEquiv (k := k) (K := K) (R := K)).toMonoidHom := by
    intro M hM
    refine ⟨ofAlgHom (ofMatrix (k := k) (K := K) M), Subgroup.subset_closure fun b hb => ?_,
      matrixHom_ofAlgHom_ofMatrix M⟩
    refine (forall_mem_map_span_iff _ (ofMatrix (k := k) (K := K) M)).2 ?_ b (hle hb)
    rintro a rfl
    rw [ofMatrix_one_tmul_x]
    exact MatrixTwo.mem_lower.1 hM
  have hS := MatrixTwo.le_lower_of_isSolvable ht0 ht _ hup
  refine map_span_le_of_forall_algHom fun h hh a ha => ?_
  rw [Set.mem_singleton_iff] at ha
  subst ha
  exact MatrixTwo.mem_lower.1 (hS ⟨ofAlgHom h, Subgroup.subset_closure hh, rfl⟩)

variable (k K) in
/-- The group of all points of `GL₂` in an infinite field is not solvable. -/
theorem not_isSolvable_closure_bot [Infinite K] :
    ¬Group.IsSolvable (Subgroup.closure
      {h : (WithConv (K ⊗[k] GLTwo k →ₐ[K] K))ˣ |
        ∀ b ∈ (⊥ : Ideal (K ⊗[k] GLTwo k)), h.val.ofConv b = 0}) := by
  intro hsol
  have := isSolvable_map_closure hsol
  obtain ⟨t, ht0, ht⟩ := MatrixTwo.exists_ne_zero_sq_ne_one K
  have hup : MatrixTwo.upper K ≤ (Subgroup.closure
      {h : (WithConv (K ⊗[k] GLTwo k →ₐ[K] K))ˣ |
        ∀ b ∈ (⊥ : Ideal (K ⊗[k] GLTwo k)), h.val.ofConv b = 0}).map
        (matrixEquiv (k := k) (K := K) (R := K)).toMonoidHom := fun M _ =>
    ⟨ofAlgHom (ofMatrix (k := k) (K := K) M), Subgroup.subset_closure fun b hb => by
      rw [(Submodule.mem_bot _).1 hb, map_zero], matrixHom_ofAlgHom_ofMatrix M⟩
  have hS := MatrixTwo.le_upper_of_isSolvable ht0 ht _ hup
  have h1 : (MatrixTwo.swap : (Matrix (Fin 2) (Fin 2) K)ˣ) ∈ MatrixTwo.upper K :=
    hS ⟨ofAlgHom (ofMatrix (k := k) (K := K) MatrixTwo.swap), Subgroup.subset_closure fun b hb => by
      rw [(Submodule.mem_bot _).1 hb, map_zero], matrixHom_ofAlgHom_ofMatrix _⟩
  rw [MatrixTwo.mem_upper, MatrixTwo.swap, MatrixTwo.val_mk] at h1
  simp at h1

end Borel

section Torus

variable {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K]

/-- The diagonal subgroup of `GL₂` is diagonalisable: its coordinate ring is spanned by its
group-like elements, the products of powers of the two diagonal entries and of the inverse of
the determinant. -/
theorem span_isGroupLikeElem_of_eq (J : Ideal (K ⊗[k] GLTwo k)) [J.IsHopfIdeal K]
    (hJ : J = (entryIdeal k (fun i j => i = j)).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k)) :
    Submodule.span K {g : (K ⊗[k] GLTwo k) ⧸ J | IsGroupLikeElem K g} = ⊤ := by
  subst hJ
  set J := (entryIdeal k (fun i j => i = j)).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k) with hJ
  have hoff : ∀ i j : Fin 2, i ≠ j → Ideal.Quotient.mk J ((1 : K) ⊗ₜ[k] x i j) = 0 := by
    intro i j hij
    have := mk_one_tmul_x_of_not (k := k) (K := K) (F := fun i j => i = j) hij
    rwa [if_neg hij] at this
  have hdiag : ∀ i : Fin 2, IsGroupLikeElem K (Ideal.Quotient.mk J ((1 : K) ⊗ₜ[k] x i i)) := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [Bialgebra.Quotient.counit_mk, TensorProduct.counit_tmul, counit_x, if_pos rfl]
      simp
    · rw [Bialgebra.Quotient.comul_mk, comul_one_tmul_x, map_sum, Fin.sum_univ_two]
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk]
      fin_cases i
      · change Ideal.Quotient.mk J ((1 : K) ⊗ₜ[k] x 0 0) ⊗ₜ[K] Ideal.Quotient.mk J (1 ⊗ₜ[k] x 0 0) +
          Ideal.Quotient.mk J ((1 : K) ⊗ₜ[k] x 0 1) ⊗ₜ[K] Ideal.Quotient.mk J (1 ⊗ₜ[k] x 1 0) = _
        rw [hoff 0 1 (by decide), TensorProduct.zero_tmul, add_zero]
        rfl
      · change Ideal.Quotient.mk J ((1 : K) ⊗ₜ[k] x 1 0) ⊗ₜ[K] Ideal.Quotient.mk J (1 ⊗ₜ[k] x 0 1) +
          Ideal.Quotient.mk J ((1 : K) ⊗ₜ[k] x 1 1) ⊗ₜ[K] Ideal.Quotient.mk J (1 ⊗ₜ[k] x 1 1) = _
        rw [hoff 1 0 (by decide), TensorProduct.zero_tmul, zero_add]
        rfl
  have hmul : ∀ a b : GLTwo k, Ideal.Quotient.mk J ((1 : K) ⊗ₜ[k] (a * b)) =
      Ideal.Quotient.mk J ((1 : K) ⊗ₜ[k] a) * Ideal.Quotient.mk J ((1 : K) ⊗ₜ[k] b) := by
    intro a b
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have hdet : Ideal.Quotient.mk J ((1 : K) ⊗ₜ[k] x 0 0) *
      Ideal.Quotient.mk J ((1 : K) ⊗ₜ[k] x 1 1) *
      Ideal.Quotient.mk J ((1 : K) ⊗ₜ[k] (dinv : GLTwo k)) = 1 := by
    have h1 := congrArg (fun a : GLTwo k => Ideal.Quotient.mk J ((1 : K) ⊗ₜ[k] a))
      (det_mul_dinv (k := k))
    simp only [hmul, TensorProduct.tmul_sub, map_sub, hoff 0 1 (by decide), zero_mul,
      sub_zero] at h1
    rw [h1, ← Algebra.TensorProduct.one_def, map_one]
  have hdinv : IsGroupLikeElem K (Ideal.Quotient.mk J ((1 : K) ⊗ₜ[k] (dinv : GLTwo k))) :=
    IsGroupLikeElem.of_mul_eq_one hdet (by rw [mul_comm]; exact hdet)
      ((hdiag 0).mul (hdiag 1))
  have hadj : Algebra.adjoin K {g : (K ⊗[k] GLTwo k) ⧸ J | IsGroupLikeElem K g} = ⊤ := by
    rw [eq_top_iff]
    have h1 := Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := K) _ (adjoin_eq_top k)
    have h2 : Algebra.adjoin K (Ideal.Quotient.mkₐ K J ''
        ((fun a : GLTwo k => (1 : K) ⊗ₜ[k] a) '' ({a : GLTwo k | ∃ i j, a = x i j} ∪ {dinv}))) =
        ⊤ := by
      rw [← AlgHom.map_adjoin, h1, Algebra.map_top, AlgHom.range_eq_top]
      exact Ideal.Quotient.mkₐ_surjective K J
    rw [← h2]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    rcases ha with ⟨i, j, rfl⟩ | rfl
    · by_cases hij : i = j
      · subst hij
        exact Algebra.subset_adjoin (hdiag i)
      · rw [Ideal.Quotient.mkₐ_eq_mk, hoff i j hij]
        exact Subalgebra.zero_mem _
    · exact Algebra.subset_adjoin hdinv
  have hcl : (Submonoid.closure {g : (K ⊗[k] GLTwo k) ⧸ J | IsGroupLikeElem K g} : Set _) =
      {g : (K ⊗[k] GLTwo k) ⧸ J | IsGroupLikeElem K g} :=
    congrArg _ (Submonoid.closure_eq (groupLikeSubmonoid K ((K ⊗[k] GLTwo k) ⧸ J)))
  rw [← hcl, ← Algebra.adjoin_eq_span, hadj]
  rfl

/-- A subgroup of `GL₂` over an infinite field that contains the upper triangular matrices is
not diagonalisable: its coordinate ring is not spanned by its group-like elements. -/
theorem span_isGroupLikeElem_ne_top_of_le [Infinite K] (J : Ideal (K ⊗[k] GLTwo k))
    [J.IsHopfIdeal K]
    (hle : J ≤ (Ideal.span {(x 1 0 : GLTwo k)}).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k)) :
    Submodule.span K {g : (K ⊗[k] GLTwo k) ⧸ J | IsGroupLikeElem K g} ≠ ⊤ := by
  intro hspan
  obtain ⟨a, ha, b, hb, hab⟩ := MatrixTwo.exists_upper_not_commute K
  have hv : ∀ M ∈ MatrixTwo.upper K, ∀ c ∈ J,
      (ofAlgHom (ofMatrix (k := k) (K := K) M)).val.ofConv c = 0 := by
    intro M hM c hc
    refine (forall_mem_map_span_iff _ (ofMatrix (k := k) (K := K) M)).2 ?_ c (hle hc)
    rintro _ rfl
    rw [ofMatrix_one_tmul_x]
    exact hM
  have h1 := mul_comm_of_span_isGroupLikeElem J hspan _ _ (hv a ha) (hv b hb)
  have h2 := congrArg (matrixHom (k := k) (K := K) (R := K)) h1
  rw [map_mul, map_mul, matrixHom_ofAlgHom_ofMatrix, matrixHom_ofAlgHom_ofMatrix] at h2
  exact hab h2

end Torus

section Unipotent

variable {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K]

/-- A point of `GL₂` lies on a unitriangular subgroup exactly if one entry off the diagonal of
its matrix is `0` and the diagonal entries are `1`. -/
theorem forall_mem_map_span_unipotent_iff {R : Type*} [CommRing R] [Algebra K R] (p q : Fin 2)
    (u : K ⊗[k] GLTwo k →ₐ[K] R) :
    (∀ b ∈ (Ideal.span {(x p q : GLTwo k), x 0 0 - 1, x 1 1 - 1}).map
        (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k), u b = 0) ↔
      u (1 ⊗ₜ x p q) = 0 ∧ u (1 ⊗ₜ x 0 0) = 1 ∧ u (1 ⊗ₜ x 1 1) = 1 := by
  have h1 : ∀ a : GLTwo k, u (1 ⊗ₜ (a - 1)) = 0 ↔ u (1 ⊗ₜ a) = 1 := fun a => by
    rw [TensorProduct.tmul_sub, map_sub, ← Algebra.TensorProduct.one_def, map_one, sub_eq_zero]
  rw [forall_mem_map_span_iff]
  constructor
  · intro h
    exact ⟨h _ (by simp), (h1 _).1 (h _ (by simp)), (h1 _).1 (h _ (by simp))⟩
  · rintro ⟨h0, h00, h11⟩ a (rfl | rfl | rfl)
    · exact h0
    · exact (h1 _).2 h00
    · exact (h1 _).2 h11

/-- The conjugate of a point of the upper unitriangular subgroup of `GL₂` by a point of the
upper triangular subgroup is a point of the upper unitriangular subgroup. -/
theorem conj_mem_upperUnipotent {R : Type*} [CommRing R] [Algebra K R]
    (g h : (WithConv (K ⊗[k] GLTwo k →ₐ[K] R))ˣ)
    (hg : ∀ b ∈ (Ideal.span {(x 1 0 : GLTwo k)}).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k), g.val.ofConv b = 0)
    (hh : ∀ b ∈ (Ideal.span {(x 1 0 : GLTwo k), x 0 0 - 1, x 1 1 - 1}).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k), h.val.ofConv b = 0) :
    ∀ b ∈ (Ideal.span {(x 1 0 : GLTwo k), x 0 0 - 1, x 1 1 - 1}).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k),
      (g * h * g⁻¹).val.ofConv b = 0 := by
  rw [forall_mem_map_span_unipotent_iff] at hh ⊢
  have hg' : (matrixEquiv g).val 1 0 = 0 := (forall_mem_map_span_iff _ _).1 hg _ rfl
  have hc := MatrixTwo.conj_upper (g := matrixEquiv g) (h := matrixEquiv h) hg' hh.1 hh.2.1 hh.2.2
  rw [← map_inv, ← map_mul, ← map_mul] at hc
  exact hc

/-- The conjugate of a point of the lower unitriangular subgroup of `GL₂` by a point of the
lower triangular subgroup is a point of the lower unitriangular subgroup. -/
theorem conj_mem_lowerUnipotent {R : Type*} [CommRing R] [Algebra K R]
    (g h : (WithConv (K ⊗[k] GLTwo k →ₐ[K] R))ˣ)
    (hg : ∀ b ∈ (Ideal.span {(x 0 1 : GLTwo k)}).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k), g.val.ofConv b = 0)
    (hh : ∀ b ∈ (Ideal.span {(x 0 1 : GLTwo k), x 0 0 - 1, x 1 1 - 1}).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k), h.val.ofConv b = 0) :
    ∀ b ∈ (Ideal.span {(x 0 1 : GLTwo k), x 0 0 - 1, x 1 1 - 1}).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k),
      (g * h * g⁻¹).val.ofConv b = 0 := by
  rw [forall_mem_map_span_unipotent_iff] at hh ⊢
  have hg' : (matrixEquiv g).val 0 1 = 0 := (forall_mem_map_span_iff _ _).1 hg _ rfl
  have hc := MatrixTwo.conj_lower (g := matrixEquiv g) (h := matrixEquiv h) hg' hh.1 hh.2.1 hh.2.2
  rw [← map_inv, ← map_mul, ← map_mul] at hc
  exact hc

/-- A point of `GL₂` whose matrix is unitriangular is unipotent: right translation by it is
locally unipotent. -/
theorem exists_pow_sub_one_eq_zero_of_unipotent {p q : Fin 2} (hpq : p ≠ q)
    (h : K ⊗[k] GLTwo k →ₐ[K] K)
    (hh : ∀ b ∈ (Ideal.span {(x p q : GLTwo k), x 0 0 - 1, x 1 1 - 1}).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k), h b = 0)
    (b : K ⊗[k] GLTwo k) : ∃ n : ℕ, (((translate h).toLinearMap - 1) ^ n) b = 0 := by
  obtain ⟨h0, h00, h11⟩ := (forall_mem_map_span_unipotent_iff p q h).1 hh
  have hmul : ∀ a c : GLTwo k, h ((1 : K) ⊗ₜ[k] (a * c)) =
      h ((1 : K) ⊗ₜ[k] a) * h ((1 : K) ⊗ₜ[k] c) := by
    intro a c
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have h01 : h ((1 : K) ⊗ₜ[k] x 0 1) * h ((1 : K) ⊗ₜ[k] x 1 0) = 0 := by
    fin_cases p <;> fin_cases q
    · exact absurd rfl hpq
    · rw [show h ((1 : K) ⊗ₜ[k] x 0 1) = 0 from h0, zero_mul]
    · rw [show h ((1 : K) ⊗ₜ[k] x 1 0) = 0 from h0, mul_zero]
    · exact absurd rfl hpq
  have hd : h ((1 : K) ⊗ₜ[k] (dinv : GLTwo k)) = 1 := by
    have h1 := congrArg (fun a : GLTwo k => h ((1 : K) ⊗ₜ[k] a)) (det_mul_dinv (k := k))
    simp only [hmul, TensorProduct.tmul_sub, map_sub, h01, h00, h11, mul_one, sub_zero,
      one_mul] at h1
    rw [h1, ← Algebra.TensorProduct.one_def, map_one]
  refine exists_pow_sub_one_eq_zero_of_pointMatrix h (n := 2) ?_ hd b
  have h01' : h ((1 : K) ⊗ₜ[k] x 1 0) * h ((1 : K) ⊗ₜ[k] x 0 1) = 0 := by
    rw [mul_comm]
    exact h01
  have hM : pointMatrix h - 1 =
      !![0, h ((1 : K) ⊗ₜ[k] x 0 1); h ((1 : K) ⊗ₜ[k] x 1 0), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pointMatrix_apply, h00, h11]
  rw [hM, pow_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01, h01']

/-- Over an algebraically closed field, the upper unitriangular subgroup of `GL₂` contains
every smooth subgroup of the upper triangular subgroup all of whose points are unipotent. -/
theorem map_span_upperUnipotent_le [IsAlgClosed K] {J : Ideal (K ⊗[k] GLTwo k)}
    [Algebra.Smooth K ((K ⊗[k] GLTwo k) ⧸ J)]
    (hle : (Ideal.span {(x 1 0 : GLTwo k)}).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k) ≤ J)
    (hu : ∀ h : K ⊗[k] GLTwo k →ₐ[K] K, (∀ b ∈ J, h b = 0) →
      ∀ b, ∃ n : ℕ, (((translate h).toLinearMap - 1) ^ n) b = 0) :
    (Ideal.span {(x 1 0 : GLTwo k), x 0 0 - 1, x 1 1 - 1}).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k) ≤ J := by
  refine map_span_le_of_forall_algHom fun h hh => ?_
  have h10 : h ((1 : K) ⊗ₜ[k] x 1 0) = 0 :=
    hh _ (hle (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)))
  obtain ⟨h00, h11⟩ := MatrixTwo.diag_eq_one_of_isNilpotent_of_upper
    (isNilpotent_pointMatrix_sub_one h (hu h hh)) h10
  exact (forall_mem_map_span_iff _ h).1
    ((forall_mem_map_span_unipotent_iff 1 0 h).2 ⟨h10, h00, h11⟩)

/-- Over an algebraically closed field, the lower unitriangular subgroup of `GL₂` contains
every smooth subgroup of the lower triangular subgroup all of whose points are unipotent. -/
theorem map_span_lowerUnipotent_le [IsAlgClosed K] {J : Ideal (K ⊗[k] GLTwo k)}
    [Algebra.Smooth K ((K ⊗[k] GLTwo k) ⧸ J)]
    (hle : (Ideal.span {(x 0 1 : GLTwo k)}).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k) ≤ J)
    (hu : ∀ h : K ⊗[k] GLTwo k →ₐ[K] K, (∀ b ∈ J, h b = 0) →
      ∀ b, ∃ n : ℕ, (((translate h).toLinearMap - 1) ^ n) b = 0) :
    (Ideal.span {(x 0 1 : GLTwo k), x 0 0 - 1, x 1 1 - 1}).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k) ≤ J := by
  refine map_span_le_of_forall_algHom fun h hh => ?_
  have h01 : h ((1 : K) ⊗ₜ[k] x 0 1) = 0 :=
    hh _ (hle (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)))
  obtain ⟨h00, h11⟩ := MatrixTwo.diag_eq_one_of_isNilpotent_of_lower
    (isNilpotent_pointMatrix_sub_one h (hu h hh)) h01
  exact (forall_mem_map_span_iff _ h).1
    ((forall_mem_map_span_unipotent_iff 0 1 h).2 ⟨h01, h00, h11⟩)

/-- Over an algebraically closed field, a smooth normal subgroup of `GL₂` all of whose points
are unipotent is trivial: its ideal contains the augmentation ideal. -/
theorem ker_counit_le_of_normal_of_unipotent [IsAlgClosed K] {J : Ideal (K ⊗[k] GLTwo k)}
    (hJ : J.IsHopfIdeal K) [Algebra.Smooth K ((K ⊗[k] GLTwo k) ⧸ J)]
    (hn : ∀ g h : (WithConv (K ⊗[k] GLTwo k →ₐ[K] K))ˣ, (∀ b ∈ J, h.val.ofConv b = 0) →
      ∀ b ∈ J, (g * h * g⁻¹).val.ofConv b = 0)
    (hu : ∀ h : K ⊗[k] GLTwo k →ₐ[K] K, (∀ b ∈ J, h b = 0) →
      ∀ b, ∃ n : ℕ, (((translate h).toLinearMap - 1) ^ n) b = 0) :
    RingHom.ker (Bialgebra.counitAlgHom K (K ⊗[k] GLTwo k)) ≤ J := by
  obtain ⟨t, ht0, ht⟩ := MatrixTwo.exists_ne_zero_sq_ne_one K
  have ht1 : t ≠ 1 := fun h => ht (by rw [h, one_pow])
  have key := MatrixTwo.eq_one_of_normal_of_isNilpotent ht0 ht1
    {M : (Matrix (Fin 2) (Fin 2) K)ˣ | ∀ b ∈ J,
      ((matrixEquiv (k := k) (K := K) (R := K)).symm M).val.ofConv b = 0}
    (fun a ha b hb c hc => by
      rw [map_mul]
      exact mul_apply_eq_zero J ha hb hc)
    (fun g a ha c hc => by
      rw [map_mul, map_mul, map_inv]
      exact hn _ _ ha c hc)
    (fun a ha => by
      have h1 := isNilpotent_pointMatrix_sub_one _ (hu _ ha)
      have h2 : pointMatrix ((matrixEquiv (k := k) (K := K) (R := K)).symm a).val.ofConv =
          a.val := by
        ext i j
        rw [pointMatrix_apply, ← matrixEquiv_apply, MulEquiv.apply_symm_apply]
      rwa [h2] at h1)
  intro c hc
  refine mem_of_forall_algHom_eq_zero (K := K) fun h hh => ?_
  have h1 : matrixEquiv (ofAlgHom h) = 1 := key _ (by
    intro b hb
    rw [MulEquiv.symm_apply_apply]
    exact hh b hb)
  have h2 : ofAlgHom h = 1 := by
    rw [← map_one (matrixEquiv (k := k) (K := K) (R := K))] at h1
    exact matrixEquiv.injective h1
  have h3 : h c = (1 : (WithConv (K ⊗[k] GLTwo k →ₐ[K] K))ˣ).val.ofConv c := by
    rw [← h2]
    rfl
  rw [h3, one_apply, show Coalgebra.counit (R := K) c = 0 from hc, map_zero]

end Unipotent

section Separation

variable (k : Type*) [Field k] (K : Type*) [Field K] [Algebra k K]

/-- The matrix entry `x i j` off the diagonal lies in the augmentation ideal of the base
change. -/
theorem one_tmul_x_mem_ker_counit {i j : Fin 2} (hij : i ≠ j) :
    (1 : K) ⊗ₜ[k] (x i j : GLTwo k) ∈
      RingHom.ker (Bialgebra.counitAlgHom K (K ⊗[k] GLTwo k)) := by
  rw [RingHom.mem_ker, counit_one_tmul, counit_x, if_neg hij, map_zero]

/-- The upper triangular subgroup of `GL₂` contains the trivial subgroup. -/
theorem map_span_upper_le_ker_counit :
    (Ideal.span {(x 1 0 : GLTwo k)}).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k) ≤
      RingHom.ker (Bialgebra.counitAlgHom K (K ⊗[k] GLTwo k)) := by
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨a, rfl, rfl⟩
  exact one_tmul_x_mem_ker_counit k K (by decide)

/-- The upper unitriangular subgroup of `GL₂` is not trivial. -/
theorem ker_counit_not_le_map_span_upperUnipotent :
    ¬RingHom.ker (Bialgebra.counitAlgHom K (K ⊗[k] GLTwo k)) ≤
      (Ideal.span {(x 1 0 : GLTwo k), x 0 0 - 1, x 1 1 - 1}).map
        (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k) := by
  intro hle
  have h := (forall_mem_map_span_unipotent_iff 1 0
    (ofMatrix (k := k) (K := K) (R := K) (MatrixTwo.mk 1 1 0 1 (by simp)))).2
    ⟨by simp, by simp, by simp⟩ _
    (hle (one_tmul_x_mem_ker_counit k K (i := 0) (j := 1) (by decide)))
  simp at h

/-- The lower unitriangular subgroup of `GL₂` is not trivial. -/
theorem ker_counit_not_le_map_span_lowerUnipotent :
    ¬RingHom.ker (Bialgebra.counitAlgHom K (K ⊗[k] GLTwo k)) ≤
      (Ideal.span {(x 0 1 : GLTwo k), x 0 0 - 1, x 1 1 - 1}).map
        (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k) := by
  intro hle
  have h := (forall_mem_map_span_unipotent_iff 0 1
    (ofMatrix (k := k) (K := K) (R := K) (MatrixTwo.mk 1 0 1 1 (by simp)))).2
    ⟨by simp, by simp, by simp⟩ _
    (hle (one_tmul_x_mem_ker_counit k K (i := 1) (j := 0) (by decide)))
  simp at h

/-- The upper triangular subgroup of `GL₂` is not trivial. -/
theorem ker_counit_not_le_map_span_upper :
    ¬RingHom.ker (Bialgebra.counitAlgHom K (K ⊗[k] GLTwo k)) ≤
      (Ideal.span {(x 1 0 : GLTwo k)}).map
        (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k) := fun hle =>
  ker_counit_not_le_map_span_upperUnipotent k K
    (hle.trans (Ideal.map_mono (Ideal.span_mono (by simp))))

/-- The lower triangular subgroup of `GL₂` is not trivial. -/
theorem ker_counit_not_le_map_span_lower :
    ¬RingHom.ker (Bialgebra.counitAlgHom K (K ⊗[k] GLTwo k)) ≤
      (Ideal.span {(x 0 1 : GLTwo k)}).map
        (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k) := fun hle =>
  ker_counit_not_le_map_span_lowerUnipotent k K
    (hle.trans (Ideal.map_mono (Ideal.span_mono (by simp))))

/-- The lower unitriangular subgroup of `GL₂` is not contained in the upper triangular
subgroup. -/
theorem map_span_upper_not_le_map_span_lowerUnipotent :
    ¬(Ideal.span {(x 1 0 : GLTwo k)}).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k) ≤
      (Ideal.span {(x 0 1 : GLTwo k), x 0 0 - 1, x 1 1 - 1}).map
        (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k) := by
  intro hle
  have h := (forall_mem_map_span_unipotent_iff 0 1
    (ofMatrix (k := k) (K := K) (R := K) (MatrixTwo.mk 1 0 1 1 (by simp)))).2
    ⟨by simp, by simp, by simp⟩ _
    (hle (Ideal.mem_map_of_mem
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k)
      (Ideal.subset_span (Set.mem_singleton (x 1 0 : GLTwo k)))))
  rw [Algebra.TensorProduct.includeRight_apply, ofMatrix_one_tmul_x] at h
  simp at h

/-- The upper unitriangular subgroup of `GL₂` is not contained in the lower triangular
subgroup. -/
theorem map_span_lower_not_le_map_span_upperUnipotent :
    ¬(Ideal.span {(x 0 1 : GLTwo k)}).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k) ≤
      (Ideal.span {(x 1 0 : GLTwo k), x 0 0 - 1, x 1 1 - 1}).map
        (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k) := by
  intro hle
  have h := (forall_mem_map_span_unipotent_iff 1 0
    (ofMatrix (k := k) (K := K) (R := K) (MatrixTwo.mk 1 1 0 1 (by simp)))).2
    ⟨by simp, by simp, by simp⟩ _
    (hle (Ideal.mem_map_of_mem
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k)
      (Ideal.subset_span (Set.mem_singleton (x 0 1 : GLTwo k)))))
  rw [Algebra.TensorProduct.includeRight_apply, ofMatrix_one_tmul_x] at h
  simp at h

/-- The upper triangular subgroup of `GL₂` is not the whole group. -/
theorem map_span_upper_not_le_bot :
    ¬(Ideal.span {(x 1 0 : GLTwo k)}).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k) ≤ ⊥ := by
  intro hle
  have h1 := hle (Ideal.mem_map_of_mem
    (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k)
    (Ideal.subset_span (Set.mem_singleton (x 1 0 : GLTwo k))))
  have h2 := congrArg (ofMatrix (k := k) (K := K) (R := K) (MatrixTwo.mk 1 0 1 1 (by simp)))
    ((Submodule.mem_bot _).1 h1)
  rw [Algebra.TensorProduct.includeRight_apply, ofMatrix_one_tmul_x, map_zero] at h2
  simp at h2

/-- The lower triangular subgroup of `GL₂` is not the whole group. -/
theorem map_span_lower_not_le_bot :
    ¬(Ideal.span {(x 0 1 : GLTwo k)}).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k) ≤ ⊥ := by
  intro hle
  have h1 := hle (Ideal.mem_map_of_mem
    (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k)
    (Ideal.subset_span (Set.mem_singleton (x 0 1 : GLTwo k))))
  have h2 := congrArg (ofMatrix (k := k) (K := K) (R := K) (MatrixTwo.mk 1 1 0 1 (by simp)))
    ((Submodule.mem_bot _).1 h1)
  rw [Algebra.TensorProduct.includeRight_apply, ofMatrix_one_tmul_x, map_zero] at h2
  simp at h2

/-- Over an infinite field, the upper triangular subgroup of `GL₂` is not contained in the upper
unitriangular subgroup. -/
theorem map_span_upperUnipotent_not_le_map_span_upper [Infinite K] :
    ¬(Ideal.span {(x 1 0 : GLTwo k), x 0 0 - 1, x 1 1 - 1}).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k) ≤
      (Ideal.span {(x 1 0 : GLTwo k)}).map
        (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k) := by
  intro hle
  obtain ⟨t, ht0, ht⟩ := MatrixTwo.exists_ne_zero_sq_ne_one K
  have ht1 : t ≠ 1 := fun h => ht (by rw [h, one_pow])
  have h1 := (forall_mem_map_span_iff _
    (ofMatrix (k := k) (K := K) (R := K) (MatrixTwo.mk t 0 0 1 (by simpa using ht0)))).2
    (by rintro _ rfl; simp) _
    (hle (Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp : (x 0 0 - 1 : GLTwo k) ∈ _))))
  rw [Algebra.TensorProduct.includeRight_apply, TensorProduct.tmul_sub, map_sub,
    ofMatrix_one_tmul_x, ← Algebra.TensorProduct.one_def, map_one, sub_eq_zero] at h1
  simp at h1
  exact ht1 h1

/-- Over an infinite field, the lower triangular subgroup of `GL₂` is not contained in the lower
unitriangular subgroup. -/
theorem map_span_lowerUnipotent_not_le_map_span_lower [Infinite K] :
    ¬(Ideal.span {(x 0 1 : GLTwo k), x 0 0 - 1, x 1 1 - 1}).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k) ≤
      (Ideal.span {(x 0 1 : GLTwo k)}).map
        (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k) := by
  intro hle
  obtain ⟨t, ht0, ht⟩ := MatrixTwo.exists_ne_zero_sq_ne_one K
  have ht1 : t ≠ 1 := fun h => ht (by rw [h, one_pow])
  have h1 := (forall_mem_map_span_iff _
    (ofMatrix (k := k) (K := K) (R := K) (MatrixTwo.mk t 0 0 1 (by simpa using ht0)))).2
    (by rintro _ rfl; simp) _
    (hle (Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp : (x 0 0 - 1 : GLTwo k) ∈ _))))
  rw [Algebra.TensorProduct.includeRight_apply, TensorProduct.tmul_sub, map_sub,
    ofMatrix_one_tmul_x, ← Algebra.TensorProduct.one_def, map_one, sub_eq_zero] at h1
  simp at h1
  exact ht1 h1

/-- The union of the upper and of the lower triangular matrices is not a subgroup of `GL₂`: the
base change of the intersection of their ideals is not a Hopf ideal. -/
theorem not_isHopfIdeal_map_inf :
    ¬((Ideal.span {(x 1 0 : GLTwo k)} ⊓ Ideal.span {(x 0 1 : GLTwo k)}).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k)).IsHopfIdeal K := by
  intro hJ
  have hu : ∀ b ∈ (Ideal.span {(x 1 0 : GLTwo k)} ⊓ Ideal.span {(x 0 1 : GLTwo k)}).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k),
      (ofAlgHom (ofMatrix (k := k) (K := K) (R := K)
        (MatrixTwo.mk 1 0 1 1 (by simp)))).val.ofConv b = 0 := fun b hb =>
    (forall_mem_map_span_iff _ (ofMatrix (k := k) (K := K) (R := K)
      (MatrixTwo.mk 1 0 1 1 (by simp)))).2 (by rintro _ rfl; simp) b
      (Ideal.map_mono inf_le_right hb)
  have hv : ∀ b ∈ (Ideal.span {(x 1 0 : GLTwo k)} ⊓ Ideal.span {(x 0 1 : GLTwo k)}).map
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k),
      (ofAlgHom (ofMatrix (k := k) (K := K) (R := K)
        (MatrixTwo.mk 1 1 0 1 (by simp)))).val.ofConv b = 0 := fun b hb =>
    (forall_mem_map_span_iff _ (ofMatrix (k := k) (K := K) (R := K)
      (MatrixTwo.mk 1 1 0 1 (by simp)))).2 (by rintro _ rfl; simp) b
      (Ideal.map_mono inf_le_left hb)
  have hmem : (1 : K) ⊗ₜ[k] (x 1 0 * x 0 1 : GLTwo k) ∈
      (Ideal.span {(x 1 0 : GLTwo k)} ⊓ Ideal.span {(x 0 1 : GLTwo k)}).map
        (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k) :=
    Ideal.mem_map_of_mem _ ⟨Ideal.mul_mem_right _ _ (Ideal.subset_span rfl),
      Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)⟩
  have h1 := mul_apply_eq_zero _ hu hv hmem
  have h2 : (1 : K) ⊗ₜ[k] (x 1 0 * x 0 1 : GLTwo k) =
      ((1 : K) ⊗ₜ[k] (x 1 0 : GLTwo k)) * ((1 : K) ⊗ₜ[k] (x 0 1 : GLTwo k)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  rw [h2, map_mul, mul_apply_one_tmul_x, mul_apply_one_tmul_x] at h1
  simp [Fin.sum_univ_two, ofAlgHom_apply] at h1

/-- The upper unitriangular subgroup of `GL₂` is not normal: the conjugate of an upper
unitriangular matrix by the antidiagonal matrix is lower unitriangular. -/
theorem exists_conj_notMem_upperUnipotent :
    ∃ g h : (WithConv (K ⊗[k] GLTwo k →ₐ[K] K))ˣ,
      (∀ b ∈ (Ideal.span {(x 1 0 : GLTwo k), x 0 0 - 1, x 1 1 - 1}).map
        (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k),
        h.val.ofConv b = 0) ∧
      ¬∀ b ∈ (Ideal.span {(x 1 0 : GLTwo k), x 0 0 - 1, x 1 1 - 1}).map
        (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k),
        (g * h * g⁻¹).val.ofConv b = 0 := by
  refine ⟨ofAlgHom (ofMatrix (k := k) (K := K) (R := K) MatrixTwo.swap),
    ofAlgHom (ofMatrix (k := k) (K := K) (R := K) (MatrixTwo.mk 1 1 0 1 (by simp))),
    (forall_mem_map_span_unipotent_iff 1 0 _).2 ⟨by simp [ofAlgHom_apply],
      by simp [ofAlgHom_apply], by simp [ofAlgHom_apply]⟩, fun h => ?_⟩
  have h1 := ((forall_mem_map_span_unipotent_iff 1 0 _).1 h).1
  have h2 : (matrixHom (k := k) (K := K) (R := K)
      (ofAlgHom (ofMatrix (k := k) (K := K) (R := K) MatrixTwo.swap) *
        ofAlgHom (ofMatrix (k := k) (K := K) (R := K) (MatrixTwo.mk 1 1 0 1 (by simp))) *
        (ofAlgHom (ofMatrix (k := k) (K := K) (R := K) MatrixTwo.swap))⁻¹)).val 1 0 = 0 := h1
  rw [map_mul, map_mul, map_inv, matrixHom_ofAlgHom_ofMatrix, matrixHom_ofAlgHom_ofMatrix,
    MatrixTwo.swap_inv, MatrixTwo.swap_mul_mul_swap, MatrixTwo.val_mk] at h2
  simp at h2

end Separation

end GLTwo

end HopfPoint
