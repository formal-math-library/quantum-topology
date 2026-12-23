import Canon.Subfactor.Witnesses.TwistedDiagonal

/-!
# Operators as matrices of operators

An isometry family identifies the operators on a sum of copies of a Hilbert space with matrices of
operators. The operators with entries in a von Neumann algebra are the matrices over it.

## Main results

* `FurtherTheorems.IndexFour.ext_entry`, `FurtherTheorems.IndexFour.exists_entry_eq`: the entries
  determine an operator, and they are arbitrary.
* `FurtherTheorems.IndexFour.exists_matrices_starAlgEquiv`: the operators with entries in an algebra.
-/

open MatrixAmplification

namespace FurtherTheorems.IndexFour

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → H →L[ℂ] K}

/-- Operators with the same entries are equal. -/
theorem ext_entry (hv : IsIsometryFamily v) {x y : K →L[ℂ] K}
    (h : ∀ i j, entry v i j x = entry v i j y) : x = y :=
  hv.ext fun j ξ => by
    rw [hv.apply_eq_sum_entry x, hv.apply_eq_sum_entry y]
    exact Finset.sum_congr rfl fun i _ => by rw [h]

/-- There is an operator with given entries. -/
theorem exists_entry_eq (hv : IsIsometryFamily v) (X : Matrix ι ι (H →L[ℂ] H)) :
    ∃ x, ∀ i j, entry v i j x = X i j := by
  refine ⟨∑ k, ∑ l, diag v (X k l) * unit v k l, fun i j => ?_⟩
  let φ : (K →L[ℂ] K) →+ (H →L[ℂ] H) :=
    ⟨⟨entry v i j, by ext ξ; simp [entry_apply]⟩, entry_add i j⟩
  change φ _ = _
  simp_rw [map_sum]
  refine (Finset.sum_eq_single i (fun k _ hk => Finset.sum_eq_zero fun l _ => ?_) (by simp)).trans
    ((Finset.sum_eq_single j (fun l _ hl => ?_) (by simp)).trans ?_)
  · exact (entry_diag_mul hv i j _ _).trans (by rw [entry_unit hv, if_neg fun h => hk h.1.symm,
      mul_zero])
  · exact (entry_diag_mul hv i j _ _).trans (by rw [entry_unit hv, if_neg fun h => hl h.2,
      mul_zero])
  · exact (entry_diag_mul hv i j _ _).trans (by rw [entry_unit hv, if_pos ⟨rfl, rfl⟩, mul_one])

/-- The operators with entries in a von Neumann algebra are the matrices over it. -/
theorem exists_matrices_starAlgEquiv (hv : IsIsometryFamily v) (P : VonNeumannAlgebra H) :
    ∃ Ψ : (matrices v P).toStarSubalgebra ≃⋆ₐ[ℂ] Matrix ι ι P.toStarSubalgebra,
      ∀ x i j, (Ψ x i j : H →L[ℂ] H) = entry v i j x := by
  let Ψ : (matrices v P).toStarSubalgebra →⋆ₐ[ℂ] Matrix ι ι P.toStarSubalgebra :=
    { toFun := fun x => .of fun i j => ⟨entry v i j x, (mem_matrices_iff hv).1 x.2 i j⟩
      map_one' := by
        refine Matrix.ext fun i j => Subtype.ext ((entry_one hv i j).trans ?_)
        rw [Matrix.one_apply]
        split_ifs <;> rfl
      map_mul' := fun x y => by
        refine Matrix.ext fun i j => Subtype.ext ((entry_mul hv i j _ _).trans ?_)
        rw [Matrix.mul_apply]
        simp
      map_zero' := by
        refine Matrix.ext fun i j => Subtype.ext ?_
        change entry v i j 0 = 0
        ext ξ
        simp [entry_apply]
      map_add' := fun x y => Matrix.ext fun i j => Subtype.ext (entry_add i j _ _)
      commutes' := fun c => by
        refine Matrix.ext fun i j => Subtype.ext ?_
        rw [Matrix.algebraMap_matrix_apply]
        change entry v i j (algebraMap ℂ (K →L[ℂ] K) c) = _
        rw [Algebra.algebraMap_eq_smul_one, entry_smul, entry_one hv]
        split_ifs
        · exact (Algebra.algebraMap_eq_smul_one c).symm
        · exact smul_zero c
      map_star' := fun x => Matrix.ext fun i j => Subtype.ext (entry_star i j _) }
  refine ⟨StarAlgEquiv.ofBijective Ψ ⟨fun x y h => Subtype.ext (ext_entry hv fun i j => ?_),
    fun X => ?_⟩, fun x i j => rfl⟩
  · exact congrArg (fun Z : Matrix ι ι P.toStarSubalgebra => (Z i j : H →L[ℂ] H)) h
  · obtain ⟨x, hx⟩ := exists_entry_eq hv (X.map Subtype.val)
    exact ⟨⟨x, (mem_matrices_iff hv).2 fun i j => hx i j ▸ (X i j).2⟩,
      Matrix.ext fun i j => Subtype.ext (hx i j)⟩

end FurtherTheorems.IndexFour
