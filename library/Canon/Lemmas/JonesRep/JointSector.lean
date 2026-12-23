import Canon.Lemmas.JonesRep.JointBase
import Canon.Lemmas.JonesRep.SeedTenBlock
import Canon.Lemmas.JonesRep.Rep
import Canon.Lemmas.JonesRep.Density

/-!
# From the joint claim to the sector representations

The claim `JonesRep.JointDense r n` of the induction on the number of strands is a statement
about matrices on walks. Here it is turned into the density statement for the representations
`JonesRep.sectorRep r n ℓ` of the braid group: the closure of the image of the braid group in
every sector contains the special unitary group (`JointDense.closureContainsSU_sectorRep`). The
walks to `ℓ` are numbered to get a basis indexed by `Fin m`, in which the matrices of the
representation are the unitary matrices `JonesRep.sectorHom`, and every product of braid
matrices and their adjoints is the matrix of a braid (`sectorMonoid_subset_range`).

The induction itself is assembled here from its base (`jointDense_of_le_two`,
`jointDense_three`, and `jointDense_ten_five` for `r = 10`) and its step (`JointDense.succ`):
`jointDense_of_ne_ten` for `r ≥ 5` other than `6` and `10`, `jointDense_ten` for `r = 10` from
five strands on, and `jointDense` for both. The result for the sector representations is
`closureContainsSU_sectorRep`.
-/

namespace JonesRep

open Braid Matrix

variable {r n : ℕ}

/-- Every product of braid matrices of a sector and their adjoints is the matrix of a braid. -/
theorem sectorMonoid_subset_range (r n ℓ : ℕ) :
    (sectorMonoid r n ℓ : Set (Matrix (Path r n ℓ) (Path r n ℓ) ℂ)) ⊆
      Set.range fun b : BraidGroup n =>
        (sectorHom r n ℓ b : Matrix (Path r n ℓ) (Path r n ℓ) ℂ) := by
  have hle : sectorMonoid r n ℓ ≤
      MonoidHom.mrange ((Matrix.unitaryGroup (Path r n ℓ) ℂ).subtype.comp (sectorHom r n ℓ)) := by
    unfold sectorMonoid
    rw [Submonoid.closure_le]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨BraidGroup.σ i, sectorHom_σ i⟩
    · refine ⟨(BraidGroup.σ i)⁻¹, ?_⟩
      show ((sectorHom r n ℓ (BraidGroup.σ i)⁻¹ : Matrix.unitaryGroup (Path r n ℓ) ℂ) :
        Matrix (Path r n ℓ) (Path r n ℓ) ℂ) = star (braidMatrix r n ℓ i)
      rw [map_inv, Matrix.UnitaryGroup.inv_val, sectorHom_σ]
  intro M hM
  obtain ⟨b, hb⟩ := hle hM
  exact ⟨b, hb⟩

/-- If the claim of the induction holds on `n` strands, the closure of the image of the braid
group in every sector contains the special unitary group. -/
theorem JointDense.closureContainsSU_sectorRep (h : JointDense r n) (ℓ : ℕ) :
    ClosureContainsSU (sectorRep r n ℓ) := by
  classical
  let e : Path r n ℓ ≃ Fin (Fintype.card (Path r n ℓ)) := Fintype.equivFin _
  let b : Module.Basis (Fin (Fintype.card (Path r n ℓ))) ℂ (Path r n ℓ → ℂ) :=
    (Pi.basisFun ℂ (Path r n ℓ)).reindex e
  have hmat : ∀ g : BraidGroup n, LinearMap.toMatrix b b (sectorRep r n ℓ g) =
      (sectorHom r n ℓ g : Matrix (Path r n ℓ) (Path r n ℓ) ℂ).submatrix e.symm e.symm := by
    intro g
    ext i j
    rw [LinearMap.toMatrix_apply, sectorRep_apply]
    simp [b, Matrix.toLin'_apply]
  have hunit : ∀ g : BraidGroup n,
      LinearMap.toMatrix b b (sectorRep r n ℓ g) ∈
        unitaryGroup (Fin (Fintype.card (Path r n ℓ))) ℂ := by
    intro g
    rw [hmat, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.1 (sectorHom r n ℓ g).2, Matrix.submatrix_one_equiv]
  refine ⟨_, b, hunit, fun u hu => ?_⟩
  by_cases hℓ : ℓ < r
  · obtain ⟨hu1, hu2⟩ := Matrix.mem_specialUnitaryGroup_iff.1 hu
    have hu' : u.submatrix e e ∈ specialUnitaryGroup (Path r n ℓ) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
          ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.1 hu1,
          Matrix.submatrix_one_equiv]
      · rw [Matrix.det_submatrix_equiv_self, hu2]
    have h1 := h.mem_closure ⟨ℓ, hℓ⟩ hu'
    have h2 := closure_mono (sectorMonoid_subset_range r n ℓ) h1
    have hcont : Continuous fun M : Matrix (Path r n ℓ) (Path r n ℓ) ℂ =>
        M.submatrix e.symm e.symm := continuous_id.matrix_submatrix _ _
    have h3 : (u.submatrix e e).submatrix e.symm e.symm ∈ _ :=
      image_closure_subset_closure_image hcont ⟨_, h2, rfl⟩
    have e1 : (u.submatrix e e).submatrix e.symm e.symm = u := by
      ext i j
      simp
    rw [e1, ← Set.range_comp] at h3
    have e2 : (fun g : BraidGroup n => LinearMap.toMatrix b b (sectorRep r n ℓ g)) =
        (fun M : Matrix (Path r n ℓ) (Path r n ℓ) ℂ => M.submatrix e.symm e.symm) ∘
          fun g : BraidGroup n =>
            (sectorHom r n ℓ g : Matrix (Path r n ℓ) (Path r n ℓ) ℂ) :=
      funext hmat
    rw [e2]
    exact h3
  · have : IsEmpty (Path r n ℓ) := Fintype.card_eq_zero_iff.1 (card_path_of_le n (not_lt.1 hℓ))
    have : IsEmpty (Fin (Fintype.card (Path r n ℓ))) := e.symm.isEmpty
    exact subset_closure ⟨1, Subsingleton.elim _ _⟩

/-! ### The induction -/

/-- The claim of the induction holds for every number of strands when `r ≥ 5` is not `6` or
`10`. -/
theorem jointDense_of_ne_ten (h5 : 5 ≤ r) (h6 : r ≠ 6) (h10 : r ≠ 10) (n : ℕ) :
    JointDense r n := by
  rcases Nat.lt_or_ge n 3 with hn | hn
  · exact jointDense_of_le_two (by omega) (by omega)
  · induction n, hn using Nat.le_induction with
    | base => exact jointDense_three h5 h6 h10
    | succ k hk ih =>
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      exact JointDense.succ h5 (by omega) ih

/-- For `r = 10` the claim of the induction holds from five strands on. -/
theorem jointDense_ten {n : ℕ} (hn : 5 ≤ n) : JointDense 10 n := by
  induction n, hn using Nat.le_induction with
  | base => exact jointDense_ten_five
  | succ k hk ih =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact JointDense.succ (by norm_num) (by omega) ih

/-- **The claim of the induction.** For `r ≥ 5` other than `6`, and with at least five strands
when `r = 10`, the joint Lie algebra of the path model contains every traceless skew-Hermitian
matrix placed in one sector. -/
theorem jointDense (h5 : 5 ≤ r) (h6 : r ≠ 6) {n : ℕ} (hn : r = 10 → 5 ≤ n) : JointDense r n := by
  by_cases h10 : r = 10
  · subst h10
    exact jointDense_ten (hn rfl)
  · exact jointDense_of_ne_ten h5 h6 h10 n

/-- **Density in the sectors of the path model.** For `r ≥ 5` other than `6`, and with at least
five strands when `r = 10`, the closure of the image of the braid group in every sector of the
path model contains the special unitary group. -/
theorem closureContainsSU_sectorRep (h5 : 5 ≤ r) (h6 : r ≠ 6) {n : ℕ} (hn : r = 10 → 5 ≤ n)
    (ℓ : ℕ) : ClosureContainsSU (sectorRep r n ℓ) :=
  (jointDense h5 h6 hn).closureContainsSU_sectorRep ℓ

end JonesRep
