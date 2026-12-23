/-
The parity of the tensor powers of the vector representation of a classical group.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Classical.Marks

/-!
# The parity of the tensor powers of the vector representation

* `TubaWenzl.hom_lpow_polyVector_eq_zero`: if a group element acts by `-1` on the vector
  representation, there are no morphisms between tensor powers of different parity.
* `TubaWenzl.exists_neg_one_orthogonal`, `TubaWenzl.exists_neg_one_symplectic`: the two groups
  contain such an element.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory KazhdanWenzl TensorCat

universe u

namespace TubaWenzl

/-- A group element that acts by `-1` on the vector representation acts by the parity on the
tensor powers. -/
theorem vectorPow_ρ_of_neg_one {k : Type u} [Field k] {G : Type u} [Group G] {n : Type}
    [Fintype n] [DecidableEq n] {ι : G →* Matrix n n k} {g₀ : G} (hg : ι g₀ = -1) (i : ℕ) :
    (PolynomialRep.vectorPow ι i).ρ g₀ = (-1 : k) ^ i • LinearMap.id := by
  induction i with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ i ih =>
    refine TensorProduct.ext' fun x (v : n → k) => ?_
    change (PolynomialRep.vectorPow ι i).ρ g₀ x ⊗ₜ[k] (ι g₀).mulVec v =
      (-1 : k) ^ (i + 1) • (x ⊗ₜ[k] v)
    rw [ih, hg, LinearMap.smul_apply, LinearMap.id_apply, Matrix.neg_mulVec, Matrix.one_mulVec,
      TensorProduct.tmul_neg, ← TensorProduct.smul_tmul', pow_succ, mul_neg_one, neg_smul]

variable {G : Type} [Group G] {n : Type} [Fintype n] [DecidableEq n] {ι : G →* Matrix n n ℂ}

/-- If some element acts by `-1` on the vector representation, tensor powers of different parity
have no morphisms between them. -/
theorem hom_lpow_polyVector_eq_zero (hneg : ∃ g₀, ι g₀ = -1) {m m' : ℕ}
    (hm : ¬ m ≡ m' [MOD 2]) (φ : lpow (polyVector ι) m ⟶ lpow (polyVector ι) m') : φ = 0 := by
  obtain ⟨g₀, hg⟩ := hneg
  let ψ : PolynomialRep.vectorPow ι m ⟶ PolynomialRep.vectorPow ι m' :=
    eqToHom (obj_lpow_polyVector m).symm ≫ φ.hom ≫ eqToHom (obj_lpow_polyVector m')
  have hψ : ψ = 0 := by
    refine Action.hom_ext _ _ (InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun x =>
      ?_)))
    have h := PolynomialRep.fdRep_hom_apply_ρ ψ g₀ x
    rw [vectorPow_ρ_of_neg_one hg, vectorPow_ρ_of_neg_one hg, LinearMap.smul_apply,
      LinearMap.smul_apply, LinearMap.id_apply, LinearMap.id_apply, map_smul] at h
    change ψ.hom.hom.hom x = 0
    have hne : (-1 : ℂ) ^ m - (-1) ^ m' ≠ 0 := by
      rw [neg_one_pow_eq_ite, neg_one_pow_eq_ite]
      unfold Nat.ModEq at hm
      simp only [Nat.even_iff]
      split_ifs with h₁ h₂ h₂ <;> norm_num <;> omega
    exact (smul_eq_zero.1 (by rw [sub_smul, sub_eq_zero]; exact h)).resolve_left hne
  refine ObjectProperty.hom_ext _ ?_
  rw [show φ.hom = eqToHom (obj_lpow_polyVector m) ≫ ψ ≫ eqToHom (obj_lpow_polyVector m').symm by
    simp [ψ], hψ, zero_comp, comp_zero]
  rfl

/-- An element of the orthogonal group acts by `-1` on the vector representation. -/
theorem exists_neg_one_orthogonal (N : ℕ) :
    ∃ g₀, (Matrix.orthogonalGroup (Fin N) ℂ).subtype g₀ = -1 :=
  ⟨⟨-1, (Matrix.mem_orthogonalGroup_iff (Fin N) ℂ).2 (by simp)⟩, rfl⟩

/-- An element of the symplectic group acts by `-1` on the vector representation. -/
theorem exists_neg_one_symplectic (N : ℕ) :
    ∃ g₀, (Matrix.symplecticGroup (Fin N) ℂ).subtype g₀ = -1 :=
  ⟨⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩, rfl⟩

end TubaWenzl
