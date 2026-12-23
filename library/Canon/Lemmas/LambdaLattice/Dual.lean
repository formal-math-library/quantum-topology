import Canon.LambdaLattice.Dual
import Canon.Lemmas.LambdaLattice.CommutingSquares

/-!
# Properties of the dual of a λ-lattice

* `CommutingSquareLattice.IsDual.congr`: duality respects isomorphism on both sides.
* `CommutingSquareLattice.IsDual.isomorphic`: two duals of one λ-lattice are isomorphic.
* `CommutingSquareLattice.IsDual.modulus_eq`: a λ-lattice and its dual have the same modulus.
* `CommutingSquareLattice.IsDual.mul_comm`: if `A (i + 1) (j + 1)` is commutative, so is the
  algebra `A i j` of the dual.
-/

namespace CommutingSquareLattice

namespace IsDual

universe u v w x

variable {𝔄 : Type u} {𝔅 : Type v} {ℭ : Type w} {𝔇 : Type x} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
  [StarModule ℂ 𝔄] [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  [Ring ℭ] [StarRing ℭ] [Algebra ℂ ℭ] [StarModule ℂ ℭ]
  [Ring 𝔇] [StarRing 𝔇] [Algebra ℂ 𝔇] [StarModule ℂ 𝔇]
  {L : CommutingSquareLattice 𝔄} {L' : CommutingSquareLattice 𝔅}

/-- A dual of `L` is a dual of every λ-lattice isomorphic to `L`, and so is every λ-lattice
isomorphic to it. -/
theorem congr {L₁ : CommutingSquareLattice ℭ} {L₁' : CommutingSquareLattice 𝔇}
    (h : L.IsDual L') (hL : L.Isomorphic L₁) (hL' : L'.Isomorphic L₁') : L₁.IsDual L₁' := by
  obtain ⟨ψ, hψ, hmem, hsurj, he, hR, hE⟩ := h
  obtain ⟨φ, hφ, hφe, hφR, hφE⟩ := hL
  obtain ⟨χ, hχ, hχe, hχR, hχE⟩ := hL'
  have happ : ∀ x, ((φ : 𝔄 →⋆ₐ[ℂ] ℭ).comp (ψ.comp (χ.symm : 𝔇 →⋆ₐ[ℂ] 𝔅))) x =
      φ (ψ (χ.symm x)) := fun x => rfl
  have hmem' : ∀ i j x, x ∈ L₁'.alg i j → χ.symm x ∈ L'.alg i j := fun i j x hx => by
    rw [hχ i j, χ.apply_symm_apply]
    exact hx
  refine ⟨(φ : 𝔄 →⋆ₐ[ℂ] ℭ).comp (ψ.comp (χ.symm : 𝔇 →⋆ₐ[ℂ] 𝔅)), fun x y hxy => ?_,
    fun i j x => ?_, fun i j y hy => ?_, fun j hj => ?_, fun i j x y hxy => ?_,
    fun i j x y hxy => ?_⟩
  · rw [happ, happ] at hxy
    exact χ.symm.injective (hψ (φ.injective hxy))
  · rw [happ, ← hφ, ← hmem, hχ i j, χ.apply_symm_apply]
  · have hy' : φ.symm y ∈ L.alg (i + 1) (j + 1) := by
      rw [hφ, φ.apply_symm_apply]
      exact hy
    obtain ⟨x, hx⟩ := hsurj i j _ hy'
    exact ⟨χ x, by rw [happ, χ.symm_apply_apply, hx, φ.apply_symm_apply]⟩
  · rw [happ, ← hφe, ← he j hj, ← hχe, χ.symm_apply_apply]
  · rw [happ] at hxy ⊢
    have h1 := hχR i j ⟨χ.symm x, hmem' _ _ _ x.2⟩ x (χ.apply_symm_apply x)
    rw [← h1, χ.symm_apply_apply]
    have h2 : ψ (χ.symm x) ∈ L.alg (i + 1) (j + 1 + 1) := (hmem _ _ _).1 (hmem' _ _ _ x.2)
    rw [hR i j ⟨χ.symm x, hmem' _ _ _ x.2⟩ ⟨ψ (χ.symm x), h2⟩ rfl]
    exact hφR (i + 1) (j + 1) _ y hxy
  · rw [happ] at hxy ⊢
    have h1 := hχE i j ⟨χ.symm x, hmem' _ _ _ x.2⟩ x (χ.apply_symm_apply x)
    rw [← h1, χ.symm_apply_apply]
    have h2 : ψ (χ.symm x) ∈ L.alg (i + 1) (j + 1) := (hmem _ _ _).1 (hmem' _ _ _ x.2)
    rw [hE i j ⟨χ.symm x, hmem' _ _ _ x.2⟩ ⟨ψ (χ.symm x), h2⟩ rfl]
    exact hφE (i + 1) (j + 1) _ y hxy

/-- **The dual is unique up to isomorphism.** Two duals of one λ-lattice are isomorphic. -/
theorem isomorphic {L'' : CommutingSquareLattice ℭ} (h : L.IsDual L') (h' : L.IsDual L'') :
    L'.Isomorphic L'' := by
  obtain ⟨ψ, hψ, hmem, hsurj, he, hR, hE⟩ := h
  obtain ⟨χ, hχ, hmem', hsurj', he', hR', hE'⟩ := h'
  have hto : ∀ x, ∃ y, χ y = ψ x := fun x => by
    obtain ⟨n, hn⟩ := L'.exists_mem_alg x
    exact hsurj' 0 n _ ((hmem 0 n x).1 hn)
  have hfrom : ∀ y, ∃ x, ψ x = χ y := fun y => by
    obtain ⟨n, hn⟩ := L''.exists_mem_alg y
    exact hsurj 0 n _ ((hmem' 0 n y).1 hn)
  choose f hf using hto
  choose g hg using hfrom
  let φ : 𝔅 ≃⋆ₐ[ℂ] ℭ :=
    { toFun := f
      invFun := g
      left_inv := fun x => hψ (by rw [hg, hf])
      right_inv := fun y => hχ (by rw [hf, hg])
      map_mul' := fun x y => hχ (by rw [map_mul, hf, hf, hf, map_mul])
      map_add' := fun x y => hχ (by rw [map_add, hf, hf, hf, map_add])
      map_star' := fun x => hχ (by rw [map_star, hf, hf, map_star])
      map_smul' := fun c x => hχ (by rw [map_smul, hf, hf, map_smul]) }
  have hφ : ∀ x, χ (φ x) = ψ x := hf
  refine ⟨φ, fun i j x => ?_, fun j => ?_, fun i j x y hxy => ?_, fun i j x y hxy => ?_⟩
  · rw [hmem, ← hφ, ← hmem']
  · refine hχ ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [hφ, L'.e_zero, L''.e_zero, map_zero, map_zero]
    · rw [hφ, he j hj, he' j hj]
  · refine hχ ?_
    have hm : ψ x ∈ L.alg (i + 1) (j + 1 + 1) := (hmem _ _ _).1 x.2
    rw [hφ, hR i j x ⟨ψ x, hm⟩ rfl]
    exact (hR' i j y ⟨ψ x, hm⟩ (by rw [← hxy, hφ])).symm
  · refine hχ ?_
    have hm : ψ x ∈ L.alg (i + 1) (j + 1) := (hmem _ _ _).1 x.2
    rw [hφ, hE i j x ⟨ψ x, hm⟩ rfl]
    exact (hE' i j y ⟨ψ x, hm⟩ (by rw [← hxy, hφ])).symm

/-- A λ-lattice and its dual have the same modulus. -/
theorem modulus_eq (h : L.IsDual L') : L.modulus = L'.modulus := by
  obtain ⟨ψ, -, -, -, he, hR, -⟩ := h
  refine L.modulus_eq_of_inv_sq_eq L' ?_
  have h1 := hR 0 1 ⟨L'.e 1, L'.e_mem 1 le_rfl⟩
    ⟨L.e 2, L.e_mem 2 (Nat.le_succ 1)⟩ (he 1 le_rfl)
  rw [L'.condR_e 0 1 le_rfl _ rfl, L.condR_e 1 2 le_rfl _ rfl, map_smul, map_one] at h1
  have := L.nontrivial
  have h2 := sub_eq_zero.2 h1
  rw [← sub_smul] at h2
  exact (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right one_ne_zero)).symm

/-- If the algebra `A (i + 1) (j + 1)` is commutative, so is the algebra `A i j` of the dual. -/
theorem mul_comm (h : L.IsDual L') {i j : ℕ}
    (hc : ∀ x ∈ L.alg (i + 1) (j + 1), ∀ y ∈ L.alg (i + 1) (j + 1), x * y = y * x) {x y : 𝔅}
    (hx : x ∈ L'.alg i j) (hy : y ∈ L'.alg i j) : x * y = y * x := by
  obtain ⟨ψ, hψ, hmem, -⟩ := h
  refine hψ ?_
  rw [map_mul, map_mul]
  exact hc _ ((hmem i j x).1 hx) _ ((hmem i j y).1 hy)

end IsDual

end CommutingSquareLattice
