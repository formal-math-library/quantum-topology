/-
Johnson homomorphisms of mapping classes and their tensors.
-/
import Canon.Lemmas.HomologyCylinder.BoundaryTwist
import Canon.Lemmas.HomologyCylinder.JohnsonKernel
import Canon.Lemmas.HomologyCylinder.SymplecticBoundaryBasis

/-!
# Johnson homomorphisms of mapping classes

On a term of the Johnson filtration with `k ≥ 1` the Johnson homomorphism is additive in the
mapping class.  Its tensor, in a symplectic basis bounded by the boundary loop, is unique, lies
in `D_k(H)`, and vanishes exactly on the next term; the twist along the boundary gives an element
other than zero for `k = 2`.

## Main results

* `Surface.OneBoundary.IsJohnsonPair.comp`, `Surface.OneBoundary.IsJohnsonPair.piMap_mul`.
* `Surface.OneBoundary.exists_isJohnsonPairTensor_piMap`: the tensor of a mapping class.
* `Surface.OneBoundary.exists_isJohnsonPairTensor_ne_zero`: one that is not zero.
-/

noncomputable section

open AlgebraicTopology
open scoped TensorProduct commutatorElement

namespace Surface.OneBoundary

variable {g : ℕ} {S : OneBoundary g} {k : ℕ}
  {f₁ f₂ : FundamentalGroup S.carrier S.basepoint →* FundamentalGroup S.carrier S.basepoint}
  {τ₁ τ₂ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
    Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)}

/-- The map of a nilpotent quotient induced by the identity is the identity. -/
theorem map_lowerCentralQuotient_id (S : OneBoundary g) (k : ℕ) :
    (QuotientGroup.map _ _ (MonoidHom.id (FundamentalGroup S.carrier S.basepoint))
        (Group.lowerCentralSeries_le_comap _ k)) =
      MonoidHom.id _ :=
  QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun _ => rfl)

/-- The identity is bijective on every nilpotent quotient. -/
theorem bijective_map_lowerCentralQuotient_id (S : OneBoundary g) (k : ℕ) :
    Function.Bijective (QuotientGroup.map _ _
        (MonoidHom.id (FundamentalGroup S.carrier S.basepoint))
        (Group.lowerCentralSeries_le_comap _ k)) := by
  rw [S.map_lowerCentralQuotient_id k]
  exact Function.bijective_id

/-- For `k ≥ 1` the Johnson homomorphisms of endomorphisms add under composition. -/
theorem IsJohnsonPair.comp (hk : 1 ≤ k) (h₁ : S.IsJohnsonPair (MonoidHom.id _) f₁ k τ₁)
    (h₂ : S.IsJohnsonPair (MonoidHom.id _) f₂ k τ₂) {τ : _}
    (hτ : ∀ h, (τ h).toMul = (τ₂ h).toMul * (τ₁ h).toMul) :
    S.IsJohnsonPair (MonoidHom.id _) (f₁.comp f₂) k τ := by
  intro x
  have e₁ := h₁ x
  have e₂ := h₂ x
  have hp := h₁.map_lowerCentralPiece hk (τ₂ (S.homologyClass x)).toMul
  simp only [S.map_lowerCentralQuotient_id, MonoidHom.id_apply] at e₁ e₂ hp ⊢
  rw [hτ, Subgroup.coe_mul, mul_assoc, e₁,
    show QuotientGroup.map _ _ (f₁.comp f₂) (Group.lowerCentralSeries_le_comap _ (k + 1))
        (QuotientGroup.mk x) =
      QuotientGroup.map _ _ f₁ (Group.lowerCentralSeries_le_comap _ (k + 1))
        ((QuotientGroup.map _ _ f₂ (Group.lowerCentralSeries_le_comap _ (k + 1)))
            (QuotientGroup.mk x)) from rfl,
    ← e₂, map_mul, hp]

/-- **The Johnson homomorphism is additive in the mapping class.** -/
theorem IsJohnsonPair.piMap_mul (hk : 1 ≤ k) {φ ψ : S.homeoGroup}
    (h₁ : S.IsJohnsonPair (MonoidHom.id _) (S.piMap (QuotientGroup.mk φ)).1.toMonoidHom k τ₁)
    (h₂ : S.IsJohnsonPair (MonoidHom.id _) (S.piMap (QuotientGroup.mk ψ)).1.toMonoidHom k τ₂)
    {τ : _} (hτ : ∀ h, (τ h).toMul = (τ₂ h).toMul * (τ₁ h).toMul) :
    S.IsJohnsonPair (MonoidHom.id _) (S.piMap (QuotientGroup.mk (φ * ψ))).1.toMonoidHom k τ := by
  have he : (S.piMap (QuotientGroup.mk (φ * ψ))).1.toMonoidHom =
      (S.piMap (QuotientGroup.mk φ)).1.toMonoidHom.comp
        (S.piMap (QuotientGroup.mk ψ)).1.toMonoidHom := by
    rw [QuotientGroup.mk_mul, map_mul]
    rfl
  rw [he]
  exact h₁.comp hk h₂ hτ

/-- The zero element of `H ⊗ L` is the tensor of the zero homomorphism. -/
theorem isJohnsonPairTensor_zero {X : Type}
    {b : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint)}
    {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    {Φ : Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k) ≃+
      FreeLieAlgebra.gradedPart ℤ X (k + 1)}
    (hI : S.IsIntersectionForm ω) (hL : b.IsLieClassEquiv k Φ) :
    S.IsJohnsonPairTensor b ω Φ 0 0 :=
  ⟨⟨hI, hL⟩, zero_mem _, fun h => by
    simp only [map_zero]
    exact (congrArg Subtype.val (map_zero Φ)).symm⟩

/-- **The tensor of a mapping class in the `k`-th term.**  For a symplectic basis bounded by the
boundary loop it is unique, lies in `D_k(H)`, and is zero exactly in the next term. -/
theorem exists_isJohnsonPairTensor_piMap (S : OneBoundary g) (hk : 1 ≤ k) {φ : S.homeoGroup}
    (hφ : S.InJohnsonTerm k φ) :
    ∃ (ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier)))
      (b : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup S.carrier S.basepoint))
      (Φ : Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k) ≃+
        FreeLieAlgebra.gradedPart ℤ (Fin (2 * g)) (k + 1))
      (τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
        Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k))
      (t : (Fin (2 * g) →₀ ℤ) ⊗[ℤ] FreeLieAlgebra ℤ (Fin (2 * g))),
      S.IsJohnsonPair (MonoidHom.id _) (S.piMap (QuotientGroup.mk φ)).1.toMonoidHom k τ ∧
      S.IsJohnsonPairTensor b ω Φ τ t ∧ (∀ t', S.IsJohnsonPairTensor b ω Φ τ t' → t' = t) ∧
      t ∈ FreeLieAlgebra.bracketKernelB ℤ (Fin (2 * g)) (k + 1) ∧
      (t = 0 ↔ S.InJohnsonTerm (k + 1) φ) := by
  have hid := S.map_lowerCentralQuotient_id
  have hbij := S.bijective_map_lowerCentralQuotient_id
  obtain ⟨ω, b, e, ε, γ, hI, hb, hγ, hγw⟩ := S.exists_isSymplecticBasis
  obtain ⟨Φ, hL, hΦ⟩ := b.exists_isLieClassEquiv k
  obtain ⟨τ, hτ⟩ := exists_isJohnsonPair (hbij k).1 (hbij (k + 1)) ((hid k).trans hφ.symm)
  have hω := hb.bijective_flip
  obtain ⟨t, ht⟩ := exists_isJohnsonPairTensor b hI hL hω (τ := τ)
  let γ' : Path (⟨S.basepoint, S.basepoint_mem⟩ : S.boundary) ⟨S.basepoint, S.basepoint_mem⟩ :=
    { toFun := fun s => ⟨γ s, hγ s⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  have hfix : (S.piMap (QuotientGroup.mk φ)).1
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) :=
    (mem_fixingSubgroup_iff _).1 (S.piMap (QuotientGroup.mk φ)).2 _
      ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ'), rfl⟩
  refine ⟨ω, b, Φ, τ, t, hτ, ht, fun t' ht' => IsJohnsonPairTensor.eq b hω.2 ht' ht,
    ht.mem_bracketKernelB hb hk hΦ (hbij (k + 2)).1 hτ (hγw ▸ hfix), ?_⟩
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩
    ((hτ.eq_zero_iff (hbij (k + 1)).1).trans (by rw [hid (k + 1)]; exact eq_comm))
  · refine AddMonoidHom.ext fun c => Φ.injective ?_
    rw [AddMonoidHom.zero_apply, map_zero]
    exact Subtype.ext ((ht.2.2 c).symm.trans (by simp [h]))
  · subst h
    exact IsJohnsonPairTensor.eq b hω.2 ht (isJohnsonPairTensor_zero hI hL)

/-- A surface of genus one, a mapping class and the tensor, not zero, of its Johnson homomorphism
in `D_2(H)`. -/
theorem exists_isJohnsonPairTensor_ne_zero :
    ∃ (S : OneBoundary 1) (φ : S.homeoGroup)
      (ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier)))
      (b : FreeGroupBasis (Fin (2 * 1)) (FundamentalGroup S.carrier S.basepoint))
      (Φ : Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) 2) ≃+
        FreeLieAlgebra.gradedPart ℤ (Fin (2 * 1)) (2 + 1))
      (τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
        Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) 2))
      (t : (Fin (2 * 1) →₀ ℤ) ⊗[ℤ] FreeLieAlgebra ℤ (Fin (2 * 1))),
      S.InJohnsonTerm 2 φ ∧
      S.IsJohnsonPair (MonoidHom.id _) (S.piMap (QuotientGroup.mk φ)).1.toMonoidHom 2 τ ∧
      S.IsJohnsonPairTensor b ω Φ τ t ∧ (∀ t', S.IsJohnsonPairTensor b ω Φ τ t' → t' = t) ∧
      t ∈ FreeLieAlgebra.bracketKernelB ℤ (Fin (2 * 1)) (2 + 1) ∧ t ≠ 0 := by
  obtain ⟨S, φ, -, h2, h3, -⟩ := exists_inJohnsonTerm_two
  obtain ⟨ω, b, Φ, τ, t, hτ, ht, hu, hmem, hz⟩ := S.exists_isJohnsonPairTensor_piMap one_le_two h2
  exact ⟨S, φ, ω, b, Φ, τ, t, h2, hτ, ht, hu, hmem, fun h => h3 (hz.1 h)⟩

end Surface.OneBoundary

end
