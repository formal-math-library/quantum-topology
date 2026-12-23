import Canon.Lemmas.HomologyCylinder.JohnsonKernel
import Canon.Lemmas.HomologyCylinder.Stallings

/-!
# The target of the Johnson homomorphisms of homology cylinders

Let a basis `b₀` of the fundamental group of the surface be symplectic for the intersection form
and let both embeddings of a homology cylinder agree on the product of the commutators of its
pairs, as they do when that product is a boundary loop. For every basis `b` and every `k ≥ 1`
the cylinder in the `k`-th term then has a unique Johnson homomorphism, with a unique tensor in
the coordinates of `b`, which lies in `D_k(H)`. Conversely an element of `D_k(H)` in the
coordinates of `b` prescribes values on `b₀` which fix that product modulo the term `k + 2`.

## Main results

* `HomologyCylinder.exists_johnsonHom_mem_bracketKernelB`,
  `HomologyCylinder.exists_johnsonHom_piMinus_piPlus_mem_bracketKernelB`: the clause on the target
  for both orders of the embeddings.
* `Surface.OneBoundary.IsSymplecticBasis.exists_values_changeBasis`: the reduction of
  surjectivity to prescribed values on the symplectic basis.
-/

noncomputable section

open AlgebraicTopology
open scoped commutatorElement TensorProduct

namespace FreeLieAlgebra

variable {R : Type*} [CommRing R] {X : Type*}

/-- Changes of generators inverse to each other act inversely on `H ⊗ L(H)`. -/
theorem tensorMap_tensorMap_of_comp_eq_id (f f' : (X →₀ R) →ₗ[R] (X →₀ R))
    (h : f.comp f' = LinearMap.id) (t : (X →₀ R) ⊗[R] FreeLieAlgebra R X) :
    TensorProduct.map f (linearLift f).toLinearMap
      (TensorProduct.map f' (linearLift f').toLinearMap t) = t := by
  have hl : (linearLift f).comp (linearLift f') = LieHom.id := hom_ext fun x => by
    rw [LieHom.comp_apply, linearLift_of, linearLift_generators, ← f.comp_apply, h,
      LinearMap.id_apply, generators_single, one_smul]
    rfl
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a y =>
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, ← LinearMap.comp_apply, h,
      LinearMap.id_apply]
    exact congrArg (a ⊗ₜ[R] ·) (LieHom.congr_fun hl y)
  | add u v hu hv => rw [map_add, map_add, hu, hv]

end FreeLieAlgebra

namespace Surface.OneBoundary

variable {g : ℕ} {S : OneBoundary g} {X : Type}
  {b b₀ : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint)}
  {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
  {e : Fin g ⊕ Fin g ≃ X} {ε : ℤ} {k : ℕ}
  {Φ : Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k) ≃+
    FreeLieAlgebra.gradedPart ℤ X (k + 1)}

/-- The changes of generators between two bases are inverse to each other. -/
theorem linMap_changeHom_comp :
    (FreeGroup.linMap (changeHom b b₀)).comp (FreeGroup.linMap (changeHom b₀ b)) =
      LinearMap.id := by
  refine LinearMap.ext fun v => (basisClass_bijective b).1 ?_
  rw [LinearMap.comp_apply, ← LinearMap.comp_apply (S.basisClass b), basisClass_comp_changeHom,
    ← LinearMap.comp_apply (S.basisClass b₀), basisClass_comp_changeHom, LinearMap.id_apply]

/-- An element of the kernel of the bracket map in the coordinates of a basis `b` prescribes
values on a symplectic basis `b₀` which fix the product of the commutators of the pairs modulo
the term `k + 2`; a homomorphism with these values has that tensor. -/
theorem IsSymplecticBasis.exists_values_changeBasis (hb : IsSymplecticBasis b₀ ω e ε)
    (hI : S.IsIntersectionForm ω) (hL : b.IsLieClassEquiv k Φ)
    (hk : 1 ≤ k)
    (hΦ : ∀ z, Φ (Additive.ofMul (FreeGroupBasis.toPiece k z)) = (b.termLie k z).toAdd)
    {t : (X →₀ ℤ) ⊗[ℤ] FreeLieAlgebra ℤ X}
    (ht : t ∈ FreeLieAlgebra.bracketKernelB ℤ X (k + 1)) :
    ∃ z : X → (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries k,
      (List.ofFn fun i => ⁅b₀ (e (.inl i)), b₀ (e (.inr i))⁆).prod⁻¹ *
          (List.ofFn fun i => ⁅(z (e (.inl i))).1 * b₀ (e (.inl i)),
            (z (e (.inr i))).1 * b₀ (e (.inr i))⁆).prod ∈
        (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 2) ∧
      ∀ τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
          Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k),
        (∀ x, τ (S.homologyClass (b₀ x)) = Additive.ofMul (FreeGroupBasis.toPiece k (z x))) →
        S.IsJohnsonPairTensor b ω Φ τ t := by
  obtain ⟨Φ₀, hL₀, hΦ₀⟩ := b₀.exists_isLieClassEquiv k
  obtain ⟨z, hz, hτ⟩ := hb.exists_tensor_eq hI hL₀ hk hΦ₀
    (FreeLieAlgebra.tensorMap_linearLift_mem_bracketKernelB
      (FreeGroup.linMap (changeHom b₀ b)) ht)
  refine ⟨z, hz, fun τ h => ?_⟩
  have h' := IsJohnsonPairTensor.changeBasis b b₀ hL hΦ hΦ₀ (hτ τ h)
  exact FreeLieAlgebra.tensorMap_tensorMap_of_comp_eq_id _ _ linMap_changeHom_comp t ▸ h'

/-- For two homomorphisms that agree modulo the term `k ≥ 1` and on the product of the
commutators of a symplectic basis, the first bijective on the nilpotent quotients, the Johnson
homomorphism and its tensor in the coordinates of any basis exist and are unique, and the tensor
lies in the kernel of the bracket map. -/
theorem IsSymplecticBasis.exists_tensor_mem_bracketKernelB (hb : IsSymplecticBasis b₀ ω e ε)
    (hI : S.IsIntersectionForm ω) (hL : b.IsLieClassEquiv k Φ)
    {P : Type} [Group P] {f f' : FundamentalGroup S.carrier S.basepoint →* P}
    (hf : ∀ j, Function.Bijective (QuotientGroup.map _ _ f (Group.lowerCentralSeries_le_comap _ j)))
    (hw : f' (List.ofFn fun i => ⁅b₀ (e (.inl i)), b₀ (e (.inr i))⁆).prod =
      f (List.ofFn fun i => ⁅b₀ (e (.inl i)), b₀ (e (.inr i))⁆).prod)
    (hk : 1 ≤ k)
    (hΦ : ∀ z, Φ (Additive.ofMul (FreeGroupBasis.toPiece k z)) = (b.termLie k z).toAdd)
    (h : (QuotientGroup.map _ _ f (Group.lowerCentralSeries_le_comap _ k)) =
        QuotientGroup.map _ _ f' (Group.lowerCentralSeries_le_comap _ k)) :
    ∃ τ t, S.IsJohnsonPair f f' k τ ∧ S.IsJohnsonPairTensor b ω Φ τ t ∧
      t ∈ FreeLieAlgebra.bracketKernelB ℤ X (k + 1) ∧
      (∀ τ', S.IsJohnsonPair f f' k τ' → τ' = τ) ∧
      ∀ t', S.IsJohnsonPairTensor b ω Φ τ t' → t' = t := by
  classical
  let _ : Fintype X := Fintype.ofEquiv _ e
  obtain ⟨τ, hτ⟩ := exists_isJohnsonPair (hf k).1 (hf (k + 1)) h
  obtain ⟨Φ₀, hL₀, hΦ₀⟩ := b₀.exists_isLieClassEquiv k
  obtain ⟨t₀, ht₀⟩ := exists_isJohnsonPairTensor (τ := τ) b₀ hI hL₀ hb.bijective_flip
  have hD := ht₀.mem_bracketKernelB hb hk hΦ₀ (hf (k + 2)).1 hτ hw
  have ht := IsJohnsonPairTensor.changeBasis b b₀ hL hΦ hΦ₀ ht₀
  exact ⟨τ, _, hτ, ht,
    FreeLieAlgebra.tensorMap_linearLift_mem_bracketKernelB _ hD,
    fun τ' h' => IsJohnsonPair.eq (hf (k + 1)).1 h' hτ,
    fun t' h' => IsJohnsonPairTensor.eq b hb.bijective_flip.2 h' ht⟩

end Surface.OneBoundary

namespace HomologyCylinder

open Surface.OneBoundary

variable {g : ℕ} {S : Surface.OneBoundary g} {X : Type}

/-- For a cylinder in the `k`-th term, `k ≥ 1`, the Johnson homomorphism and its tensor in the
coordinates of any basis exist and are unique, and the tensor lies in the kernel of the bracket
map. -/
theorem exists_johnsonHom_mem_bracketKernelB (M : HomologyCylinder S)
    (h2 : Subsingleton ((singularChainsOver ℤ S.carrier).homology 2))
    {b b₀ : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint)}
    {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    {e : Fin g ⊕ Fin g ≃ X} {ε : ℤ} (hb : IsSymplecticBasis b₀ ω e ε)
    (hw : M.piMinus (List.ofFn fun i => ⁅b₀ (e (.inl i)), b₀ (e (.inr i))⁆).prod =
      M.piPlus (List.ofFn fun i => ⁅b₀ (e (.inl i)), b₀ (e (.inr i))⁆).prod)
    {k : ℕ} (hk : 1 ≤ k)
    {Φ : Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k) ≃+
      FreeLieAlgebra.gradedPart ℤ X (k + 1)}
    (hI : S.IsIntersectionForm ω) (hL : b.IsLieClassEquiv k Φ)
    (hΦ : ∀ z, Φ (Additive.ofMul (FreeGroupBasis.toPiece k z)) = (b.termLie k z).toAdd)
    (hM : M.InJohnsonTerm (k + 1)) :
    ∃ τ t, S.IsJohnsonPair M.piPlus M.piMinus k τ ∧ S.IsJohnsonPairTensor b ω Φ τ t ∧
      t ∈ FreeLieAlgebra.bracketKernelB ℤ X (k + 1) ∧
      (∀ τ', S.IsJohnsonPair M.piPlus M.piMinus k τ' → τ' = τ) ∧
      ∀ t', S.IsJohnsonPairTensor b ω Φ τ t' → t' = t :=
  hb.exists_tensor_mem_bracketKernelB hI hL
    (fun j => (M.bijective_piPlus_piMinus b₀.repr.symm h2 j).1)
    hw hk hΦ hM

/-- The same with the two embeddings in the opposite order. -/
theorem exists_johnsonHom_piMinus_piPlus_mem_bracketKernelB (M : HomologyCylinder S)
    (h2 : Subsingleton ((singularChainsOver ℤ S.carrier).homology 2))
    {b b₀ : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint)}
    {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    {e : Fin g ⊕ Fin g ≃ X} {ε : ℤ} (hb : IsSymplecticBasis b₀ ω e ε)
    (hw : M.piMinus (List.ofFn fun i => ⁅b₀ (e (.inl i)), b₀ (e (.inr i))⁆).prod =
      M.piPlus (List.ofFn fun i => ⁅b₀ (e (.inl i)), b₀ (e (.inr i))⁆).prod)
    {k : ℕ} (hk : 1 ≤ k)
    {Φ : Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k) ≃+
      FreeLieAlgebra.gradedPart ℤ X (k + 1)}
    (hI : S.IsIntersectionForm ω) (hL : b.IsLieClassEquiv k Φ)
    (hΦ : ∀ z, Φ (Additive.ofMul (FreeGroupBasis.toPiece k z)) = (b.termLie k z).toAdd)
    (hM : M.InJohnsonTerm (k + 1)) :
    ∃ τ t, S.IsJohnsonPair M.piMinus M.piPlus k τ ∧ S.IsJohnsonPairTensor b ω Φ τ t ∧
      t ∈ FreeLieAlgebra.bracketKernelB ℤ X (k + 1) ∧
      (∀ τ', S.IsJohnsonPair M.piMinus M.piPlus k τ' → τ' = τ) ∧
      ∀ t', S.IsJohnsonPairTensor b ω Φ τ t' → t' = t :=
  hb.exists_tensor_mem_bracketKernelB hI hL
    (fun j => (M.bijective_piPlus_piMinus b₀.repr.symm h2 j).2)
    hw.symm hk hΦ hM.symm

end HomologyCylinder

end
