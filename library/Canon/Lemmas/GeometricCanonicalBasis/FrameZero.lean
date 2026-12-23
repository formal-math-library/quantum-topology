import Canon.Lemmas.GeometricCanonicalBasis.EmptyFlag
import Canon.Lemmas.GeometricCanonicalBasis.MonomialSpan
import Canon.Lemmas.GeometricCanonicalBasis.PointStout

/-!
# Frames for the dimension vector zero

For the dimension vector zero a frame consists of the constant sheaf on a point, so it is stout.
-/

universe u

open CategoryTheory AlgebraicGeometry QuantumGroup LusztigAlgebraB

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]
  {C : CartanDatum I}

/-- The only member of the canonical basis of weight zero is `1`. -/
theorem canonicalMember_zero_eq_one (b : CanonicalMember C 0) : b.1 = 1 :=
  eq_one_of_mem_globalBasis_of_mem_weightSpace_zero
    (FurtherTheorems.CanonicalBasis.mem_globalBasis ⟨b.1, b.2.1⟩)
    ((show Finsupp.equivFunOnFinite.symm (0 : I → ℕ) = 0 by ext; rfl) ▸ b.2.2)

/-- The complex `L_ν` of the empty sequence `ν` is the constant sheaf. -/
theorem nonempty_flagComplex_zero_iso (ν : Fin 0 → I × ℕ) :
    Nonempty (flagComplex out inn k ℓ 0 ν ≅ AdicComplex.constant ℓ _) := by
  have : IsEmpty (Σ h : Ω, Fin ((0 : I → ℕ) (inn h)) × Fin ((0 : I → ℕ) (out h))) :=
    ⟨fun x ↦ x.2.1.elim0⟩
  have h₂ := isIso_flagMap_zero out inn k (flagType ν)
  have h₃ : topologicalKrullDim (flagScheme out inn k 0 (flagType ν)) = 0 := by
    rw [IsHomeomorph.topologicalKrullDim_eq _ (flagMap out inn k 0
      (flagType ν) ≫ repSpace out inn k 0 ↘ Spec (.of k)).homeomorph.isHomeomorph]
    exact (topologicalKrullDim_zero_of_discreteTopology (Spec (.of k))).antisymm
      topologicalKrullDim_nonneg
  unfold flagComplex
  rw [h₃]
  exact ⟨(shiftFunctorZero _ ℤ).app _ ≪≫ AdicComplex.pushforwardConstantIso _⟩

/-- The members of a frame of weight zero are stout. -/
theorem IsFrame.isStout_of_zero [IsAlgClosed k]
    {M : CanonicalMember C 0 → AdicComplex ℓ (repSpace out inn k 0)} (hM : IsFrame C M)
    (b : CanonicalMember C 0) : (M b).IsStout := by
  have : IsEmpty (Σ h : Ω, Fin ((0 : I → ℕ) (inn h)) × Fin ((0 : I → ℕ) (out h))) :=
    ⟨fun x ↦ x.2.1.elim0⟩
  have h : HasClass (fun b : CanonicalMember C 0 => b.1) M _ 1 :=
    hM.exists_iso (fun r : Fin 0 => r.elim0) (by simp)
  rw [← canonicalMember_zero_eq_one b] at h
  obtain ⟨e⟩ := h.nonempty_iso linearIndependent_canonicalMember
  obtain ⟨e'⟩ := nonempty_flagComplex_zero_iso (k := k) (ℓ := ℓ) (out := out) (inn := inn)
    fun r : Fin 0 => r.elim0
  let f := repSpace out inn k 0 ↘ Spec (.of k)
  exact isStout_of_iso (AdicComplex.pushforwardConstantIso (inv f) ≪≫ e'.symm ≪≫ e)
    (isStout_pushforward (inv f) isStout_constant)

end ComparisonTheorems.GeometricCanonicalBasis
