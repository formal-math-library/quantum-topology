/-
Nilpotent coadjoint vectors and nilpotent elements of the Lie algebra.
-/
import Canon.Lemmas.ClassicalLanglands.CoadjointPolynomials
import Canon.Lemmas.LanglandsSpectral.LS.OrbitPoints
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpAnnihilator

/-!
# Nilpotent coadjoint vectors are nilpotent elements of the Lie algebra

The Lie algebra `𝔤` of a connected reductive group has a nondegenerate invariant bilinear form, and
each such form identifies the nilpotent elements of `𝔤` with the nilpotent coadjoint vectors: the
invariant polynomials on `𝔤*` become those on `𝔤`, whose common zeros are the nilpotent elements.

## Main results

* `FurtherNotions.exists_invariant_equiv_dual`: an invariant identification of `𝔤` and `𝔤*`.
* `FurtherNotions.isNilpotentCoadjoint_iff_mem_nilpotentCone`: it identifies the nilpotent elements.
-/

noncomputable section

open HopfAlgebra Module TensorProduct WithConv

universe u

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

namespace FurtherNotions

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **A connected reductive group has an invariant identification of its Lie algebra with the
dual.** -/
theorem exists_invariant_equiv_dual (hH : IsReductive k H) :
    ∃ κ : PointDerivation k H ≃ₗ[k] Dual k (PointDerivation k H),
      ∀ (g : WithConv (H →ₐ[k] k)) ξ η,
        κ (lieAdjointRepresentation k H g ξ) (lieAdjointRepresentation k H g η) = κ ξ η := by
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  have : FiniteDimensional k (PointDerivation k H) :=
    FiniteDimensional.of_injective M.lieAction.toLinearMap (FDComod.lieAction_injective hM)
  obtain ⟨X, _, _, _, φ, hφ, hmax⟩ := exists_minimal_isTorus_ker (k := k) (H := H)
  have hcent : ∀ ξ : PointDerivation k H, (∀ m : X →+ k, ⁅torusLie φ m, ξ⁆ = 0) →
      ξ ∈ LinearMap.range (torusLieHom φ) := fun ξ h =>
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero hφ hmax h
  have hinj : Function.Injective (LieModule.traceForm k (PointDerivation k H) M) :=
    (injective_iff_map_eq_zero _).2 fun ξ hξ =>
      hH.eq_zero_of_forall_traceForm hφ hM hcent (LinearMap.congr_fun hξ)
  exact ⟨.ofBijective _ ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hinj⟩, traceForm_lieAdjointRepresentation M⟩

/-- **The nilpotent coadjoint vectors are the images of the nilpotent elements of the Lie algebra**
under any invariant identification. -/
theorem isNilpotentCoadjoint_iff_mem_nilpotentCone (hH : IsReductive k H)
    (κ : PointDerivation k H ≃ₗ[k] Dual k (PointDerivation k H))
    (hκ : ∀ (g : WithConv (H →ₐ[k] k)) ξ η,
      κ (lieAdjointRepresentation k H g ξ) (lieAdjointRepresentation k H g η) = κ ξ η)
    (ξ : PointDerivation k H) :
    IsNilpotentCoadjoint ((1 : k) ⊗ₜ[k] κ ξ) ↔ ξ ∈ nilpotentCone k H := by
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  obtain ⟨X, _, _, _, φ, hφ, hmax⟩ := exists_minimal_isTorus_ker (k := k) (H := H)
  have hcent : ∀ ξ : PointDerivation k H, (∀ m : X →+ k, ⁅torusLie φ m, ξ⁆ = 0) →
      ξ ∈ LinearMap.range (torusLieHom φ) := fun ξ h =>
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero hφ hmax h
  obtain ⟨ι, _, R, -, -, ⟨F⟩⟩ := hH.exists_rootDecomposition hφ hcent
  have hcone := forall_invariant_eq_zero_iff_mem_nilpotentCone F.surjective F.isRootSpanned
  have hval : coadjointValue ((1 : k) ⊗ₜ[k] κ ξ) = κ ξ := LinearMap.ext fun η => mul_one _
  rw [isNilpotentCoadjoint_iff_points]
  refine ⟨fun h => ?_, fun h n hn f hf hinv => ?_⟩
  · have : FiniteDimensional k (PointDerivation k H) :=
      FiniteDimensional.of_injective M.lieAction.toLinearMap (FDComod.lieAction_injective hM)
    let B := LieModule.traceForm k (PointDerivation k H) M
    have hB : B.Nondegenerate :=
      (LieModule.traceForm_isSymm k _ M).isRefl.nondegenerate_iff_separatingLeft.2 fun ξ h =>
        hH.eq_zero_of_forall_traceForm hφ hM hcent h
    let T := κ.trans (B.toDual hB).symm
    have hT : ∀ y, B (T y) = κ y := fun y => (B.toDual hB).apply_symm_apply (κ y)
    have hTg : ∀ g y, T (lieAdjointRepresentation k H g y) =
        lieAdjointRepresentation k H g (T y) := fun g y => by
      refine (B.toDual hB).injective (LinearMap.ext fun η => ?_)
      change B (T _) η = B _ η
      rw [← Representation.self_inv_apply (lieAdjointRepresentation k H) g η, hT, hκ, ← hT]
      exact (traceForm_lieAdjointRepresentation M g _ _).symm
    refine (hcone ξ).1 fun d hd G hG hGinv => ?_
    have hξ : T ξ ∈ nilpotentCone k H :=
      LanglandsSpectral.mem_nilpotentCone_of_forall_lift_eq_zero hB F fun n hn f hf hinv => by
        have h0 := h n hn f hf hinv
        rwa [hval, ← hT] at h0
    have hGT := comp_mem_polynomialFunctions hG.1 T.symm.toLinearMap
    have h0 := (hcone (T ξ)).2 hξ d hd (fun y => G (T.symm y))
      ⟨hGT, fun c y => by simp only [map_smul, hG.2]⟩
      ⟨hGT, fun g y => by
        have h1 := hGinv.2 g (T.symm y)
        rwa [← T.symm_apply_apply (lieAdjointRepresentation k H g (T.symm y)), hTg,
          T.apply_symm_apply] at h1⟩
    rwa [T.symm_apply_apply] at h0
  · rw [hval]
    have hG : (fun y => SymmetricAlgebra.lift (κ y) f) ∈
        polynomialFunctions k (PointDerivation k H) :=
      SymmetricAlgebra.lift_mem_polynomialFunctions κ.toLinearMap f
    refine (hcone ξ).2 h n hn (fun y => SymmetricAlgebra.lift (κ y) f) ⟨hG, fun c y => ?_⟩
      ⟨hG, fun g y => ?_⟩
    · simp only [map_smul, SymmetricAlgebra.lift_smul_of_mem_range_ι_pow c _ hf, smul_eq_mul]
    · have hcomp : SymmetricAlgebra.lift (κ (lieAdjointRepresentation k H g y)) =
          (SymmetricAlgebra.lift (κ y)).comp (adjointOnPolynomials g⁻¹) :=
        SymmetricAlgebra.algHom_ext (LinearMap.ext fun v => by
          change SymmetricAlgebra.lift _ (SymmetricAlgebra.ι k _ v) =
            SymmetricAlgebra.lift _ (SymmetricAlgebra.lift _ (SymmetricAlgebra.ι k _ v))
          simp only [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
          rw [← hκ g y (lieAdjointRepresentation k H g⁻¹ v), Representation.self_inv_apply])
      simp only [hcomp, AlgHom.comp_apply, hinv]

end FurtherNotions

end
