/-
Factorizable Hopf algebras and the Müger centre of their representations.
-/
import Canon.Lemmas.Hopf.FDRepFinite
import Canon.Lemmas.StatementNotions.DGGPR.CoendOperators
import Canon.Lemmas.TensorCat.Shimizu.Consequences

/-!
# Factorizable Hopf algebras have representations with non-degenerate braiding

Let `A` be a finite-dimensional Hopf algebra over an algebraically closed field with a universal
R-matrix `R`.  Then `A` is factorizable exactly when the braiding of its finite-dimensional
representations is non-degenerate: the only representations whose double braiding with every
representation is trivial are the sums of copies of the trivial one.

* `Hopf.isFactorizable_iff_hasTrivialMugerCenter_fdRep`
-/

open CategoryTheory MonoidalCategory TensorProduct TensorCat

namespace Hopf

universe u

attribute [local instance] FDRep.rigidCategory

variable {k A : Type u} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A] {R : A ⊗[k] A}

omit [HopfAlgebra k A] [Module.Finite k A] in
/-- Two forms on the legs of a two-tensor, the second one evaluated first. -/
theorem mul'_map_eq_apply_contractSnd [Algebra k A] (f g : Module.Dual k A) (Z : A ⊗[k] A) :
    LinearMap.mul' k k (TensorProduct.map f g Z) = f (contractSnd k Z g) := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [contractSnd_apply, mul_comm]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]

/-- A non-degenerate pairing of the coend makes the R-matrix factorizable. -/
theorem isFactorizable_of_isNondegeneratePairing (hR : IsUniversalRMatrix k R) {F : FDRep k A}
    {i : ∀ L : FDRep k A, L ⊗ (ᘁL : FDRep k A) ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ (FDRep k A)}
    (hω : letI := FDRep.braidedCategory hR
      IsPairingOfCoend (𝟭 (FDRep k A)) F i ω) (h : IsNondegeneratePairing ω) :
    IsFactorizable k R := by
  obtain ⟨e, he⟩ := FDRep.exists_dualEquiv hω.1
  have : IsIso (pairingTranspose ω) := h
  have hinj : Function.Injective (contractSnd k (TensorProduct.comm k A A R * R)) := by
    rw [injective_iff_map_eq_zero, e.surjective.forall]
    intro b hb
    rw [e.map_eq_zero_iff, ← Module.forall_dual_apply_eq_zero_iff k]
    intro φ
    let a : F.V := (inv (pairingTranspose ω)).1 φ
    have ha : (pairingTranspose ω).1 a = φ :=
      LinearMap.congr_fun (congrArg Subtype.val (IsIso.inv_hom_id (pairingTranspose ω))) φ
    have h1 := LinearMap.congr_fun (congrArg Subtype.val
      (pairingTranspose_whiskerRight_comp_evaluation ω)) (a ⊗ₜ[k] b)
    have h2 : ω.1 (a ⊗ₜ[k] b) = 0 := by
      rw [FDRep.pairing_apply_eq he hω, mul'_map_eq_apply_contractSnd, hb, map_zero]
    refine Eq.trans ?_ (h1.trans h2)
    change _ = TensorProduct.lift LinearMap.id ((pairingTranspose ω).1 a ⊗ₜ[k] b)
    rw [ha]
    rfl
  exact ⟨hR, hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq).1 hinj⟩

/-- **A Hopf algebra is factorizable exactly when its representations have non-degenerate
braiding**: only the sums of copies of the trivial representation have trivial double braiding with
every representation. -/
theorem isFactorizable_iff_hasTrivialMugerCenter_fdRep [IsAlgClosed k]
    (hR : IsUniversalRMatrix k R) :
    IsFactorizable k R ↔
      letI := FDRep.braidedCategory hR
      HasTrivialMugerCenter (FDRep k A) := by
  let := FDRep.braidedCategory hR
  have := FDRep.isFiniteAbelian k A
  have : Simple (𝟙_ (FDRep k A)) := FDRep.simple_unit
  have hF := FDRep.isDualCoend_modulesCoendLeg (k := k) (A := A)
  obtain ⟨ω, hω, -⟩ := hF.existsUnique_isPairingOfCoend
  obtain ⟨e, he⟩ := FDRep.exists_dualEquiv hF
  have hω' : IsLeftCoendPairing _ FDRep.modulesCoendLeg ω := ⟨hω.1, fun X Y => by
    simpa using hω.2 X Y⟩
  rw [← isNondegeneratePairing_iff_hasTrivialMugerCenter (k := k)
    hω'.isRightCoendPairing_toRightCoendLeg]
  exact ⟨fun h => StatementNotions.DGGPR.isNondegeneratePairing_of_isFactorizable he h hω,
    isFactorizable_of_isNondegeneratePairing hR hω⟩

end Hopf
