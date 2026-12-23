import Canon.FurtherTheorems.GoldmanTuraev.Expansions

/-!
# Values of the exponential expansion and of its composites

A homomorphism from the fundamental group of a planar surface is determined by its values on a
standard system of loops.

* `FurtherTheorems.GoldmanTuraev.hom_ext`: this fact.
* `FurtherTheorems.GoldmanTuraev.exponentialExpansion_apply`: the values `e^{xᵢ}` of `θ^exp`.
* `FurtherTheorems.GoldmanTuraev.tangentialExpansion_apply`: the values `F⁻¹(e^{xᵢ})` of `θ_F`.
-/

namespace FurtherTheorems.GoldmanTuraev

open KV GradedCompletion _root_.GoldmanTuraev

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}

/-- Two homomorphisms from the fundamental group that agree on a standard system are equal. -/
theorem hom_ext {M : Type*} [Monoid M] (hγ : P.IsStandardSystem γ) {θ θ' : P.Pi →* M}
    (h : ∀ i, θ (γ i) = θ' (γ i)) : θ = θ' := by
  have e : θ.comp (FreeGroup.lift γ) = θ'.comp (FreeGroup.lift γ) :=
    FreeGroup.ext_hom _ _ fun i => by simpa using h i
  refine MonoidHom.ext fun α => ?_
  obtain ⟨w, rfl⟩ := hγ.1.2 α
  exact DFunLike.congr_fun e w

/-- The exponential expansion sends the loop `γᵢ` to `e^{xᵢ}`. -/
theorem exponentialExpansion_apply (hγ : P.IsStandardSystem γ) (i : Fin n) :
    exponentialExpansion K hγ (γ i) = exp (Ass.gen i) := by
  have h : (MulEquiv.ofBijective (FreeGroup.lift γ) hγ.1).symm (γ i) = FreeGroup.of i := by
    rw [MulEquiv.symm_apply_eq, MulEquiv.ofBijective_apply, FreeGroup.lift_apply_of]
  rw [exponentialExpansion, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, h,
    thetaExp_of]

/-- The expansion of `F = exp u` sends the loop `γᵢ` to `F⁻¹(e^{xᵢ})`. -/
theorem tangentialExpansion_apply (hγ : P.IsStandardSystem γ) (u : ↥(tangentialDerivations K n))
    (i : Fin n) : tangentialExpansion hγ u (γ i) = tanExp (-u.1) (exp (Ass.gen i)) := by
  rw [← exponentialExpansion_apply hγ]
  rfl

end FurtherTheorems.GoldmanTuraev
