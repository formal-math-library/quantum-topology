/-
The electric line of the toric code in the algebra of functions on two points.
-/
import Canon.Lemmas.TensorCat.ToricRep

/-!
# The electric line in the algebra `𝟙 ⊕ e` of the toric code

The functions on two points exchanged by the charge operator are an algebra of the toric code.  The
odd functions are a copy of the electric line `e` in it, and the product of two of them is constant.
-/

open CategoryTheory Limits MonoidalCategory MonObj TensorCat TensorCat.ToricRep
open scoped TensorProduct

noncomputable section

namespace Published2.FreeModule.Toric

/-- The electric line as the odd functions on two points, as a morphism of representations. -/
def oddRep : Rep.of (scalarRep chi₁ ℂ) ⟶ Rep.of (permRep (MonoidHom.fst ℤˣ ℤˣ)) :=
  Rep.ofHom ⟨LinearMap.prod LinearMap.id (-LinearMap.id), fun g => by
    refine LinearMap.ext fun z => ?_
    rcases Int.units_eq_one_or g.1 with h | h <;>
      simp [permRep_apply, scalarRep_apply, chi₁_apply, h]⟩

theorem oddRep_apply (z : ℂ) : oddRep.hom z = (z, -z) :=
  rfl

/-- The square of the line of a sign character is the unit object, by the product of numbers. -/
def squareRep : Rep.of (scalarRep chi₁ ℂ) ⊗ Rep.of (scalarRep chi₁ ℂ) ≅
    𝟙_ (Rep.{0} ℂ (ℤˣ × ℤˣ)) :=
  Rep.mkIso (ρ := (scalarRep chi₁ ℂ).tprod (scalarRep chi₁ ℂ))
    (σ := Representation.trivial ℂ (ℤˣ × ℤˣ) ℂ) <| .mk (TensorProduct.lid ℂ ℂ) fun g => by
      refine TensorProduct.ext' fun z w => ?_
      rcases Int.units_eq_one_or g.1 with h | h <;>
        simp [scalarRep_apply, chi₁_apply, h]

theorem squareRep_hom_apply (z w : ℂ) : squareRep.hom.hom (z ⊗ₜ[ℂ] w) = z * w :=
  rfl

theorem oddRep_comp_mul :
    (oddRep ⊗ₘ oddRep) ≫ repMul (permRep (MonoidHom.fst ℤˣ ℤˣ)) _ _ (permRep_mul _) =
      squareRep.hom ≫ repOne (permRep (MonoidHom.fst ℤˣ ℤˣ)) (permRep_one _) := by
  ext : 2
  refine TensorProduct.ext' fun z w => ?_
  change (repMul (permRep (MonoidHom.fst ℤˣ ℤˣ)) _ _ (permRep_mul _)).hom
    (oddRep.hom z ⊗ₜ[ℂ] oddRep.hom w) = (repOne _ (permRep_one _)).hom (z * w)
  rw [repMul_apply, repOne_apply, oddRep_apply, oddRep_apply]
  ext <;> simp

/-- The electric line as the odd functions on two points. -/
def odd : e ⟶ chargeAlg :=
  oddRep

/-- The square of the electric line is the unit object. -/
def square : e ⊗ e ≅ 𝟙_ ToricRep :=
  squareRep

/-- The product of two odd functions on two points is constant. -/
theorem odd_comp_mul : (odd ⊗ₘ odd) ≫ μ[chargeAlg] = square.hom ≫ η[chargeAlg] :=
  oddRep_comp_mul

instance mono_oddRep : Mono oddRep :=
  (Rep.mono_iff_injective oddRep).2 fun _ _ h => congrArg Prod.fst h

instance : Mono odd :=
  mono_oddRep

/-- Tensoring with the magnetic line makes the flux operator of the algebra `𝟙 ⊕ e` equal to
`-1`. -/
theorem flux_m_tensor : flux (m ⊗ chargeAlg) = -𝟙 (m ⊗ chargeAlg) :=
  applyAsHom_eq_neg_id (Rep.of (scalarRep chi₂ ℂ) ⊗ Rep.of (permRep (MonoidHom.fst ℤˣ ℤˣ))) _
    fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul z a =>
        simp [permRep_apply, scalarRep_apply, chi₂_apply]
        exact TensorProduct.neg_tmul z a
      | add x y hx hy => rw [map_add, hx, hy, neg_add]

/-- Tensoring the algebra `𝟙 ⊕ e` with the magnetic line changes its isomorphism class. -/
theorem isEmpty_iso_m_tensor : IsEmpty (m ⊗ chargeAlg ≅ 𝟙_ ToricRep ⊗ chargeAlg) where
  false i := by
    have h := actHom_naturality (1, -1) (i.hom ≫ (λ_ chargeAlg).hom)
    rw [show actHom (1, -1) chargeAlg = 𝟙 chargeAlg from flux_permAlg _ rfl, Category.comp_id,
      show actHom (1, -1) (m ⊗ chargeAlg) = -𝟙 (m ⊗ chargeAlg) from flux_m_tensor,
      Preadditive.neg_comp, Category.id_comp] at h
    have h1 : (2 : ℂ) • (i.hom ≫ (λ_ chargeAlg).hom) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h]
      exact neg_add_cancel _
    have h2 : i.hom ≫ (λ_ chargeAlg).hom = 0 := (smul_eq_zero.1 h1).resolve_left two_ne_zero
    have h3 : 𝟙 (m ⊗ chargeAlg) = 0 := by
      rw [← i.hom_inv_id, ← (λ_ chargeAlg).hom_inv_id_assoc i.inv, reassoc_of% h2, zero_comp]
    refine braiding_m_chargeAlg_ne ?_
    rw [← Category.comp_id ((β_ m chargeAlg).hom ≫ _), h3, comp_zero]

end Published2.FreeModule.Toric
