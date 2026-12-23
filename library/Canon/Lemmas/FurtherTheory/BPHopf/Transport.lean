/-
BP Hopf algebras with prescribed structure morphisms, and transport along isomorphisms.
-/
import Canon.Lemmas.CategoryTheory.BPHopf.Transfer
import Canon.Lemmas.HandleCalculus.BPHopf.Cocommutative

/-!
# Transport of a BP Hopf algebra along an isomorphism

An isomorphism carries the structure morphisms of a BP Hopf algebra to those of another.  Along the
antipode the product and the coproduct are composed with crossings, along the ribbon morphism the
unit becomes its image.

## Main definitions

* `FurtherTheory.BP.ofMaps`: the BP Hopf algebra with given structure morphisms.

## Main results

* `FurtherTheory.BP.exists_transport`: transport along an isomorphism.
* `FurtherTheory.BP.exists_turned`, `FurtherTheory.BP.exists_turned_inv`: along the antipode and its
  inverse.
* `FurtherTheory.BP.exists_framed`: along the ribbon morphism.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace FurtherTheory.BP

open BPHopfObj HandleCalculus HandleCalculus.BP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

/-- A Hopf object with given structure morphisms, which are known to be those of a Hopf object. -/
@[instance_reducible]
def hopfOfMaps (mul : X ⊗ X ⟶ X) (one : 𝟙_ C ⟶ X) (comul : X ⟶ X ⊗ X) (counit : X ⟶ 𝟙_ C)
    (antipode : X ⟶ X) (h : ∃ K : HopfObj X, K.mul = mul ∧ K.one = one ∧ K.comul = comul ∧
      K.counit = counit ∧ K.antipode = antipode) : HopfObj X where
  mul := mul
  one := one
  comul := comul
  counit := counit
  antipode := antipode
  one_mul := by
    obtain ⟨K, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact K.one_mul
  mul_one := by
    obtain ⟨K, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact K.mul_one
  mul_assoc := by
    obtain ⟨K, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact K.mul_assoc
  counit_comul := by
    obtain ⟨K, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact K.counit_comul
  comul_counit := by
    obtain ⟨K, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact K.comul_counit
  comul_assoc := by
    obtain ⟨K, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact K.comul_assoc
  mul_comul := by
    obtain ⟨K, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact K.mul_comul
  one_comul := by
    obtain ⟨K, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact K.one_comul
  mul_counit := by
    obtain ⟨K, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact K.mul_counit
  one_counit := by
    obtain ⟨K, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact K.one_counit
  antipode_left := by
    obtain ⟨K, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact K.antipode_left
  antipode_right := by
    obtain ⟨K, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact K.antipode_right

/-- A BP Hopf algebra with given structure morphisms, which are known to be those of a BP Hopf
algebra. -/
def ofMaps (mul : X ⊗ X ⟶ X) (one : 𝟙_ C ⟶ X) (comul : X ⟶ X ⊗ X) (counit : X ⟶ 𝟙_ C)
    (antipode antipodeInv : X ⟶ X) (integral : X ⟶ 𝟙_ C) (cointegral : 𝟙_ C ⟶ X) (ribbon : X ≅ X)
    (copairing : 𝟙_ C ⟶ X ⊗ X)
    (h : ∃ K : BPHopfObj X, K.hopf.mul = mul ∧ K.hopf.one = one ∧ K.hopf.comul = comul ∧
      K.hopf.counit = counit ∧ K.hopf.antipode = antipode ∧ K.antipodeInv = antipodeInv ∧
      K.integral = integral ∧ K.cointegral = cointegral ∧ K.ribbon = ribbon ∧
      K.copairing = copairing) : BPHopfObj X where
  hopf := hopfOfMaps mul one comul counit antipode (by
    obtain ⟨K, h₁, h₂, h₃, h₄, h₅, -⟩ := h
    exact ⟨K.hopf, h₁, h₂, h₃, h₄, h₅⟩)
  antipodeInv := antipodeInv
  integral := integral
  cointegral := cointegral
  ribbon := ribbon
  copairing := copairing
  antipode_antipodeInv := by
    obtain ⟨K, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact K.antipode_antipodeInv
  antipodeInv_antipode := by
    obtain ⟨K, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact K.antipodeInv_antipode
  comul_integral := by
    obtain ⟨K, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact K.comul_integral
  cointegral_mul := by
    obtain ⟨K, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact K.cointegral_mul
  cointegral_integral := by
    obtain ⟨K, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact K.cointegral_integral
  cointegral_antipode := by
    obtain ⟨K, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact K.cointegral_antipode
  antipode_integral := by
    obtain ⟨K, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact K.antipode_integral
  ribbon_antipode := by
    obtain ⟨K, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact K.ribbon_antipode
  ribbon_counit := by
    obtain ⟨K, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact K.ribbon_counit
  ribbon_mul := by
    obtain ⟨K, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact K.ribbon_mul
  copairing_eq := by
    obtain ⟨K, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact K.copairing_eq
  copairing_comul := by
    obtain ⟨K, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact K.copairing_comul
  ribbonInv_comul := by
    obtain ⟨K, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact K.ribbonInv_comul
  braiding_eq := by
    obtain ⟨K, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact K.braiding_eq

/-- An isomorphism carries a BP Hopf algebra to one. -/
theorem exists_transport {Y : C} (H : BPHopfObj X) (e : X ≅ Y) :
    letI := H.hopf
    ∃ K : BPHopfObj Y, K.hopf.mul = (e.inv ⊗ₘ e.inv) ≫ μ[X] ≫ e.hom ∧
      K.hopf.one = η[X] ≫ e.hom ∧ K.hopf.comul = e.inv ≫ Δ[X] ≫ (e.hom ⊗ₘ e.hom) ∧
      K.hopf.counit = e.inv ≫ ε[X] ∧ K.hopf.antipode = e.inv ≫ 𝒮[X] ≫ e.hom ∧
      K.antipodeInv = e.inv ≫ H.antipodeInv ≫ e.hom ∧ K.integral = e.inv ≫ H.integral ∧
      K.cointegral = H.cointegral ≫ e.hom ∧ K.ribbon = e.symm ≪≫ H.ribbon ≪≫ e ∧
      K.copairing = H.copairing ≫ (e.hom ⊗ₘ e.hom) := by
  let := H.hopf
  obtain ⟨K, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := Transfer.exists_image (𝟭 C) H e
  simp [Transfer.tr, Transfer.tensorIso', Transfer.unitIso] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  refine ⟨K, h₁, h₂, h₃, h₄, h₅, ?_, h₇, h₈, Iso.ext h₆, h₉⟩
  have h : (e.inv ≫ H.antipodeInv ≫ e.hom) ≫ K.hopf.antipode = 𝟙 Y := by
    rw [h₅]
    simp [reassoc_of% H.antipodeInv_antipode]
  rw [← Category.id_comp K.antipodeInv, ← h, Category.assoc, K.antipode_antipodeInv,
    Category.comp_id]

/-- The antipode carries a BP Hopf algebra to one with the product after the crossing and the
coproduct before the inverse crossing. -/
theorem exists_turned (H : BPHopfObj X) :
    letI := H.hopf
    ∃ K : BPHopfObj X, K.hopf.mul = (β_ X X).hom ≫ μ[X] ∧ K.hopf.one = η[X] ∧
      K.hopf.comul = Δ[X] ≫ (β_ X X).inv ∧ K.hopf.counit = ε[X] ∧ K.hopf.antipode = 𝒮[X] ∧
      K.antipodeInv = H.antipodeInv ∧ K.integral = H.integral ∧ K.cointegral = H.cointegral ∧
      K.ribbon = H.ribbon ∧ K.copairing = H.copairing ≫ (β_ X X).inv := by
  let := H.hopf
  obtain ⟨K, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ :=
    exists_transport H ⟨𝒮[X], H.antipodeInv, H.antipode_antipodeInv, H.antipodeInv_antipode⟩
  refine ⟨K, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h₁, HopfObj.mul_antipode, tensorHom_comp_tensorHom_assoc, H.antipodeInv_antipode]
    simp
  · rw [h₂, HopfObj.one_antipode]
  · rw [h₃, Iso.eq_comp_inv, Category.assoc, Category.assoc, BraidedCategory.braiding_naturality,
      ← HopfObj.antipode_comul, reassoc_of% H.antipodeInv_antipode]
  · exact h₄.trans (integrals H).antiInv_counit
  · rw [h₅, reassoc_of% H.antipodeInv_antipode]
  · rw [h₆, H.antipodeInv_antipode, Category.comp_id]
  · exact h₇.trans (integrals H).antiInv_lam
  · exact h₈.trans H.cointegral_antipode
  · rw [h₉]
    ext
    simp [H.ribbon_antipode, reassoc_of% H.antipodeInv_antipode]
  · rw [h₁₀, Iso.eq_comp_inv, Category.assoc, copairing_reversal]

/-- The inverse antipode carries a BP Hopf algebra to one with the product after the inverse
crossing and the coproduct before the crossing. -/
theorem exists_turned_inv (H : BPHopfObj X) :
    letI := H.hopf
    ∃ K : BPHopfObj X, K.hopf.mul = (β_ X X).inv ≫ μ[X] ∧ K.hopf.one = η[X] ∧
      K.hopf.comul = Δ[X] ≫ (β_ X X).hom ∧ K.hopf.counit = ε[X] ∧ K.hopf.antipode = 𝒮[X] ∧
      K.antipodeInv = H.antipodeInv ∧ K.integral = H.integral ∧ K.cointegral = H.cointegral ∧
      K.ribbon = H.ribbon ∧ K.copairing = H.copairing ≫ (β_ X X).hom := by
  let := H.hopf
  obtain ⟨K, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ :=
    exists_transport H ⟨H.antipodeInv, 𝒮[X], H.antipodeInv_antipode, H.antipode_antipodeInv⟩
  have hm : μ[X] ≫ H.antipodeInv = (β_ X X).inv ≫ (H.antipodeInv ⊗ₘ H.antipodeInv) ≫ μ[X] :=
    (integrals H).mul_antiInv
  have hw := congrArg (· ≫ (H.antipodeInv ⊗ₘ H.antipodeInv)) (copairing_reversal H)
  refine ⟨K, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h₁, hm, BraidedCategory.braiding_inv_naturality_assoc, tensorHom_comp_tensorHom_assoc,
      H.antipode_antipodeInv]
    simp
  · exact h₂.trans (integrals H).one_antiInv
  · rw [h₃, reassoc_of% (HopfObj.antipode_comul X), tensorHom_comp_tensorHom,
      H.antipode_antipodeInv]
    simp
  · exact h₄.trans (HopfObj.antipode_counit X)
  · rw [h₅, H.antipode_antipodeInv, Category.comp_id]
  · rw [h₆, reassoc_of% H.antipode_antipodeInv]
  · exact h₇.trans H.antipode_integral
  · rw [h₈]
    nth_rewrite 1 [← H.cointegral_antipode]
    rw [Category.assoc, H.antipode_antipodeInv, Category.comp_id]
  · rw [h₉]
    ext
    simp [← reassoc_of% H.ribbon_antipode, H.antipode_antipodeInv]
  · rw [h₁₀, ← hw, Category.assoc, Category.assoc, ← BraidedCategory.braiding_naturality,
      tensorHom_comp_tensorHom_assoc, H.antipode_antipodeInv]
    simp

/-- The ribbon morphism carries a BP Hopf algebra to one with its image of the unit as unit. -/
theorem exists_framed (H : BPHopfObj X) :
    letI := H.hopf
    ∃ K : BPHopfObj X, K.hopf.mul = μ[X] ≫ H.ribbon.inv ∧ K.hopf.one = η[X] ≫ H.ribbon.hom ∧
      K.hopf.comul = H.ribbon.inv ≫ Δ[X] ≫ (H.ribbon.hom ⊗ₘ H.ribbon.hom) ∧
      K.hopf.counit = ε[X] ∧ K.hopf.antipode = 𝒮[X] ∧ K.antipodeInv = H.antipodeInv ∧
      K.integral = H.ribbon.inv ≫ H.integral ∧ K.cointegral = H.cointegral ≫ H.ribbon.hom ∧
      K.ribbon = H.ribbon ∧ K.copairing = H.copairing ≫ (H.ribbon.hom ⊗ₘ H.ribbon.hom) := by
  let := H.hopf
  obtain ⟨K, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := exists_transport H H.ribbon
  have hi : H.ribbon.inv ≫ H.antipodeInv = H.antipodeInv ≫ H.ribbon.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, ← Category.comp_id (_ ≫ H.ribbon.hom),
      ← H.antipode_antipodeInv, Category.assoc, reassoc_of% H.ribbon_antipode,
      reassoc_of% H.antipodeInv_antipode]
  refine ⟨K, ?_, h₂, h₃, ?_, ?_, ?_, h₇, h₈, ?_, h₁₀⟩
  · rw [h₁, ← mul_ribbon' H, tensorHom_def, Category.assoc, whiskerLeft_inv_hom_assoc,
      ribbonInv_mul]
  · rw [h₄, Iso.inv_comp_eq, H.ribbon_counit]
  · rw [h₅, Iso.inv_comp_eq, H.ribbon_antipode]
  · rw [h₆, reassoc_of% hi, Iso.inv_hom_id, Category.comp_id]
  · rw [h₉]
    ext
    simp

end FurtherTheory.BP
