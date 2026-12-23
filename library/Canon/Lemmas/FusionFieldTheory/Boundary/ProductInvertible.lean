/-
Invertible objects of products of tensor categories.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.SplitProduct
import Canon.TensorCat.TwistedGroupCategory

/-!
# Invertible objects of products

An invertible object of a product `D ⊠ C` of finite tensor categories with simple units is simple,
so when the simple objects of `C` have scalar endomorphisms it is a pair of simple objects; if
the simple objects of `D` are invertible, so is the first of the pair. This applies when the
factors are categories of graded vector spaces or their monoidal opposites.

* `FusionFieldTheory.Boundary.exists_invertible_factor`: the factor.
* `FusionFieldTheory.Boundary.exists_inverse_of_simple_vecG`: simple graded vector spaces.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat

universe w

namespace FusionFieldTheory.Boundary

variable {k : Type w} [Field k] {C D E : FinTensorCat.{w, w, w + 1} k}

/-- An invertible object of a product is the pair of an invertible object and another one, if the
units of the factors are simple, the simple objects of the first are invertible and those of the
second have scalar endomorphisms. -/
theorem exists_invertible_factor (P : FinTensorCat.Product D C E) [Simple (𝟙_ D.carrier)]
    [Simple (𝟙_ C.carrier)]
    (hD : ∀ S : D.carrier, Simple S →
      ∃ S', Nonempty (S ⊗ S' ≅ 𝟙_ D.carrier) ∧ Nonempty (S' ⊗ S ≅ 𝟙_ D.carrier))
    (hC : ∀ S : C.carrier, Simple S → ∀ x : S ⟶ S, ∃ c : k, x = c • 𝟙 S)
    (s s' : E.carrier) (h : Nonempty (s ⊗ s' ≅ 𝟙_ E.carrier))
    (h' : Nonempty (s' ⊗ s ≅ 𝟙_ E.carrier)) :
    ∃ β β' α, Nonempty (β ⊗ β' ≅ 𝟙_ D.carrier) ∧ Nonempty (β' ⊗ β ≅ 𝟙_ D.carrier) ∧
      Nonempty (s ≅ P.functor.obj (β, α)) := by
  obtain ⟨i⟩ := h
  obtain ⟨i'⟩ := h'
  have : Simple (((Functor.curry.obj P.functor).obj (𝟙_ D.carrier)).obj (𝟙_ C.carrier)) :=
    Dualizable.simple_obj_obj_of_scalar_endomorphisms P.isDeligneTensorProduct _ _
      (hC _ inferInstance)
  have : Simple (P.functor.obj (𝟙_ D.carrier, 𝟙_ C.carrier)) := this
  have : Simple (𝟙_ E.carrier) := Simple.of_iso (Functor.Monoidal.εIso P.functor)
  have : (tensorLeft s).IsEquivalence :=
    (CategoryTheory.Equivalence.mk (tensorLeft s) (tensorLeft s')
      ((leftUnitorNatIso E.carrier).symm ≪≫ (tensoringLeft E.carrier).mapIso i'.symm ≪≫
        tensorLeftTensor _ _)
      ((tensorLeftTensor _ _).symm ≪≫ (tensoringLeft E.carrier).mapIso i ≪≫
        leftUnitorNatIso E.carrier)).isEquivalence_functor
  have : Simple (s ⊗ 𝟙_ E.carrier) := simple_obj (tensorLeft s) (𝟙_ E.carrier)
  have : Simple s := Simple.of_iso (ρ_ s).symm
  obtain ⟨β, α, hβ, -, ⟨e⟩⟩ :=
    Dualizable.exists_simple_iso_of_scalar_endomorphisms P.isDeligneTensorProduct hC s
  obtain ⟨β', h₁, h₂⟩ := hD β hβ
  exact ⟨β, β', α, h₁, h₂, ⟨e.symm⟩⟩

/-- Simple graded vector spaces are invertible. -/
theorem exists_inverse_of_simple_vecG {G : Type w} [Group G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) (S : VecG k ω) (hS : Simple S) :
    ∃ S', Nonempty (S ⊗ S' ≅ 𝟙_ (VecG k ω)) ∧ Nonempty (S' ⊗ S ≅ 𝟙_ (VecG k ω)) := by
  obtain ⟨i, hi⟩ := VecG.exists_iso_single_of_simple S
  let e : VecG.single k ω (S.deg i) ≅ S := asIso (VecG.incl S i)
  obtain ⟨l₁⟩ := VecG.nonempty_single_tensor_single_iso (k := k) (ω := ω) (S.deg i) (S.deg i)⁻¹
  obtain ⟨l₂⟩ := VecG.nonempty_single_tensor_single_iso (k := k) (ω := ω) (S.deg i)⁻¹ (S.deg i)
  obtain ⟨l⟩ := VecG.nonempty_unit_iso_single (k := k) (G := G) (ω := ω)
  exact ⟨VecG.single k ω (S.deg i)⁻¹,
    ⟨whiskerRightIso e.symm _ ≪≫ l₁ ≪≫ eqToIso (by rw [mul_inv_cancel]) ≪≫ l.symm⟩,
    ⟨whiskerLeftIso _ e.symm ≪≫ l₂ ≪≫ eqToIso (by rw [inv_mul_cancel]) ≪≫ l.symm⟩⟩

/-- The unit of graded vector spaces is simple. -/
theorem simple_unit_vecG {G : Type w} [Group G] [Finite G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) : Simple (𝟙_ (VecG.finTensorCat k ω).carrier) :=
  show Simple (𝟙_ (VecG k ω)) from
    Simple.of_iso (VecG.nonempty_unit_iso_single (k := k) (G := G) (ω := ω)).some

/-- The unit of the monoidal opposite is simple when the unit is. -/
theorem simple_unit_mop [Simple (𝟙_ C.carrier)] : Simple (𝟙_ C.mop.carrier) := by
  let _ : Preadditive C.carrierᴹᵒᵖ := mopPreadditiveStructure C.carrier
  have : (mopEquiv C.carrier).functor.IsEquivalence :=
    (mopEquiv C.carrier).isEquivalence_functor
  exact simple_obj (mopEquiv C.carrier).functor (𝟙_ C.carrier)

end FusionFieldTheory.Boundary
