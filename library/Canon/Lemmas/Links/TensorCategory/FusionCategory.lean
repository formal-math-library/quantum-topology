/-
The two classes of fusion categories: from the one with given abelian and rigid structures to the
one that asserts their existence.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic
import Canon.Lemmas.SemisimpleAbelian.Fusion

/-!
# Fusion categories with given structures

`CategoryTheory.IsFusionCategory k C` speaks of an abelian linear rigid monoidal category, and
`TensorCat.IsFusion k C` of a preadditive linear monoidal category, whose being abelian and rigid is
part of the assertion.

* `Published.TensorCategory.isFusion_of_isFusionCategory`: the first implies the second.
* `Published.TensorCategory.isFusionCategory_of_isFusion`: the second implies the first, for given
  abelian, bilinear and rigid structures.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace Published.TensorCategory

/-- An abelian linear rigid monoidal category that is a fusion category in the sense of
`CategoryTheory.IsFusionCategory` is one in the sense of `TensorCat.IsFusion`. -/
theorem isFusion_of_isFusionCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [h : IsFusionCategory k C] : TensorCat.IsFusion k C := by
  have : TensorCat.IsMultifusion k C := by
    obtain ⟨m, R, hR⟩ := h.exists_simple_representatives
    have := Abelian.hasFiniteBiproducts (C := C)
    exact SemisimpleAbelian.isMultifusion_of_schur k (fun X : C => Simple X)
      (fun {S T} hS hT t ht => isIso_of_hom_simple ht)
      (fun S T _ _ => h.finiteDimensional_hom S T)
      (fun X => by
        obtain ⟨n, S, hS, ⟨e⟩⟩ := h.exists_iso_biproduct_simple X
        exact ⟨n, S, biproduct.bicone S, hS, ⟨biproduct.isBilimit S⟩, ⟨e⟩⟩)
      R (fun A hA => Or.inr (hR A hA)) ⟨inferInstance⟩ inferInstance inferInstance
  have h1 := h.finrank_end_tensorUnit
  have h0 : 𝟙 (𝟙_ C) ≠ 0 := fun h0 => by
    have : Subsingleton (𝟙_ C ⟶ 𝟙_ C) :=
      ⟨fun f g => by rw [← Category.id_comp f, ← Category.id_comp g, h0, zero_comp, zero_comp]⟩
    rw [Module.finrank_zero_of_subsingleton] at h1
    exact zero_ne_one h1
  refine { this with unit_end := ⟨fun a b hab => ?_, fun f => ?_⟩ }
  · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hab
    exact smul_left_injective k h0 hab
  · obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' _ h0).1 h1 f
    exact ⟨a, (Algebra.algebraMap_eq_smul_one a).trans ha⟩

/-- An abelian linear rigid monoidal category that is a fusion category in the sense of
`TensorCat.IsFusion` is one in the sense of `CategoryTheory.IsFusionCategory`. -/
theorem isFusionCategory_of_isFusion (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [h : TensorCat.IsFusion k C] : IsFusionCategory k C where
  finiteDimensional_hom X Y := TensorCat.IsLocallyFinite.finite_hom X Y
  exists_iso_biproduct_simple X := by
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := TensorCat.exists_bicone_simple k X
    have := Abelian.hasFiniteBiproducts (C := C)
    exact ⟨n, S, hS, ⟨e ≪≫ biproduct.uniqueUpToIso S hb⟩⟩
  exists_simple_representatives := by
    obtain ⟨n, S, -, hS⟩ := h.finite_simples
    exact ⟨n, S, hS⟩
  finrank_end_tensorUnit :=
    ((LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C))) h.unit_end).finrank_eq).symm.trans
      (Module.finrank_self k)

end Published.TensorCategory
