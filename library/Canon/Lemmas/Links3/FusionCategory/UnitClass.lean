import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SimpleClassDual

/-!
# The product of the unit class with itself

In a fusion category the only class of simple objects that occurs in the product of the class of the
unit object with itself is the class of the unit object.
-/

universe w v u

namespace Published3

open CategoryTheory MonoidalCategory TensorCat

/-- The only class that occurs in the product of the class of the unit object with itself is the
class of the unit object. -/
theorem eq_unit_of_fusionCoeff_ne_zero (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] (a b c : SimpleClass C)
    (ha : a ∈ ({SimpleClass.unit k C} : Set (SimpleClass C)))
    (hb : b ∈ ({SimpleClass.unit k C} : Set (SimpleClass C)))
    (h : fusionCoeff k a.out b.out c.out ≠ 0) : c ∈ ({SimpleClass.unit k C} : Set _) := by
  let := IsLocallyFinite.toAbelian k C
  have := IsFusion.simple_unit k C
  obtain rfl := Set.mem_singleton_iff.1 ha
  obtain rfl := Set.mem_singleton_iff.1 hb
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  have := IsLocallyFinite.finite_hom (k := k) c.out
    ((SimpleClass.unit k C).out ⊗ (SimpleClass.unit k C).out)
  obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (Nat.pos_of_ne_zero h)
  have hf' : f ≫ ((e ⊗ᵢ e) ≪≫ λ_ (𝟙_ C)).hom ≠ 0 := by
    rwa [Ne, Preadditive.IsIso.comp_right_eq_zero]
  have := isIso_of_hom_simple hf'
  have h1 := (SimpleClass.mk_eq_mk_iff c.out (𝟙_ C)).2 ⟨asIso (f ≫ ((e ⊗ᵢ e) ≪≫ λ_ (𝟙_ C)).hom)⟩
  rwa [SimpleClass.mk_out] at h1

end Published3
