/-
Trivial fusion categories and their simple objects.
-/
import Canon.Published3.FusionCategory.TrivialCategory
import Canon.TensorCat.Basic

/-!
# Trivial fusion categories and their simple objects

A semisimple monoidal category is a trivial fusion category if and only if its unit object is
simple and every simple object is isomorphic to it.

## Main results

* `Published3.IsTrivialFusion.nonempty_iso_unit`: in a trivial fusion category every simple object
  is isomorphic to the unit object.
* `Published3.IsTrivialFusion.of_simple`: the converse for semisimple categories.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

namespace Published3.IsTrivialFusion

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- In a trivial fusion category every simple object is isomorphic to the unit object. -/
theorem nonempty_iso_unit [h : IsTrivialFusion C] (X : C) [Simple X] : Nonempty (X ≅ 𝟙_ C) := by
  have := h.simple_unit
  obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := h.exists_iso X
  obtain _ | n := n
  · refine absurd ((IsZero.iff_id_eq_zero _).2 ?_) (Simple.not_isZero X)
    have hid : 𝟙 b.pt = 0 := by
      rw [← IsBilimit.total hb, Finset.univ_eq_empty, Finset.sum_empty]
    rw [← e.hom_inv_id, ← Category.id_comp e.inv, hid, zero_comp, comp_zero]
  · have hf : (b.ι 0 ≫ e.inv) ≫ e.hom ≫ b.π 0 = 𝟙 (𝟙_ C) := by simp
    have : Mono (b.ι 0 ≫ e.inv) := mono_of_mono_fac hf
    have : IsIso (b.ι 0 ≫ e.inv) := isIso_of_mono_of_nonzero fun h0 => by
      rw [h0, zero_comp] at hf
      exact id_nonzero (𝟙_ C) hf.symm
    exact ⟨(asIso (b.ι 0 ≫ e.inv)).symm⟩

/-- A semisimple monoidal category is a trivial fusion category when its unit object is simple and
every simple object is isomorphic to the unit object. -/
theorem of_simple [TensorCat.IsSemisimple C] (h : Simple (𝟙_ C))
    (h' : ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C)) : IsTrivialFusion C where
  simple_unit := h
  exists_iso X := by
    obtain ⟨n, S, b, hS, ⟨hb⟩, e⟩ := TensorCat.IsSemisimple.isSemisimpleObject X
    have φ (i : Fin n) : S i ≅ 𝟙_ C := (h' (S i) (hS i)).some
    let c : Bicone fun _ : Fin n => 𝟙_ C :=
      { pt := b.pt
        π := fun i => b.π i ≫ (φ i).hom
        ι := fun i => (φ i).inv ≫ b.ι i
        ι_π := fun i j => by
          obtain rfl | hij := eq_or_ne i j
          · simp
          · simp [hij, bicone_ι_π_ne_assoc b hij] }
    refine ⟨n, c, ⟨isBilimitOfTotal c ?_⟩, e⟩
    rw [← IsBilimit.total hb]
    exact Finset.sum_congr rfl fun i _ => by simp [c]

end Published3.IsTrivialFusion
