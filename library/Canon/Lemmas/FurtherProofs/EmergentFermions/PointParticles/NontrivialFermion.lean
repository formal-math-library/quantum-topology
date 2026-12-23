import Canon.Lemmas.HigherFusion.FusionTwo.UnitBraidedFusion

/-!
# A fermion of the unit is not the identity

The identity passes itself without a sign. So an endomorphism of the unit of a linear monoidal
bicategory that passes itself with the sign `-1` is not isomorphic to the identity.

## Main result

* `FurtherProofs.EmergentFermions.isEmpty_iso_of_endSwap`
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.EmergentFermions

open MonoidalCategory in
/-- An object that braids with itself by the sign `-1` is not the unit. -/
theorem isEmpty_iso_of_braiding {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [BraidedCategory C] (h : 𝟙 (𝟙_ C) ≠ -𝟙 (𝟙_ C)) {X : C} (hX : (β_ X X).hom = -𝟙 (X ⊗ X)) :
    IsEmpty (X ≅ 𝟙_ C) := by
  refine ⟨fun φ => h ?_⟩
  have h₁ := BraidedCategory.braiding_naturality φ.hom φ.hom
  rw [hX, braiding_tensorUnit_left, Preadditive.neg_comp, Category.id_comp] at h₁
  rw [← cancel_epi ((φ.hom ⊗ₘ φ.hom) ≫ (λ_ (𝟙_ C)).hom)]
  have h₂ := congrArg (· ≫ (λ_ (𝟙_ C)).hom) h₁
  simpa [MonoidalCategory.unitors_equal] using h₂

variable (k : Type w₀) [Field k] [CharZero k] {D : Type u} [Bicategory.{w, v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] {MD : MonoidalBicategory D}

include k

/-- **A fermion of the unit is not the identity.** -/
theorem isEmpty_iso_of_endSwap [Simple (𝟙 MD.tensorUnit.unit)]
    {s : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit}
    (hs : ∀ θ, (MD.tensorUnit.endSwap θ s s).hom = -𝟙 (s ≫ s)) : IsEmpty (s ≅ 𝟙 _) := by
  obtain ⟨θ⟩ := nonempty_unitorsIso MD
  let _ := UnitBraiding.endSwapBraided MD.tensorUnit θ
  let _ : Preadditive (EndMonoidal MD.tensorUnit.unit) :=
    inferInstanceAs (Preadditive (MD.tensorUnit.unit ⟶ MD.tensorUnit.unit))
  refine isEmpty_iso_of_braiding (C := EndMonoidal MD.tensorUnit.unit) (fun h => ?_) (hs θ)
  have h₁ : (2 : k) • 𝟙 (𝟙 MD.tensorUnit.unit) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 h
  exact id_nonzero (𝟙 MD.tensorUnit.unit) ((smul_eq_zero.1 h₁).resolve_left two_ne_zero)

end FurtherProofs.EmergentFermions
