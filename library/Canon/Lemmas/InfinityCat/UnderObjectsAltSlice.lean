import Canon.Lemmas.InfinityCat.UnderObjects

/-!
# The objects under a vertex as a slice

## Main results

* `InfinityCat.underObjects.exists_iso_altSlice`: the objects of `C` under a vertex are the slice
  under it, over `C`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}}

/-- The objects under a vertex are the slice under it. -/
theorem underObjects.exists_iso_altSlice (c : C _⦋0⦌) :
    ∃ e : underObjects (𝟙 C) c ≅ altSlice (SSet.const c : Δ[0] ⟶ C),
      e.hom ≫ altSlice.forget _ = underObjects.base (𝟙 C) c := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const c
  let U := underObjects (𝟙 C) c
  have hf₀ : ι₀ ≫ (snd Δ[0] U) ▷ Δ[1] ≫ underObjects.homotopy (𝟙 _) = fst _ _ ≫ p := by
    rw [ι₀_comp_assoc, (underObjects.homotopy_ends _).1, comp_const, comp_const]
  have hf₁ : ι₁ ≫ (snd Δ[0] U) ▷ Δ[1] ≫ underObjects.homotopy (𝟙 _) =
      snd _ _ ≫ underObjects.base (𝟙 C) c := by
    rw [ι₁_comp_assoc, (underObjects.homotopy_ends _).2, Category.id_comp, Category.comp_id]
  let f : U ⟶ altSlice p := altSlice.lift _ _ hf₀ hf₁
  obtain ⟨G, v, h₀, h₁, hid⟩ := altSlice.exists_lift_eq (𝟙 (altSlice p))
  let r : ∀ Z : SSet.{u}, Z ⟶ Δ[0] ⊗ Z := fun Z => lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  let g : altSlice p ⟶ U :=
    underObjects.mk v (r _ ▷ Δ[1] ≫ G) (by rw [ι₀_comp_assoc, h₀, comp_const, comp_const])
      (by rw [ι₁_comp_assoc, h₁, lift_snd_assoc, Category.id_comp, Category.comp_id])
  have e := congrArg (f ≫ ·) hid
  simp only [altSlice.comp_lift, Category.comp_id] at e
  obtain ⟨eG, ev⟩ := altSlice.eq_of_lift_eq e
  have hfg : f ≫ g = 𝟙 _ := by
    refine underObjects.hom_ext (by rw [Category.assoc, underObjects.mk_base, ev, Category.id_comp]) ?_
    rw [underObjects.homotopy_comp, underObjects.homotopy_mk, ← comp_whiskerRight_assoc,
      show f ≫ r _ = r _ ≫ Δ[0] ◁ f from
        CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [r]),
      comp_whiskerRight_assoc, eG, ← comp_whiskerRight_assoc, lift_snd, id_whiskerRight,
      Category.id_comp]
  have hgf : g ≫ f = 𝟙 _ := by
    rw [← hid, altSlice.comp_lift]
    congr 1
    · rw [← comp_whiskerRight_assoc, whiskerLeft_snd, comp_whiskerRight_assoc,
        ← underObjects.homotopy_comp, Category.comp_id, underObjects.homotopy_mk,
        ← comp_whiskerRight_assoc]
      convert Category.id_comp G
      rw [← id_whiskerRight]
      congr 1
      exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [r])
    · exact underObjects.mk_base _ _ _ _
  exact ⟨⟨f, g, hfg, hgf⟩, altSlice.lift_forget' _ _ hf₀ hf₁⟩

end InfinityCat

end
