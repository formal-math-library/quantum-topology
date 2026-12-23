import Canon.Published.LocalModule.Map

/-!
# Local modules along a braided equivalence

A braided equivalence `F` takes the local modules over an algebra `A` to those over `F A`.  The
functor `Published.LocalModule.map F A` is then an equivalence, and it is linear if `F` is.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Functor TensorCat MonObj Published.LocalModule
open scoped Obj

namespace FurtherTheorems.RelativeProduct

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.Braided] (A : C) [MonObj A]

instance map_faithful [F.Faithful] : (map F A).Faithful where
  map_injective h := LocalMod.hom_ext (F.map_injective (congrArg (fun f => f.1) h))

instance map_full [F.Full] [F.Faithful] : (map F A).Full where
  map_surjective {M N} g := by
    obtain ⟨g, hg⟩ : { f : F.obj M.X ⟶ F.obj N.X //
      (LaxMonoidal.μ F M.X A ≫ F.map M.act) ≫ f =
        f ▷ F.obj A ≫ LaxMonoidal.μ F N.X A ≫ F.map N.act } := g
    obtain ⟨f, rfl⟩ := F.map_surjective g
    refine ⟨⟨f, F.map_injective ?_⟩, rfl⟩
    rwa [LaxMonoidal.μ_natural_left_assoc, Category.assoc, ← F.map_comp, ← F.map_comp,
      cancel_epi] at hg

instance map_essSurj [F.Full] [F.Faithful] [F.EssSurj] : (map F A).EssSurj where
  mem_essImage N := by
    let X := F.objPreimage N.X
    let e : F.obj X ≅ N.X := F.objObjPreimageIso N.X
    obtain ⟨a, ha⟩ : ∃ a : X ⊗ A ⟶ X,
        LaxMonoidal.μ F X A ≫ F.map a = e.hom ▷ F.obj A ≫ N.act ≫ e.inv :=
      ⟨F.preimage (OplaxMonoidal.δ F X A ≫ e.hom ▷ F.obj A ≫ N.act ≫ e.inv), by simp⟩
    have h1 : X ◁ η[A] ≫ a = (ρ_ X).hom := by
      apply F.map_injective
      rw [← cancel_epi (LaxMonoidal.μ F X (𝟙_ C)), ← cancel_epi (F.obj X ◁ LaxMonoidal.ε F),
        ← LaxMonoidal.right_unitality, F.map_comp, ← LaxMonoidal.μ_natural_right_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, ha, ← obj.η_def, whisker_exchange_assoc,
        reassoc_of% N.act_one]
      simp
    have h2 : X ◁ μ[A] ≫ a = (α_ X A A).inv ≫ a ▷ A ≫ a := by
      apply F.map_injective
      rw [← cancel_epi (LaxMonoidal.μ F X (A ⊗ A)),
        ← cancel_epi (F.obj X ◁ LaxMonoidal.μ F A A), F.map_comp,
        ← LaxMonoidal.μ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ha,
        ← obj.μ_def,
        whisker_exchange_assoc, reassoc_of% N.act_mul, F.map_comp, F.map_comp,
        LaxMonoidal.associativity_inv_assoc, ← LaxMonoidal.μ_natural_left_assoc,
        ← comp_whiskerRight_assoc, ha]
      simp
    have h3 : (β_ X A).hom ≫ (β_ A X).hom ≫ a = a := by
      apply F.map_injective
      rw [← cancel_epi (LaxMonoidal.μ F X A), F.map_comp, F.map_comp, LaxBraided.braided_assoc,
        LaxBraided.braided_assoc, ha, ← BraidedCategory.braiding_naturality_right_assoc,
        ← BraidedCategory.braiding_naturality_left_assoc, reassoc_of% N.act_local]
    exact ⟨⟨X, a, h1, h2, h3⟩, ⟨LocalMod.isoMk e (by
      change (LaxMonoidal.μ F X A ≫ F.map a) ≫ e.hom = _
      rw [ha]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rfl)⟩⟩

instance map_isEquivalence [F.IsEquivalence] : (map F A).IsEquivalence where

section Linear

variable [Preadditive C] [MonoidalPreadditive C] [Preadditive D] [MonoidalPreadditive D]

instance map_additive [F.Additive] : (map F A).Additive where
  map_add := LocalMod.hom_ext F.map_add

instance map_linear (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C] [Linear k D]
    [MonoidalLinear k D] [F.Linear k] : (map F A).Linear k where
  map_smul f r := LocalMod.hom_ext (F.map_smul r f.1)

end Linear

end FurtherTheorems.RelativeProduct
