import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Canon.Lemmas.InfinityCat.LocalizationProducts
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Natural equivalences between functors of two variables on localisations

Let `DA` and `DK` be localisations of categories `A` and `K`, and let functors `L`, `R` and
tensor products `TA`, `TK` on them be given by functors of the categories.  The composites
`(L ⊗ 1) ≫ TK ≫ R` and `(1 ⊗ R) ≫ TA` are naturally equivalent as soon as the corresponding
composites of ordinary functors become naturally equivalent after localisation.

## Main definitions and results

* `InfinityCat.nerveProdMap`: the map from a product of nerves to the nerve of the product.
* `InfinityCat.areNaturallyEquivalent_tensor_exchange`: the criterion.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

variable {A A' B B' K Z : Type u} [Category.{v} A] [Category.{v} A'] [Category.{v} B]
  [Category.{v} B'] [Category.{v} K] [Category.{v} Z]

/-- The map from the product of two nerves to the nerve of the product. -/
def nerveProdMap (A B : Type u) [Category.{v} A] [Category.{v} B] :
    nerve A ⊗ nerve B ⟶ nerve (A × B) where
  app _ := ↾fun x => x.1.prod' x.2
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The map from the product of nerves is natural. -/
theorem nerveProdMap_natural (F : A ⥤ A') (G : B ⥤ B') :
    (nerveMap F ⊗ₘ nerveMap G) ≫ nerveProdMap A' B' =
      nerveProdMap A B ≫ nerveMap (F.prod G) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- Tensor products of naturally equivalent maps are naturally equivalent. -/
theorem AreNaturallyEquivalent.tensorHom {X X' Y Y' : SSet.{u}} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'}
    (h : AreNaturallyEquivalent f f') (h' : AreNaturallyEquivalent g g') :
    AreNaturallyEquivalent (f ⊗ₘ g) (f' ⊗ₘ g') := by
  have e := (h.comp_left (fst X Y)).prod_lift (h'.comp_left (snd X Y))
  rwa [lift_fst_comp_snd_comp, lift_fst_comp_snd_comp] at e

variable {DA DK : SSet.{max u v}} [Quasicategory DA] [Quasicategory DK]
  {locA : nerve A ⟶ DA} {locK : nerve K ⟶ DK} {L : DA ⟶ DK} {R : DK ⟶ DA}
  {TA : DA ⊗ DA ⟶ DA} {TK : DK ⊗ DK ⟶ DK}

/-- **The criterion for an exchange of tensor products.** -/
theorem areNaturallyEquivalent_tensor_exchange
    {S : (nerve A) _⦋1⦌ → Prop} {T : (nerve B) _⦋1⦌ → Prop}
    (hlocA : IsLocalizationAt S locA) (t : B ⥤ K) (s : Z ⥤ A)
    (hiB : IsLocalizationAt T (nerveMap t ≫ locK))
    (P : A ⥤ K) (hL : AreNaturallyEquivalent (locA ≫ L) (nerveMap P ≫ locK))
    (oK : K ⥤ B) (hK : AreNaturallyEquivalent locK (nerveMap oK ≫ nerveMap t ≫ locK))
    (oA : A ⥤ Z) (hA : AreNaturallyEquivalent locA (nerveMap oA ≫ nerveMap s ≫ locA))
    (G : B ⥤ Z)
    (hR : AreNaturallyEquivalent ((nerveMap t ≫ locK) ≫ R) (nerveMap G ≫ nerveMap s ≫ locA))
    (tA : A × A ⥤ A) (hTA : AreNaturallyEquivalent ((locA ⊗ₘ locA) ≫ TA)
      (nerveProdMap A A ≫ nerveMap tA ≫ locA))
    (tK : K × K ⥤ K) (hTK : AreNaturallyEquivalent ((locK ⊗ₘ locK) ≫ TK)
      (nerveProdMap K K ≫ nerveMap tK ≫ locK))
    (h : AreNaturallyEquivalent
      (nerveMap (P.prod t ⋙ tK ⋙ oK ⋙ G) ≫ nerveMap s ≫ locA)
      (nerveMap ((𝟭 A).prod (G ⋙ s) ⋙ tA ⋙ oA) ≫ nerveMap s ≫ locA)) :
    AreNaturallyEquivalent ((L ⊗ₘ 𝟙 DK) ≫ TK ≫ R) ((𝟙 DA ⊗ₘ R) ≫ TA) := by
  have : Quasicategory (nerve A) := (nerveQCat A).property
  have : Quasicategory (nerve B) := (nerveQCat B).property
  have : Quasicategory (nerve A ⊗ nerve B : SSet.{max u v}) := quasicategory_tensorObj _ _
  have : Quasicategory (DA ⊗ DK : SSet.{max u v}) := quasicategory_tensorObj _ _
  have : Quasicategory (nerve A ⊗ DK : SSet.{max u v}) := quasicategory_tensorObj _ _
  refine areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp
    (isLocalizationAt_whiskerRight hlocA) inferInstance
    (natEquiv_of_comp (isLocalizationAt_whiskerLeft hiB) inferInstance ?_))
  rw [← Category.assoc, ← Category.assoc, ← tensorHom_def']
  refine natEquiv_of_areNaturallyEquivalent ?_
  have eN : ∀ {C D E : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E] (F : C ⥤ D)
      (F' : D ⥤ E), nerveMap (F ⋙ F') = nerveMap F ≫ nerveMap F' := fun _ _ => rfl
  have e₁ : nerveMap (𝟭 A) = 𝟙 (nerve A) := rfl
  -- the composite through the left adjoint
  have l₁ := ((hL.tensorHom (areNaturallyEquivalent_refl (nerveMap t ≫ locK))).comp_right
    (TK ≫ R))
  have l₂ := (hTK.comp_right R).comp_left (nerveMap P ⊗ₘ nerveMap t)
  have hR' := hR.comp_left (nerveMap oK)
  simp only [Category.assoc] at hR'
  have hK' := hK.comp_right R
  simp only [Category.assoc] at hK'
  have l₃ := (hK'.trans hR').comp_left (nerveProdMap A B ≫ nerveMap (P.prod t ⋙ tK))
  -- the composite through the right adjoint
  have r₁ := (((areNaturallyEquivalent_refl (nerveMap (𝟭 A) ≫ locA)).tensorHom hR).comp_right TA)
  have r₂ := hTA.comp_left (nerveMap (𝟭 A) ⊗ₘ nerveMap (G ⋙ s))
  have r₃ := hA.comp_left (nerveProdMap A B ≫ nerveMap ((𝟭 A).prod (G ⋙ s) ⋙ tA))
  have e := h.comp_left (nerveProdMap A B)
  simp only [eN, e₁, Category.assoc, Category.id_comp, Category.comp_id,
    tensorHom_comp_tensorHom_assoc, reassoc_of% nerveProdMap_natural]
    at l₁ l₂ l₃ r₁ r₂ r₃ e ⊢
  exact l₁.trans (l₂.trans (l₃.trans (e.trans (r₃.symm.trans (r₂.symm.trans r₁.symm)))))

end InfinityCat
