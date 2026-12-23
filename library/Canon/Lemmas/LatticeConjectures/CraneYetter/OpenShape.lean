import Canon.Lemmas.LatticeConjectures.Modular.SheetedWord

/-!
# Open vertices with one corner

An open vertex whose first and last corners are empty is the word created beside the two objects,
the passage of the corner and the second leg past the first object, and the cap of the corner.
Where the root side is capped by a bundle, the creation and this cap are one morphism from the
bundle to the rest of the word, apart from the objects.

## Main results

* `LatticeConjectures.Modular.vertexBody_emptyEnds`: the body with empty first and last corners.
* `LatticeConjectures.Modular.openVertex_capRoot`: the capped open vertex of such a word.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LatticeConjectures.Modular

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {p q R A K B : C × C}

/-- An empty first corner leaves the rest of the word. -/
theorem capFirst_η (q : C × C) (a : C) :
    capFirst (η (tensor C)) q a = (tensor C).map (λ_ q).hom ▷ a := by
  obtain ⟨q₁, q₂⟩ := q
  have hq : (λ_ (q₁, q₂)).hom = ((λ_ q₁).hom, (λ_ q₂).hom) := rfl
  simp only [capFirst, split, tensor_obj, tensor_map, tensor_η, tensor_δ, tensorδ,
    prodMonoidal_tensorUnit, prodMonoidal_tensorObj, hq, braiding_inv_tensorUnit_left]
  monoidal

/-- An empty last corner leaves the rest of the word. -/
theorem capLast_η (p : C × C) (a : C) :
    capLast p (η (tensor C)) a = (tensor C).map (ρ_ p).hom ▷ a := by
  obtain ⟨p₁, p₂⟩ := p
  have hp : (ρ_ (p₁, p₂)).hom = ((ρ_ p₁).hom, (ρ_ p₂).hom) := rfl
  simp only [capLast, split, half, tensor_obj, tensor_map, tensor_η, tensor_δ, tensorδ,
    prodMonoidal_tensorUnit, prodMonoidal_tensorObj, hp, Iso.trans_hom, whiskerLeftIso_hom,
    Iso.symm_hom, whiskerRightIso_hom, braiding_tensorUnit_left, braiding_inv_tensorUnit_right]
  monoidal

/-- **The body of an open vertex with one corner**: what follows the first leg passes the first
object, and the corner is capped. -/
theorem vertexBody_emptyEnds (κ : (tensor C).obj K ⟶ 𝟙_ C) (a b : C) :
    vertexBody (η (tensor C)) A κ B (η (tensor C)) a b =
      (tensor C).map ((λ_ _).hom ≫ A ◁ K ◁ (ρ_ B).hom) ▷ (a ⊗ b) ≫
        passFirst A (K ⊗ B) a b ≫ ((tensor C).obj A ⊗ a) ◁ capFirst κ B b := by
  have h := passFirst_map (𝟙 A) (K ◁ (ρ_ B).hom) a b
  rw [id_tensorHom, (tensor C).map_id, id_whiskerRight, id_tensorHom] at h
  rw [vertexBody, capFirst_η, capLast_η, Functor.map_comp, comp_whiskerRight, Category.assoc,
    reassoc_of% h, ← MonoidalCategory.whiskerLeft_comp]
  congr 3
  rw [← id_tensorHom K, capFirst_map, (tensor C).map_id, Category.id_comp]

/-- **A capped open vertex with one corner.** The root side, capped by the bundle `Z`, and the
creation of the word are one morphism from the bundle, beside the two objects. -/
theorem openVertex_capRoot {Z : C} (e : Z ⊗ (tensor C).obj R ⟶ 𝟙_ C)
    (n : 𝟙_ (C × C) ⟶ R ⊗ (𝟙_ (C × C) ⊗ (A ⊗ (K ⊗ (B ⊗ 𝟙_ (C × C))))))
    (κ : (tensor C).obj K ⟶ 𝟙_ C) (a b : C) :
    Z ◁ openVertex n (η (tensor C)) κ (η (tensor C)) a b ≫ (α_ _ _ _).inv ≫ e ▷ _ ≫ (λ_ _).hom =
      ((ρ_ Z).inv ≫ Z ◁ (ε (tensor C) ≫ (tensor C).map n ≫ δ (tensor C) _ _ ≫
          (tensor C).obj R ◁ (tensor C).map ((λ_ _).hom ≫ A ◁ K ◁ (ρ_ B).hom)) ≫
        (α_ _ _ _).inv ≫ e ▷ _ ≫ (λ_ _).hom) ▷ (a ⊗ b) ≫
        passFirst A (K ⊗ B) a b ≫ ((tensor C).obj A ⊗ a) ◁ capFirst κ B b := by
  rw [openVertex, vertexBody_emptyEnds]
  generalize passFirst A (K ⊗ B) a b ≫ ((tensor C).obj A ⊗ a) ◁ capFirst κ B b = P
  generalize (tensor C).map ((λ_ _).hom ≫ A ◁ K ◁ (ρ_ B).hom) = G
  simp only [create, split]
  generalize ε (tensor C) = E
  generalize (tensor C).map n = N
  generalize δ (tensor C) R (𝟙_ (C × C) ⊗ (A ⊗ (K ⊗ (B ⊗ 𝟙_ (C × C))))) = Δ
  calc
    _ = 𝟙 _ ⊗≫ Z ◁ ((E ≫ N ≫ Δ) ▷ (a ⊗ b) ⊗≫ (tensor C).obj R ◁ (G ▷ (a ⊗ b))) ⊗≫
        ((Z ⊗ (tensor C).obj R) ◁ P ≫ e ▷ _) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end LatticeConjectures.Modular
