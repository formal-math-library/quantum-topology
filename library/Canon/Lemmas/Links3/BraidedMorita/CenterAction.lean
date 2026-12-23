/-
The action of central objects on a right module category, for tensor products of central objects.
-/
import Canon.Lemmas.TensorCat.CenterActionRight

/-!
# The right action of a tensor product of central objects

For an object `z` of the Drinfeld centre of `C` and a right module category `M` over `C` the
isomorphism `TensorCat.centerActionRight z m c`, from `(m ⊙ᵣ z) ⊙ᵣ c` to `(m ⊙ᵣ c) ⊙ᵣ z`, is
compatible with the tensor product and the unit object of the centre.
-/

namespace Published3.BraidedMorita

open CategoryTheory MonoidalCategory MonoidalRightAction TensorCat

universe v u v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u} [Category.{v} M]
  [MonoidalRightAction C M]

/-- The action of central objects is natural in the three variables. -/
theorem centerActionRight_naturality {z z' : Center C} {m m' : M} {c c' : C} (f : z ⟶ z')
    (g : m ⟶ m') (h : c ⟶ c') :
    ((g ⊙ᵣₘ f.f) ⊙ᵣₘ h) ≫ (centerActionRight z' m' c').hom =
      (centerActionRight z m c).hom ≫ ((g ⊙ᵣₘ h) ⊙ᵣₘ f.f) := by
  rw [actionHom_def, actionHom_def, comp_actionHomLeft, Category.assoc, Category.assoc,
    centerActionRight_naturality_right,
    reassoc_of% (centerActionRight_naturality_middle m' f c),
    reassoc_of% (centerActionRight_naturality_left z g c), actionHom_def, actionHom_def,
    comp_actionHomLeft, Category.assoc, action_exchange]

/-- The action of a tensor product of central objects is the composite of their actions. -/
theorem centerActionRight_tensor (z w : Center C) (m : M) (c : C) :
    (centerActionRight (z ⊗ w) m c).hom ≫ (αᵣ (m ⊙ᵣ c) z.1 w.1).hom =
      (αᵣ m z.1 w.1).hom ⊵ᵣ c ≫ (centerActionRight w (m ⊙ᵣ z.1) c).hom ≫
        (centerActionRight z m c).hom ⊵ᵣ w.1 := by
  simp [centerActionRight_hom, actionHomRight_associator_hom,
    MonoidalRightAction.actionHomRight_associator_inv]

/-- For a morphism `s` of the centre from `y` to a tensor product `z ⊗ w`, the action of `y` is the
composite of those of `z` and `w`, up to `s` and the associators. -/
theorem centerActionRight_map {y z w : Center C} (s : y ⟶ z ⊗ w) (t : y.1 ⟶ z.1 ⊗ w.1)
    (hs : s.f = t) (m : M) (c : C) :
    (centerActionRight y m c).hom ≫ (m ⊙ᵣ c) ⊴ᵣ t ≫ (αᵣ (m ⊙ᵣ c) z.1 w.1).hom =
      (m ⊴ᵣ t) ⊵ᵣ c ≫ (αᵣ m z.1 w.1).hom ⊵ᵣ c ≫ (centerActionRight w (m ⊙ᵣ z.1) c).hom ≫
        (centerActionRight z m c).hom ⊵ᵣ w.1 := by
  subst hs
  have h := centerActionRight_naturality_middle m s c
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (αᵣ (m ⊙ᵣ c) z.1 w.1).hom) h.symm).trans
    ((Category.assoc _ _ _).trans (congrArg ((m ⊴ᵣ s.f) ⊵ᵣ c ≫ ·)
      (centerActionRight_tensor z w m c))))

/-- The action of the unit object of the centre is given by the unit constraints. -/
theorem centerActionRight_unit (m : M) (c : C) :
    (centerActionRight (𝟙_ (Center C)) m c).hom ≫ (ρᵣ (m ⊙ᵣ c)).hom = (ρᵣ m).hom ⊵ᵣ c := by
  change ((αᵣ m (𝟙_ C) c).inv ≫ m ⊴ᵣ ((λ_ c).hom ≫ (ρ_ c).inv) ≫ (αᵣ m c (𝟙_ C)).hom) ≫
    (ρᵣ (m ⊙ᵣ c)).hom = (ρᵣ m).hom ⊵ᵣ c
  have h1 : m ⊴ᵣ (λ_ c).hom = (αᵣ m (𝟙_ C) c).hom ≫ (ρᵣ m).hom ⊵ᵣ c := actionHom_leftUnitor c m
  have h2 : m ⊴ᵣ (ρ_ c).hom = (αᵣ m c (𝟙_ C)).hom ≫ (ρᵣ (m ⊙ᵣ c)).hom := actionHom_rightUnitor c m
  rw [actionHomRight_comp, Category.assoc, Category.assoc, Category.assoc, ← h2,
    ← actionHomRight_comp, Iso.inv_hom_id, actionHomRight_id, Category.comp_id, h1,
    Iso.inv_hom_id_assoc]

/-- For a morphism `s` of the centre from `z` to the unit object, the action of `z` is given by the
unit constraints, up to `s`. -/
theorem centerActionRight_map_unit {z : Center C} (s : z ⟶ 𝟙_ (Center C)) (t : z.1 ⟶ 𝟙_ C)
    (hs : s.f = t) (m : M) (c : C) :
    (centerActionRight z m c).hom ≫ (m ⊙ᵣ c) ⊴ᵣ t ≫ (ρᵣ (m ⊙ᵣ c)).hom =
      (m ⊴ᵣ t) ⊵ᵣ c ≫ (ρᵣ m).hom ⊵ᵣ c := by
  subst hs
  have h := centerActionRight_naturality_middle m s c
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (ρᵣ (m ⊙ᵣ c)).hom) h.symm).trans
    ((Category.assoc _ _ _).trans (congrArg ((m ⊴ᵣ s.f) ⊵ᵣ c ≫ ·) (centerActionRight_unit m c))))

end Published3.BraidedMorita
