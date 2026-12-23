/-
The identity complex is a right unit for horizontal composition.
-/
import Canon.Lemmas.FoamCategories.Complexes.HorizontalLaws

/-!
# The right unit of horizontal composition of bounded complexes

* `FoamCat.hcompComplexRightUnitor`: the identity complex is a right unit.
-/

open CategoryTheory Limits HomologicalComplex Bicategory

noncomputable section

universe w v u

namespace FoamCat

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B]

/-- The composite of a term of a complex with the only term of the identity complex is the term of
the composite in that degree. -/
theorem exists_rightUnit_component {a b : B} (K : BoundedHomComplex a b) :
    ∃ e : ∀ m : ℤ, K.1.X m ≅ (hcompComplex K (identityComplex b)).1.X m,
      ∀ m m', (e m).hom ≫ (hcompComplex K (identityComplex b)).1.d m m' =
        K.1.d m m' ≫ (e m').hom := by
  have := precomposing_additive a b b
  have : ∀ f : a ⟶ b, ((precomposing a b b).obj f).Additive := precomposing_obj_additive a b b
  have := hasMapBifunctor_of_isBounded (precomposing a b b) K.2 (identityComplex b).2
  have : HasZeroObject (b ⟶ b) := hasZeroObject_of_hasFiniteBiproducts _
  let u : (identityComplex b).1.X 0 ≅ 𝟙 b := singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙 b)
  let inc : ∀ i m : ℤ, i + 0 = m →
      (K.1.X i ≫ (identityComplex b).1.X 0 ⟶ (hcompComplex K (identityComplex b)).1.X m) :=
    fun i m h => ιMapBifunctor K.1 (identityComplex b).1 (precomposing a b b) (ComplexShape.up ℤ)
      i 0 m h
  let back : ∀ m : ℤ, (hcompComplex K (identityComplex b)).1.X m ⟶ K.1.X m := fun m =>
    mapBifunctorDesc fun i j hij => if hj : j = 0 then
      eqToHom (by subst hj; rfl) ≫ K.1.X i ◁ u.hom ≫ (ρ_ (K.1.X i)).hom ≫
        eqToHom (by
          have h₀ : i + j = m := hij
          subst hj
          rw [add_zero] at h₀
          rw [h₀]) else 0
  have hinc : ∀ m, inc m m (add_zero m) ≫ back m = K.1.X m ◁ u.hom ≫ (ρ_ (K.1.X m)).hom :=
    fun m => by
      refine (ι_mapBifunctorDesc _ m 0 (add_zero m)).trans ?_
      simp
      exact Category.id_comp _
  refine ⟨fun m =>
    { hom := (ρ_ (K.1.X m)).inv ≫ K.1.X m ◁ u.inv ≫ inc m m (add_zero m)
      inv := back m
      hom_inv_id := ?_
      inv_hom_id := ?_ }, fun m m' => ?_⟩
  · rw [Category.assoc, Category.assoc, hinc, ← whiskerLeft_comp_assoc, u.inv_hom_id,
      whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
  · refine mapBifunctor.hom_ext fun i j hij => ?_
    have h₀ : i + j = m := hij
    by_cases hj : j = 0
    · subst hj
      obtain rfl : i = m := by omega
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hinc i))).trans ?_
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp_assoc, u.hom_inv_id,
        whiskerLeft_id, Category.id_comp]
      exact (Category.comp_id _).symm
    · exact (((precomposing a b b).obj (K.1.X i)).map_isZero
        (isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙 b) j hj)).eq_of_src _ _
  · by_cases h : m + 1 = m'
    swap
    · rw [(hcompComplex K (identityComplex b)).1.shape m m' h, K.1.shape m m' h, comp_zero,
        zero_comp]
    subst h
    have hd : ιMapBifunctor K.1 (identityComplex b).1 (precomposing a b b) (ComplexShape.up ℤ) m 0 m
          (add_zero m) ≫ (hcompComplex K (identityComplex b)).1.d m (m + 1) =
        K.1.d m (m + 1) ▷ (identityComplex b).1.X 0 ≫
          ιMapBifunctor K.1 (identityComplex b).1 (precomposing a b b) (ComplexShape.up ℤ)
            (m + 1) 0 (m + 1) (add_zero _) := by
      change ιMapBifunctor K.1 (identityComplex b).1 (precomposing a b b) (ComplexShape.up ℤ)
          m 0 m (add_zero m) ≫
        (mapBifunctor.D₁ K.1 (identityComplex b).1 (precomposing a b b) (ComplexShape.up ℤ) m
            (m + 1) +
          mapBifunctor.D₂ K.1 (identityComplex b).1 (precomposing a b b) (ComplexShape.up ℤ) m
            (m + 1)) = _
      rw [Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
        mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel m (m + 1) from rfl) 0 (m + 1)
          (add_zero _),
        mapBifunctor.d₂_eq _ _ _ _ m (show (ComplexShape.up ℤ).Rel 0 (0 + 1) from rfl) (m + 1)
          (by simp),
        show (identityComplex b).1.d 0 (0 + 1) = 0 from single_obj_d _ _ _ _ _]
      simp
      rfl
    calc ((ρ_ (K.1.X m)).inv ≫ K.1.X m ◁ u.inv ≫ inc m m (add_zero m)) ≫
          (hcompComplex K (identityComplex b)).1.d m (m + 1)
        = (ρ_ (K.1.X m)).inv ≫ (K.1.X m ◁ u.inv ≫
            K.1.d m (m + 1) ▷ (identityComplex b).1.X 0) ≫ inc (m + 1) (m + 1) (add_zero _) := by
          simp only [Category.assoc]
          exact congrArg ((ρ_ (K.1.X m)).inv ≫ ·) (congrArg (K.1.X m ◁ u.inv ≫ ·) hd)
      _ = ((ρ_ (K.1.X m)).inv ≫ K.1.d m (m + 1) ▷ 𝟙 b) ≫ K.1.X (m + 1) ◁ u.inv ≫
            inc (m + 1) (m + 1) (add_zero _) := by
          rw [whisker_exchange]
          simp only [Category.assoc]
      _ = K.1.d m (m + 1) ≫ (ρ_ (K.1.X (m + 1))).inv ≫ K.1.X (m + 1) ◁ u.inv ≫
            inc (m + 1) (m + 1) (add_zero _) := by
          rw [whiskerRight_id, Iso.inv_hom_id_assoc]
          simp only [Category.assoc]

/-- The identity complex is a right unit for horizontal composition. -/
def hcompComplexRightUnitor {a b : B} (K : BoundedHomComplex a b) :
    (hcompComplex K (identityComplex b)).1 ≅ K.1 :=
  (Hom.isoOfComponents (exists_rightUnit_component K).choose
    fun m m' _ => (exists_rightUnit_component K).choose_spec m m').symm

end FoamCat

end
