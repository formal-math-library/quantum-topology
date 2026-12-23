/-
Conjugation coends act on module categories by freely generated module functors.
-/
import Canon.Lemmas.Center.InductionCoend
import Canon.Published.TensorCategory.ActionAdjunction
import Canon.Lemmas.TensorCat.AlphaInduction

/-!
# Conjugation coends acting on a module category

Let `T` be a conjugation coend of an object `V` of a monoidal category `C`: the object of the
Drinfeld centre that is induced from `V`. Let `C` act on `M`.

* `Published.TensorCategory.IsActionCoend M K`: the universal property of the conjugation coend
  stays true after acting on the objects of `M`.
* `Published.TensorCategory.IsActionCoend.existsUnique`: then every natural transformation from
  `V ⊙ₗ -` to a module functor `F` extends to exactly one morphism of module functors from `T ⊙ₗ -`
  to `F`.
* `Published.TensorCategory.isActionCoend_conjCoend`: in a split semisimple category the universal
  property stays true on every linear module category.
-/

universe v₁ u₁ v₂ u₂

namespace Published.TensorCategory

open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {V : C} (K : ConjCoend V)

/-- The morphism `V ⊙ₗ Z ⊙ₗ m ⟶ Z ⊙ₗ W` given by a morphism `T ⊙ₗ m ⟶ W` out of the action of a
conjugation coend `T` of `V`. -/
def coendBend (Z : C) {m W : M} (g : K.T ⊙ₗ m ⟶ W) : V ⊙ₗ Z ⊙ₗ m ⟶ Z ⊙ₗ W :=
  (αₗ V Z m).inv ≫ K.u Z ⊵ₗ m ≫ (αₗ Z K.T m).hom ≫ Z ⊴ₗ g

/-- Bending commutes with morphisms behind the coend. -/
theorem coendBend_comp (Z : C) {m W W' : M} (g : K.T ⊙ₗ m ⟶ W) (h : W ⟶ W') :
    coendBend K Z (g ≫ h) = coendBend K Z g ≫ Z ⊴ₗ h := by
  simp [coendBend]

/-- Bending commutes with morphisms of `M` before the coend. -/
theorem coendBend_actionHomRight_comp (Z : C) {m m' W : M} (f : m ⟶ m') (g : K.T ⊙ₗ m' ⟶ W) :
    coendBend K Z (K.T ⊴ₗ f ≫ g) = V ⊴ₗ Z ⊴ₗ f ≫ coendBend K Z g := by
  simp only [coendBend, actionHomRight_comp]
  have h₁ : (αₗ Z K.T m).hom ≫ Z ⊴ₗ K.T ⊴ₗ f = (Z ⊗ K.T) ⊴ₗ f ≫ (αₗ Z K.T m').hom := by simp
  have h₂ : V ⊴ₗ Z ⊴ₗ f ≫ (αₗ V Z m').inv = (αₗ V Z m).inv ≫ (V ⊗ Z) ⊴ₗ f := by simp
  rw [reassoc_of% h₁, reassoc_of% h₂, action_exchange_assoc]

/-- Bending is restriction along the inclusion of `V`, after the half-braiding of the coend. -/
theorem coendBend_eq (Z : C) {m W : M} (g : K.T ⊙ₗ m ⟶ W) :
    coendBend K Z g = K.ι ⊵ₗ (Z ⊙ₗ m) ≫ ((αₗ K.T Z m).inv ≫ K.β Z ⊵ₗ m ≫ (αₗ Z K.T m).hom) ≫
      Z ⊴ₗ g := by
  simp [coendBend, ← K.ι_β]

/-- Bending turns the half-braiding of the coend into a tensor product. -/
theorem coendBend_halfBraiding (Z c : C) {m W : M} (g : K.T ⊙ₗ m ⟶ W) :
    coendBend K Z (((αₗ K.T c m).inv ≫ K.β c ⊵ₗ m ≫ (αₗ c K.T m).hom) ≫ c ⊴ₗ g) =
      V ⊴ₗ (αₗ Z c m).inv ≫ coendBend K (Z ⊗ c) g ≫ (αₗ Z c W).hom := by
  have h := congrArg (· ⊵ₗ m) (K.u_β Z c)
  simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft,
    TensorCat.associator_hom_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.cancel_iso_hom_left] at h
  have h' := congrArg (· ≫ (αₗ Z (c ⊗ K.T) m).hom ≫ Z ⊴ₗ (αₗ c K.T m).hom ≫ Z ⊴ₗ c ⊴ₗ g) h
  simp only [Category.assoc, Iso.inv_hom_id_assoc, actionHomRight_inv_hom_assoc] at h'
  have h₁ : (Z ⊗ c) ⊴ₗ g ≫ (αₗ Z c W).hom = (αₗ Z c _).hom ≫ Z ⊴ₗ c ⊴ₗ g := by simp
  simp only [coendBend, actionHomRight_comp, Category.assoc]
  rw [h', h₁, Iso.inv_hom_id_assoc]

variable (M) in
/-- The conjugation coend `K` of `V` stays universal on `M`: every family
`V ⊙ₗ Z ⊙ₗ m ⟶ Z ⊙ₗ W` that is natural in `Z` comes from exactly one morphism `T ⊙ₗ m ⟶ W`. -/
structure IsActionCoend : Prop where
  hom_ext {m W : M} {g g' : K.T ⊙ₗ m ⟶ W} : (∀ Z, coendBend K Z g = coendBend K Z g') → g = g'
  exists_desc {m W : M} (ν : ∀ Z : C, V ⊙ₗ Z ⊙ₗ m ⟶ Z ⊙ₗ W) :
    (∀ {Z Z' : C} (f : Z ⟶ Z'), V ⊴ₗ f ⊵ₗ m ≫ ν Z' = ν Z ≫ f ⊵ₗ W) →
      ∃ g : K.T ⊙ₗ m ⟶ W, ∀ Z, coendBend K Z g = ν Z

/-- At the unit object bending is restriction along the inclusion of `V`. -/
theorem coendBend_unit {m W : M} (g : K.T ⊙ₗ m ⟶ W) :
    coendBend K (𝟙_ C) g = V ⊴ₗ (λₗ m).hom ≫ K.ι ⊵ₗ m ≫ g ≫ (λₗ W).inv := by
  have h₁ : (αₗ K.T (𝟙_ C) m).inv ≫ (ρ_ K.T).hom ⊵ₗ m = K.T ⊴ₗ (λₗ m).hom := by simp
  have h₂ : (λ_ K.T).inv ⊵ₗ m ≫ (αₗ (𝟙_ C) K.T m).hom = (λₗ (K.T ⊙ₗ m)).inv := by
    simp [TensorCat.leftUnitor_inv_actionHomLeft]
  have h₃ : (λₗ (K.T ⊙ₗ m)).inv ≫ 𝟙_ C ⊴ₗ g = g ≫ (λₗ W).inv := by simp
  rw [coendBend_eq, K.β_unit, comp_actionHomLeft]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, ← action_exchange_assoc]

variable {K}

/-- Let `T` be a conjugation coend of `V` that stays universal on `M`. Then every natural
family `t m : V ⊙ₗ m ⟶ F m` to a module functor `F` extends to exactly one morphism of module
functors `T ⊙ₗ m ⟶ F m`. -/
theorem IsActionCoend.existsUnique (hK : IsActionCoend M K) (F : M ⥤ M) [F.LeftLinear C]
    (t : ∀ m : M, V ⊙ₗ m ⟶ F.obj m)
    (ht : ∀ {m m' : M} (f : m ⟶ m'), V ⊴ₗ f ≫ t m' = t m ≫ F.map f) :
    ∃! s : ∀ m : M, K.T ⊙ₗ m ⟶ F.obj m,
      (∀ {m m' : M} (f : m ⟶ m'), K.T ⊴ₗ f ≫ s m' = s m ≫ F.map f) ∧
      (∀ (c : C) (m : M), ((αₗ K.T c m).inv ≫ K.β c ⊵ₗ m ≫ (αₗ c K.T m).hom) ≫ c ⊴ₗ s m =
        s (c ⊙ₗ m) ≫ δₗ F c m) ∧
      ∀ m : M, K.ι ⊵ₗ m ≫ s m = t m := by
  have hν (m : M) : ∃ g : K.T ⊙ₗ m ⟶ F.obj m, ∀ Z, coendBend K Z g = t (Z ⊙ₗ m) ≫ δₗ F Z m :=
    hK.exists_desc _ fun f => by
      rw [← Category.assoc, ht, Category.assoc, Category.assoc, δₗ_naturality_left]
  choose s hs using hν
  refine ⟨s, ⟨fun f => hK.hom_ext fun Z => ?_, fun c m => hK.hom_ext fun Z => ?_, fun m => ?_⟩, ?_⟩
  · rw [coendBend_actionHomRight_comp, coendBend_comp, hs, hs, ← Category.assoc, ht,
      Category.assoc, Category.assoc, δₗ_naturality_right]
  · rw [coendBend_halfBraiding, coendBend_comp, hs, hs, Category.assoc, ← Category.assoc, ht,
      Category.assoc, Category.assoc]
    rw [← δₗ_associativity_inv_assoc, Iso.inv_hom_id, Category.comp_id]
  · have h := hs m (𝟙_ C)
    have h' : δₗ F (𝟙_ C) m = F.map (λₗ m).hom ≫ (λₗ (F.obj m)).inv := by simp
    rw [coendBend_unit, h', ← Category.assoc (t _), ← ht, Category.assoc, cancel_epi,
      ← Category.assoc, cancel_mono] at h
    exact h
  · rintro s' ⟨-, h₁, h₂⟩
    funext m
    refine hK.hom_ext fun Z => ?_
    rw [hs, coendBend_eq, h₁, ← Category.assoc, h₂]

section Split

/-- The bijection `Hom(Z' ⊙ₗ A, W) ≃ Hom(A, Z ⊙ₗ W)` for dual objects. -/
def actionTranspose (Z Z' : C) [ExactPairing Z Z'] {A W : M} :
    (Z' ⊙ₗ A ⟶ W) ≃ (A ⟶ Z ⊙ₗ W) :=
  (actionAdjunction Z Z').homEquiv A W

/-- The transposes of a morphism for two objects `Z` and `Y` are related by the mates of the
morphisms `Z ⟶ Y`. -/
theorem rightMate_actionTranspose_symm (Z Z' Y Y' : C) [ExactPairing Z Z'] [ExactPairing Y Y']
    (f : Z ⟶ Y) {A W : M} (a : A ⟶ Z ⊙ₗ W) :
    Pivotal.rightMate Z Z' Y Y' f ⊵ₗ A ≫ (actionTranspose Z Z').symm a =
      (actionTranspose Y Y').symm (a ≫ f ⊵ₗ W) := by
  change Pivotal.rightMate Z Z' Y Y' f ⊵ₗ A ≫ Z' ⊴ₗ a ≫ (αₗ Z' Z W).inv ≫ ε_ Z Z' ⊵ₗ W ≫
    (λₗ W).hom = Y' ⊴ₗ (a ≫ f ⊵ₗ W) ≫ (αₗ Y' Y W).inv ≫ ε_ Y Y' ⊵ₗ W ≫ (λₗ W).hom
  have h := congrArg (· ⊵ₗ W) (Pivotal.rightMate_evaluation Z Z' Y Y' f)
  simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft,
    Category.assoc, Iso.cancel_iso_hom_left] at h
  rw [← action_exchange_assoc, reassoc_of% h, actionHomRight_comp, Category.assoc]

/-- The transpose is natural in the first object. -/
theorem comp_actionTranspose_symm (Z Z' : C) [ExactPairing Z Z'] {A B W : M} (f : A ⟶ B)
    (a : B ⟶ Z ⊙ₗ W) :
    Z' ⊴ₗ f ≫ (actionTranspose Z Z').symm a = (actionTranspose Z Z').symm (f ≫ a) :=
  ((actionAdjunction Z Z').homEquiv_naturality_left_symm f a).symm

open CenterInduction Pivotal CategoryTheory.Limits TensorCat

variable {k : Type*} [Semiring k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
  [MonoidalLinear k C] {ι : Type*} [Fintype ι] {X : ι → C} (X' : ι → C)
  [∀ i, ExactPairing (X i) (X' i)] (V : C) [HasBiproduct (summand X X' V)]
  (h : IsSplitSemisimple k X)

omit [Fintype ι] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The morphism `conjIota` acts by the transpose of the action of `iota`. -/
theorem conjIota_actionHomLeft_comp (Z Z' : C) [ExactPairing Z Z'] {m W : M}
    (g : indObj X X' V ⊙ₗ m ⟶ W) :
    conjIota X' V h Z Z' ⊵ₗ m ≫ (αₗ Z (indObj X X' V) m).hom ≫ Z ⊴ₗ g =
      actionTranspose Z Z' ((αₗ Z' (V ⊗ Z) m).inv ≫ iota X' V h Z Z' ⊵ₗ m ≫ g) := by
  change _ = ((λₗ ((V ⊗ Z) ⊙ₗ m)).inv ≫ η_ Z Z' ⊵ₗ ((V ⊗ Z) ⊙ₗ m) ≫
    (αₗ Z Z' ((V ⊗ Z) ⊙ₗ m)).hom) ≫ Z ⊴ₗ ((αₗ Z' (V ⊗ Z) m).inv ≫ iota X' V h Z Z' ⊵ₗ m ≫ g)
  dsimp only [conjIota]
  simp [leftUnitor_inv_actionHomLeft, associator_hom_actionHomLeft]

variable [RightRigidCategory C]

/-- For the conjugation coend of a split semisimple category the bent morphism is a transpose. -/
theorem coendBend_conjCoend (Z Z' : C) [ExactPairing Z Z'] {m W : M}
    (g : indObj X X' V ⊙ₗ m ⟶ W) :
    coendBend (conjCoend X' V h) Z g = (αₗ V Z m).inv ≫
      actionTranspose Z Z' ((αₗ Z' (V ⊗ Z) m).inv ≫ iota X' V h Z Z' ⊵ₗ m ≫ g) := by
  rw [← conjIota_actionHomLeft_comp, ← conjCoend_u X' V h Z Z']
  rfl

variable [Preadditive M] [Linear k M] [ActionLinear k C M]

/-- In a split semisimple category the conjugation coend stays universal on every linear module
category. -/
theorem isActionCoend_conjCoend : IsActionCoend M (conjCoend X' V h) := by
  have hG (m : M) : ((curriedAction C M).flip.obj m).Additive :=
    ⟨fun {_ _ f g} => ActionLinear.add_actionHomLeft (k := k) f g m⟩
  refine ⟨fun {m W g g'} hg => ?_, fun {m W} ν hν => ?_⟩
  · refine map_indObj_hom_ext X' V ((curriedAction C M).flip.obj m) fun i => ?_
    have h₁ := hg (X i)
    rw [coendBend_conjCoend X' V h (X i) (X' i) g, coendBend_conjCoend X' V h (X i) (X' i) g',
      cancel_epi] at h₁
    have h₂ := (actionTranspose (X i) (X' i)).injective h₁
    rw [cancel_epi, iota_family] at h₂
    exact h₂
  · let φ (Z Z' : C) [ExactPairing Z Z'] : (Z' ⊗ V ⊗ Z) ⊙ₗ m ⟶ W :=
      (αₗ Z' (V ⊗ Z) m).hom ≫ (actionTranspose Z Z').symm ((αₗ V Z m).hom ≫ ν Z)
    have hφ (Z Z' Y Y' : C) [ExactPairing Z Z'] [ExactPairing Y Y'] (f : Z ⟶ Y) :
        dmap V (rightMate Z Z' Y Y' f) (𝟙 Z) ⊵ₗ m ≫ φ Z Z' = dmap V (𝟙 Y') f ⊵ₗ m ≫ φ Y Y' := by
      have h₁ : dmap V (rightMate Z Z' Y Y' f) (𝟙 Z) ⊵ₗ m ≫ (αₗ Z' (V ⊗ Z) m).hom =
          (αₗ Y' (V ⊗ Z) m).hom ≫ rightMate Z Z' Y Y' f ⊵ₗ ((V ⊗ Z) ⊙ₗ m) := by simp [dmap]
      have h₂ : dmap V (𝟙 Y') f ⊵ₗ m ≫ (αₗ Y' (V ⊗ Y) m).hom =
          (αₗ Y' (V ⊗ Z) m).hom ≫ Y' ⊴ₗ (V ◁ f) ⊵ₗ m := by simp [dmap]
      have h₃ : (V ◁ f) ⊵ₗ m ≫ (αₗ V Y m).hom = (αₗ V Z m).hom ≫ V ⊴ₗ f ⊵ₗ m := by simp
      simp only [φ]
      rw [reassoc_of% h₁, reassoc_of% h₂, rightMate_actionTranspose_symm,
        comp_actionTranspose_symm, reassoc_of% h₃, hν, Category.assoc]
    obtain ⟨g, hg⟩ : ∃ g : indObj X X' V ⊙ₗ m ⟶ W, ∀ Z, iota X' V h Z Zᘁ ⊵ₗ m ≫ g = φ Z Zᘁ :=
      ⟨_, fun Z => map_iota_desc X' V ((curriedAction C M).flip.obj m) h φ hφ Z Zᘁ⟩
    refine ⟨g, fun Z => (coendBend_conjCoend X' V h Z Zᘁ g).trans ?_⟩
    rw [hg]
    simp [φ]

end Split

end Published.TensorCategory
