import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict
import Canon.Lemmas.DefectTQFT.Gray.Builder.Pasting
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Laws of a cubical homomorphism on two strict 2-categories

The two whiskerings of a cubical homomorphism are strict 2-functors, its value on a pair of
2-cells is the composite of the two whiskered cells, and its interchange cell is natural and is
compatible with composition in both arguments.

## Main results

* `FurtherTheory.Cubical.map_eq`, `FurtherTheory.Cubical.map₂_eq`: a pair splits into whiskerings.
* `FurtherTheory.Cubical.natural`: the interchange cell is natural.
* `FurtherTheory.Cubical.comp_left`, `FurtherTheory.Cubical.comp_right`: the interchange cell
  of a composite is the paste of those of the factors.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory DefectTQFT
open scoped CategoryTheory.Prod

namespace FurtherTheory.Cubical

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] [Bicategory.Strict A]
  {B : Type u₂} [Bicategory.{w₂, v₂} B] [Bicategory.Strict B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] [Bicategory.Strict C]
  (F : A × B ⥤ᵖ C)

omit [Bicategory.Strict A] [Bicategory.Strict B] [Bicategory.Strict C] in
/-- Images of equal 2-cells over equal pairs of 1-cells are equal. -/
theorem map₂_congr {x y : A × B} {f f' g g' : x ⟶ y} {η : f ⟶ g} {θ : f' ⟶ g'} (hf : f = f')
    (hg : g = g') (h : HEq η θ) : HEq (F.map₂ η) (F.map₂ θ) := by
  subst hf hg; cases h; rfl

omit [Bicategory.Strict A] [Bicategory.Strict B] [Bicategory.Strict C] in
/-- The comparison cells of equal pairs are equal. -/
theorem mapComp_congr {x y z : A × B} {f f' : x ⟶ y} {g g' : y ⟶ z} (hf : f = f') (hg : g = g') :
    HEq (F.mapComp f g).hom (F.mapComp f' g').hom := by
  subst hf hg; rfl

omit [Bicategory.Strict A] [Bicategory.Strict B] in
/-- Pairs of equal cells are equal. -/
theorem mkHom_heq {a a' : A} {b b' : B} {f₁ g₁ f₁' g₁' : a ⟶ a'} {f₂ g₂ f₂' g₂' : b ⟶ b'}
    {η : f₁ ⟶ g₁} {η' : f₁' ⟶ g₁'} {θ : f₂ ⟶ g₂} {θ' : f₂' ⟶ g₂'} (h₁ : f₁ = f₁') (h₂ : g₁ = g₁')
    (h₃ : f₂ = f₂') (h₄ : g₂ = g₂') (hη : HEq η η') (hθ : HEq θ θ') :
    HEq (η ×ₘ θ : (f₁ ×ₘ f₂) ⟶ (g₁ ×ₘ g₂)) (η' ×ₘ θ' : (f₁' ×ₘ f₂') ⟶ (g₁' ×ₘ g₂')) := by
  subst h₁ h₂ h₃ h₄; cases hη; cases hθ; rfl

/-- A cell whiskered by an identity 1-cell on the right is itself. -/
theorem whiskerRight_id_heq {D : Type*} [Bicategory D] [Bicategory.Strict D] {x y : D}
    {f g : x ⟶ y} (η : f ⟶ g) : HEq (η ▷ 𝟙 y) η := by
  rw [whiskerRight_id, Strict.rightUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv]
  exact Pasting.conj_eqToHom_heq _ _ _

/-- A cell whiskered by an identity 1-cell on the left is itself. -/
theorem whiskerLeft_id_heq {D : Type*} [Bicategory D] [Bicategory.Strict D] {x y : D}
    {f g : x ⟶ y} (η : f ⟶ g) : HEq (𝟙 x ◁ η) η := by
  rw [id_whiskerLeft, Strict.leftUnitor_eqToIso, Strict.leftUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv]
  exact Pasting.conj_eqToHom_heq _ _ _

omit [Bicategory.Strict A] [Bicategory.Strict B] [Bicategory.Strict C] in
/-- If both comparison cells are identities, the image of a horizontal composite is the composite
of the images. -/
theorem map₂_hcomp {x y z : A × B} {f f' : x ⟶ y} {g g' : y ⟶ z} (η : f ⟶ f') (θ : g ⟶ g')
    (h : ∃ e, F.mapComp f g = eqToIso e) (h' : ∃ e, F.mapComp f' g' = eqToIso e) :
    HEq (F.map₂ (η ▷ g ≫ f' ◁ θ)) (F.map₂ η ▷ F.map g ≫ F.map f' ◁ F.map₂ θ) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  rw [PrelaxFunctor.map₂_comp, F.map₂_whisker_right, F.map₂_whisker_left, he, he']
  simp only [eqToIso.hom, eqToIso.inv, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (F.map₂ η ▷ F.map g)]
  exact Pasting.conj_eqToHom_heq e _ e'.symm

omit [Bicategory.Strict A] [Bicategory.Strict B] [Bicategory.Strict C] in
/-- Naturality of the comparison cells in both cells at once. -/
theorem mapComp_natural {x y z : A × B} {f f' : x ⟶ y} {g g' : y ⟶ z} (η : f ⟶ f')
    (θ : g ⟶ g') : F.map₂ (η ▷ g ≫ f' ◁ θ) ≫ (F.mapComp f' g').hom =
      (F.mapComp f g).hom ≫ F.map₂ η ▷ F.map g ≫ F.map f' ◁ F.map₂ θ := by
  rw [PrelaxFunctor.map₂_comp, F.map₂_whisker_right, F.map₂_whisker_left]
  simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]

/-- The cocycle law of the comparison cells, with the middle composites named. -/
theorem mapComp_cocycle {x y z t : A × B} (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ t) :
    HEq ((F.mapComp (f ≫ g) h).hom ≫ (F.mapComp f g).hom ▷ F.map h)
      ((F.mapComp f (g ≫ h)).hom ≫ F.map f ◁ (F.mapComp g h).hom) := by
  have key := F.mapComp_assoc_left_hom f g h
  rw [Strict.associator_eqToIso, Strict.associator_eqToIso] at key
  simp only [eqToIso.hom, eqToIso.inv, PrelaxFunctor.map₂_eqToHom] at key
  rw [key]
  simp only [← Category.assoc]
  refine (comp_eqToHom_heq _ _).trans ?_
  simp only [Category.assoc]
  exact eqToHom_comp_heq _ _

variable {F} (hF : F.IsCubical)
include hF

omit [Bicategory.Strict C] in
/-- The image of a pair is the whiskering of the first followed by that of the second. -/
theorem map_eq {a a' : A} {b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    F.map (f ×ₘ g) = F.map (f ×ₘ 𝟙 b) ≫ F.map (𝟙 a' ×ₘ g) := by
  obtain ⟨e, -⟩ := hF.2.1 f (𝟙 b) g
  rw [← e]
  exact congrArg F.map (Prod.ext (Category.comp_id f).symm (Category.id_comp g).symm)

omit [Bicategory.Strict A] [Bicategory.Strict B] [Bicategory.Strict C] in
/-- Whiskering by an identity sends an identity to an identity. -/
theorem map_id (a : A) (b : B) : F.map (𝟙 a ×ₘ 𝟙 b) = 𝟙 (F.obj (a, b)) :=
  (hF.1 (a, b)).1

omit [Bicategory.Strict C] [Bicategory.Strict A] in
/-- The first whiskering is strictly functorial. -/
theorem map_comp_left {a a' a'' : A} (f : a ⟶ a') (f' : a' ⟶ a'') (b : B) :
    F.map ((f ≫ f') ×ₘ 𝟙 b) = F.map (f ×ₘ 𝟙 b) ≫ F.map (f' ×ₘ 𝟙 b) := by
  obtain ⟨e, -⟩ := hF.2.2 f f' (𝟙 b)
  rw [← e]
  exact congrArg F.map (Prod.ext rfl (Category.comp_id _).symm)

omit [Bicategory.Strict C] [Bicategory.Strict B] in
/-- The second whiskering is strictly functorial. -/
theorem map_comp_right (a : A) {b b' b'' : B} (g : b ⟶ b') (g' : b' ⟶ b'') :
    F.map (𝟙 a ×ₘ (g ≫ g')) = F.map (𝟙 a ×ₘ g) ≫ F.map (𝟙 a ×ₘ g') := by
  obtain ⟨e, -⟩ := hF.2.1 (𝟙 a) g g'
  rw [← e]
  exact congrArg F.map (Prod.ext (Category.comp_id _).symm rfl)

omit [Bicategory.Strict C] in
/-- The image of a pair of cells is the composite of the two whiskered cells. -/
theorem map₂_eq {a a' : A} {b b' : B} {f f' : a ⟶ a'} {g g' : b ⟶ b'} (η : f ⟶ f')
    (θ : g ⟶ g') : HEq (F.map₂ (η ×ₘ θ : (f ×ₘ g) ⟶ (f' ×ₘ g')))
      (F.map₂ (η ×ₘ 𝟙 (𝟙 b)) ▷ F.map (𝟙 a' ×ₘ g) ≫
        F.map (f' ×ₘ 𝟙 b) ◁ F.map₂ (𝟙 (𝟙 a') ×ₘ θ)) := by
  refine HEq.trans ?_ (map₂_hcomp F _ _ (hF.2.1 f (𝟙 b) g) (hF.2.1 f' (𝟙 b) g'))
  refine map₂_congr F (Prod.ext (Category.comp_id f).symm (Category.id_comp g).symm)
    (Prod.ext (Category.comp_id f').symm (Category.id_comp g').symm) ?_
  refine (mkHom_heq (Category.comp_id f).symm (Category.comp_id f').symm
    (Category.id_comp g).symm (Category.id_comp g').symm (whiskerRight_id_heq η).symm
    (whiskerLeft_id_heq θ).symm).trans (heq_of_eq ?_)
  ext <;> simp

omit [Bicategory.Strict A] [Bicategory.Strict C] in
/-- The first whiskering carries horizontal composites of cells to horizontal composites. -/
theorem map₂_hcomp_left {a a' a'' : A} {f f' : a ⟶ a'} {g g' : a' ⟶ a''} (η : f ⟶ f')
    (θ : g ⟶ g') (b : B) :
    HEq (F.map₂ ((η ▷ g ≫ f' ◁ θ) ×ₘ 𝟙 (𝟙 b) : ((f ≫ g) ×ₘ 𝟙 b) ⟶ ((f' ≫ g') ×ₘ 𝟙 b)))
      (F.map₂ (η ×ₘ 𝟙 (𝟙 b)) ▷ F.map (g ×ₘ 𝟙 b) ≫
        F.map (f' ×ₘ 𝟙 b) ◁ F.map₂ (θ ×ₘ 𝟙 (𝟙 b))) := by
  refine HEq.trans ?_ (map₂_hcomp F _ _ (hF.2.2 f g (𝟙 b)) (hF.2.2 f' g' (𝟙 b)))
  refine map₂_congr F (Prod.ext rfl (Category.comp_id _).symm)
    (Prod.ext rfl (Category.comp_id _).symm) ?_
  refine (mkHom_heq rfl rfl (Category.comp_id _).symm (Category.comp_id _).symm HEq.rfl
    (Pasting.eqToHom_heq rfl rfl rfl rfl (heq_of_eq (Category.comp_id _).symm))).trans
    (heq_of_eq ?_)
  ext <;> simp

omit [Bicategory.Strict B] [Bicategory.Strict C] in
/-- The second whiskering carries horizontal composites of cells to horizontal composites. -/
theorem map₂_hcomp_right (a : A) {b b' b'' : B} {f f' : b ⟶ b'} {g g' : b' ⟶ b''} (η : f ⟶ f')
    (θ : g ⟶ g') :
    HEq (F.map₂ (𝟙 (𝟙 a) ×ₘ (η ▷ g ≫ f' ◁ θ) : (𝟙 a ×ₘ (f ≫ g)) ⟶ (𝟙 a ×ₘ (f' ≫ g'))))
      (F.map₂ (𝟙 (𝟙 a) ×ₘ η) ▷ F.map (𝟙 a ×ₘ g) ≫
        F.map (𝟙 a ×ₘ f') ◁ F.map₂ (𝟙 (𝟙 a) ×ₘ θ)) := by
  refine HEq.trans ?_ (map₂_hcomp F _ _ (hF.2.1 (𝟙 a) f g) (hF.2.1 (𝟙 a) f' g'))
  refine map₂_congr F (Prod.ext (Category.comp_id _).symm rfl)
    (Prod.ext (Category.comp_id _).symm rfl) ?_
  refine (mkHom_heq (Category.comp_id _).symm (Category.comp_id _).symm rfl rfl
    (Pasting.eqToHom_heq rfl rfl rfl rfl (heq_of_eq (Category.comp_id _).symm)) HEq.rfl).trans
    (heq_of_eq ?_)
  ext <;> simp

omit [Bicategory.Strict A] [Bicategory.Strict B] [Bicategory.Strict C] in
/-- The interchange cell `F(f, 1) ≫ F(1, g) ⟶ F(1, g) ≫ F(f, 1)` is the comparison cell of the
pair in which `g` comes first. -/
theorem interchange_heq {a a' : A} {b b' : B} (f : a ⟶ a') (g : b ⟶ b')
    (h : F.map ((f ×ₘ 𝟙 b) ≫ (𝟙 a' ×ₘ g)) = F.map ((𝟙 a ×ₘ g) ≫ (f ×ₘ 𝟙 b'))) :
    HEq ((F.mapComp (f ×ₘ 𝟙 b) (𝟙 a' ×ₘ g)).symm ≪≫ eqToIso h ≪≫
      F.mapComp (𝟙 a ×ₘ g) (f ×ₘ 𝟙 b')).hom (F.mapComp (𝟙 a ×ₘ g) (f ×ₘ 𝟙 b')).hom := by
  obtain ⟨e, he⟩ := hF.2.1 f (𝟙 b) g
  simp only [he, Iso.trans_hom, Iso.symm_hom, eqToIso.inv, eqToIso.hom, eqToHom_trans_assoc]
  exact eqToHom_comp_heq _ _

omit [Bicategory.Strict C] in
/-- The interchange cell is natural in both cells. -/
theorem natural {a a' : A} {b b' : B} {f f' : a ⟶ a'} {g g' : b ⟶ b'} (η : f ⟶ f')
    (θ : g ⟶ g') : HEq
      ((F.map₂ (η ×ₘ 𝟙 (𝟙 b)) ▷ F.map (𝟙 a' ×ₘ g) ≫
          F.map (f' ×ₘ 𝟙 b) ◁ F.map₂ (𝟙 (𝟙 a') ×ₘ θ)) ≫ eqToHom
        ((map_eq hF f' g').symm.trans (congrArg F.map
          (Prod.ext (Category.id_comp f').symm (Category.comp_id g').symm))) ≫
        (F.mapComp (𝟙 a ×ₘ g') (f' ×ₘ 𝟙 b')).hom)
      ((F.mapComp (𝟙 a ×ₘ g) (f ×ₘ 𝟙 b')).hom ≫
        F.map₂ (𝟙 (𝟙 a) ×ₘ θ) ▷ F.map (f ×ₘ 𝟙 b') ≫
          F.map (𝟙 a ×ₘ g') ◁ F.map₂ (η ×ₘ 𝟙 (𝟙 b'))) := by
  rw [← mapComp_natural]
  refine Pasting.vcomp_heq rfl rfl (heq_of_eq ((map_eq hF f g).symm.trans (congrArg F.map
    (Prod.ext (Category.id_comp f).symm (Category.comp_id g).symm))))
    (heq_of_eq ((map_eq hF f' g').symm.trans (congrArg F.map
      (Prod.ext (Category.id_comp f').symm (Category.comp_id g').symm)))) HEq.rfl ?_
    (eqToHom_comp_heq _ _)
  refine (map₂_eq hF η θ).symm.trans ?_
  refine map₂_congr F (Prod.ext (Category.id_comp f).symm (Category.comp_id g).symm)
    (Prod.ext (Category.id_comp f').symm (Category.comp_id g').symm) ?_
  refine (mkHom_heq (Category.id_comp f).symm (Category.id_comp f').symm
    (Category.comp_id g).symm (Category.comp_id g').symm (whiskerLeft_id_heq η).symm
    (whiskerRight_id_heq θ).symm).trans (heq_of_eq ?_)
  ext <;> simp

/-- The comparison cell of `g` and a composite `f ≫ f'` is the paste of those of `g` with the
factors. -/
theorem comp_left {a a' a'' : A} {b b' : B} (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b') :
    HEq (F.mapComp (𝟙 a ×ₘ g) ((f ≫ f') ×ₘ 𝟙 b')).hom
      (F.map (f ×ₘ 𝟙 b) ◁ (F.mapComp (𝟙 a' ×ₘ g) (f' ×ₘ 𝟙 b')).hom ≫
        eqToHom (Category.assoc _ _ _).symm ≫
        (eqToHom ((map_eq hF f g).symm.trans (congrArg F.map
          (Prod.ext (Category.id_comp f).symm (Category.comp_id g).symm))) ≫
          (F.mapComp (𝟙 a ×ₘ g) (f ×ₘ 𝟙 b')).hom) ▷ F.map (f' ×ₘ 𝟙 b')) := by
  obtain ⟨eA, hA⟩ := hF.2.2 f f' (𝟙 b')
  obtain ⟨eB, hB⟩ := hF.2.1 f (𝟙 b) g
  obtain ⟨eC, hC⟩ := hF.2.2 f f' g
  have k₁ := mapComp_cocycle F (𝟙 a ×ₘ g) (f ×ₘ 𝟙 b') (f' ×ₘ 𝟙 b')
  have k₂ := mapComp_cocycle F (f ×ₘ 𝟙 b) (𝟙 a' ×ₘ g) (f' ×ₘ 𝟙 b')
  rw [hA] at k₁
  rw [hB] at k₂
  have hQ : (𝟙 a' ×ₘ g) ≫ (f' ×ₘ 𝟙 b') = f' ×ₘ g :=
    Prod.ext (Category.id_comp _) (Category.comp_id _)
  have hP : (𝟙 a ×ₘ g) ≫ (f ×ₘ 𝟙 b') = (f ×ₘ 𝟙 b) ≫ (𝟙 a' ×ₘ g) :=
    Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  simp only [eqToIso.hom, eqToHom_whiskerRight, whiskerLeft_eqToHom] at k₁ k₂
  -- the cell of the middle pair, from the second law
  have k₃ : HEq (F.mapComp ((f ×ₘ 𝟙 b) ≫ (𝟙 a' ×ₘ g)) (f' ×ₘ 𝟙 b')).hom
      (F.map (f ×ₘ 𝟙 b) ◁ (F.mapComp (𝟙 a' ×ₘ g) (f' ×ₘ 𝟙 b')).hom) := by
    refine (comp_eqToHom_heq _ _).symm.trans (k₂.trans ?_)
    obtain ⟨eQ, hQ'⟩ : ∃ e, F.mapComp (f ×ₘ 𝟙 b) ((𝟙 a' ×ₘ g) ≫ (f' ×ₘ 𝟙 b')) = eqToIso e := by
      rw [hQ]; exact ⟨eC, hC⟩
    rw [hQ']
    exact eqToHom_comp_heq _ eQ
  have k₄ := (mapComp_congr F hP rfl).trans k₃
  refine (mapComp_congr F rfl (show ((f ≫ f') ×ₘ 𝟙 b') = (f ×ₘ 𝟙 b') ≫ (f' ×ₘ 𝟙 b') from
    Prod.ext rfl (Category.comp_id _).symm)).trans ?_
  refine ((comp_eqToHom_heq _ _).symm.trans k₁.symm).trans ?_
  simp only [comp_whiskerRight, eqToHom_whiskerRight, eqToHom_trans_assoc]
  rw [← Category.assoc]
  refine Pasting.vcomp_heq rfl rfl (heq_of_eq ?_) HEq.rfl HEq.rfl
    (k₄.trans (comp_eqToHom_heq _ _).symm) HEq.rfl
  rw [hP, hQ, ← eC]
  refine congrArg F.map ?_
  rw [Category.assoc, hQ]

/-- The comparison cell of a composite `g ≫ g'` and `f` is the paste of those of the factors with
`f`. -/
theorem comp_right {a a' : A} {b b' b'' : B} (f : a ⟶ a') (g : b ⟶ b') (g' : b' ⟶ b'') :
    HEq (F.mapComp (𝟙 a ×ₘ (g ≫ g')) (f ×ₘ 𝟙 b'')).hom
      ((eqToHom ((map_eq hF f g).symm.trans (congrArg F.map
          (Prod.ext (Category.id_comp f).symm (Category.comp_id g).symm))) ≫
          (F.mapComp (𝟙 a ×ₘ g) (f ×ₘ 𝟙 b')).hom) ▷ F.map (𝟙 a' ×ₘ g') ≫
        eqToHom (Category.assoc _ _ _) ≫
        F.map (𝟙 a ×ₘ g) ◁ (eqToHom ((map_eq hF f g').symm.trans (congrArg F.map
          (Prod.ext (Category.id_comp f).symm (Category.comp_id g').symm))) ≫
          (F.mapComp (𝟙 a ×ₘ g') (f ×ₘ 𝟙 b'')).hom)) := by
  obtain ⟨eA, hA⟩ := hF.2.1 f (𝟙 b') g'
  obtain ⟨eB, hB⟩ := hF.2.1 (𝟙 a) g g'
  obtain ⟨eC, hC⟩ := hF.2.1 f g g'
  have k₁ := mapComp_cocycle F (𝟙 a ×ₘ g) (f ×ₘ 𝟙 b') (𝟙 a' ×ₘ g')
  have k₂ := mapComp_cocycle F (𝟙 a ×ₘ g) (𝟙 a ×ₘ g') (f ×ₘ 𝟙 b'')
  rw [hA] at k₁
  rw [hB] at k₂
  have hL : (𝟙 a ×ₘ g) ≫ (f ×ₘ 𝟙 b') = f ×ₘ g :=
    Prod.ext (Category.id_comp _) (Category.comp_id _)
  have hM : (f ×ₘ 𝟙 b') ≫ (𝟙 a' ×ₘ g') = (𝟙 a ×ₘ g') ≫ (f ×ₘ 𝟙 b'') :=
    Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  simp only [eqToIso.hom, eqToHom_whiskerRight, whiskerLeft_eqToHom] at k₁ k₂
  -- the cell of `g` and the pair of `f` and `g'`, from the first law
  obtain ⟨eL, hL'⟩ : ∃ e, F.mapComp ((𝟙 a ×ₘ g) ≫ (f ×ₘ 𝟙 b')) (𝟙 a' ×ₘ g') = eqToIso e := by
    rw [hL]; exact ⟨eC, hC⟩
  rw [hL'] at k₁
  have k₃ := ((comp_eqToHom_heq _ _).symm.trans k₁.symm).trans (eqToHom_comp_heq _ eL)
  have k₄ := (mapComp_congr F rfl hM.symm).trans k₃
  refine (mapComp_congr F (show (𝟙 a ×ₘ (g ≫ g')) = (𝟙 a ×ₘ g) ≫ (𝟙 a ×ₘ g') from
    Prod.ext (Category.comp_id _).symm rfl) rfl).trans ?_
  refine ((comp_eqToHom_heq _ _).symm.trans k₂).trans ?_
  simp only [comp_whiskerRight, eqToHom_whiskerRight, whiskerLeft_comp, whiskerLeft_eqToHom,
    Category.assoc, eqToHom_trans_assoc]
  refine HEq.trans ?_ (eqToHom_comp_heq _ _).symm
  rw [← Category.assoc ((F.mapComp (𝟙 a ×ₘ g) (f ×ₘ 𝟙 b')).hom ▷ _)]
  exact Pasting.vcomp_heq rfl rfl (heq_of_eq (by rw [← eL, Category.assoc, hM]))
    HEq.rfl HEq.rfl (k₄.trans (comp_eqToHom_heq _ _).symm) HEq.rfl

end FurtherTheory.Cubical
