/-
Associativity of composition read through a free pair of 1-morphisms.
-/
import Canon.Lemmas.FusionFieldTheory.Spherical.Coherence.Tensorator
import Mathlib.CategoryTheory.Bicategory.End

/-!
# The associator is determined by the composition functors

Let `B` and `B'` be bicategories, with functors `F` between endomorphisms of two objects and `G`
between 1-morphisms out of them, compatible with composition up to natural isomorphisms `κ`, with
no coherence assumed. Two 1-morphisms `P, Q` out of the object, on which endomorphisms act fully
faithfully, and a 2-morphism `u : P ⟶ A ≫ Q` force the hexagon of associativity at `A`, with one
tensorator read at `P` and the other at `Q`; if maps to `A` separate morphisms, the functor `F`
is then monoidal: the two associators agree.
-/

namespace FusionFieldTheory.Coherence

open CategoryTheory Bicategory

variable {B B' : Type*} [Bicategory B] [Bicategory B'] {x y : B} {x' y' : B'}
  {F : (x ⟶ x) ⥤ (x' ⟶ x')} {G : (x ⟶ y) ⥤ (x' ⟶ y')}
  (κ : ∀ a m, F.obj a ≫ G.obj m ≅ G.obj (a ≫ m))

/-- The comparison of a triple composite, first bracketed to the right. -/
def tripleComparison (a b : x ⟶ x) (m : x ⟶ y) :
    (F.obj a ≫ F.obj b) ≫ G.obj m ≅ G.obj ((a ≫ b) ≫ m) :=
  α_ _ _ _ ≪≫ whiskerLeftIso (F.obj a) (κ b m) ≪≫ κ a (b ≫ m) ≪≫ G.mapIso (α_ a b m).symm

variable {P : x ⟶ y} (hP : ∀ c d : x' ⟶ x', Function.Bijective fun f : c ⟶ d => f ▷ G.obj P)

/-- The tensorator of `F` that the comparison of a triple composite at the free 1-morphism `P`
gives. -/
noncomputable def tensorator (a b : x ⟶ x) : F.obj a ≫ F.obj b ≅ F.obj (a ≫ b) where
  hom := Function.surjInv (hP _ _).2 (tripleComparison κ a b P ≪≫ (κ (a ≫ b) P).symm).hom
  inv := Function.surjInv (hP _ _).2 (tripleComparison κ a b P ≪≫ (κ (a ≫ b) P).symm).inv
  hom_inv_id := (hP _ _).1 (by
    have h1 := Function.surjInv_eq (hP _ _).2 (tripleComparison κ a b P ≪≫ (κ (a ≫ b) P).symm).hom
    have h2 := Function.surjInv_eq (hP _ _).2 (tripleComparison κ a b P ≪≫ (κ (a ≫ b) P).symm).inv
    dsimp only at h1 h2 ⊢
    rw [comp_whiskerRight, h1, h2, Iso.hom_inv_id, id_whiskerRight])
  inv_hom_id := (hP _ _).1 (by
    have h1 := Function.surjInv_eq (hP _ _).2 (tripleComparison κ a b P ≪≫ (κ (a ≫ b) P).symm).hom
    have h2 := Function.surjInv_eq (hP _ _).2 (tripleComparison κ a b P ≪≫ (κ (a ≫ b) P).symm).inv
    dsimp only at h1 h2 ⊢
    rw [comp_whiskerRight, h1, h2, Iso.inv_hom_id, id_whiskerRight])

/-- The defining property of the tensorator. -/
theorem tensorator_whiskerRight (a b : x ⟶ x) :
    (tensorator κ hP a b).hom ▷ G.obj P ≫ (κ (a ≫ b) P).hom = (tripleComparison κ a b P).hom := by
  have h : (tensorator κ hP a b).hom ▷ G.obj P =
      (tripleComparison κ a b P ≪≫ (κ (a ≫ b) P).symm).hom :=
    Function.surjInv_eq (hP _ _).2 (tripleComparison κ a b P ≪≫ (κ (a ≫ b) P).symm).hom
  rw [h]
  simp

variable (hκl : ∀ {a a' : x ⟶ x} (f : a ⟶ a') (m : x ⟶ y),
    F.map f ▷ G.obj m ≫ (κ a' m).hom = (κ a m).hom ≫ G.map (f ▷ m))
  (hκr : ∀ (a : x ⟶ x) {m m' : x ⟶ y} (g : m ⟶ m'),
    F.obj a ◁ G.map g ≫ (κ a m').hom = (κ a m).hom ≫ G.map (a ◁ g))

include hκr in
/-- The comparison of a triple composite is natural in the last variable. -/
theorem tripleComparison_naturality (a b : x ⟶ x) {m m' : x ⟶ y} (g : m ⟶ m') :
    (F.obj a ≫ F.obj b) ◁ G.map g ≫ (tripleComparison κ a b m').hom =
      (tripleComparison κ a b m).hom ≫ G.map ((a ≫ b) ◁ g) := by
  simp only [tripleComparison, Iso.trans_hom, whiskerLeftIso_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc]
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, hκr, whiskerLeft_comp_assoc,
    reassoc_of% (hκr a (b ◁ g)), ← G.map_comp, ← G.map_comp, associator_inv_naturality_right]

include hκl hκr in
/-- The tensorator is natural in the second variable. -/
theorem tensorator_naturality_right (a : x ⟶ x) {b b' : x ⟶ x} (g : b ⟶ b') :
    F.obj a ◁ F.map g ≫ (tensorator κ hP a b').hom =
      (tensorator κ hP a b).hom ≫ F.map (a ◁ g) := by
  refine (hP _ _).1 ?_
  dsimp only
  rw [comp_whiskerRight, comp_whiskerRight, ← cancel_mono (κ _ P).hom, Category.assoc,
    Category.assoc, tensorator_whiskerRight, hκl, reassoc_of% (tensorator_whiskerRight κ hP a b)]
  simp only [tripleComparison, Iso.trans_hom, whiskerLeftIso_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, hκl, whiskerLeft_comp_assoc,
    reassoc_of% (hκr a (g ▷ P)), ← G.map_comp, ← G.map_comp, associator_inv_naturality_middle]

include hκl in
/-- The tensorator is natural in the first variable. -/
theorem tensorator_naturality_left {a a' : x ⟶ x} (f : a ⟶ a') (b : x ⟶ x) :
    F.map f ▷ F.obj b ≫ (tensorator κ hP a' b).hom =
      (tensorator κ hP a b).hom ≫ F.map (f ▷ b) := by
  refine (hP _ _).1 ?_
  dsimp only
  rw [comp_whiskerRight, comp_whiskerRight, ← cancel_mono (κ _ P).hom, Category.assoc,
    Category.assoc, tensorator_whiskerRight, hκl, reassoc_of% (tensorator_whiskerRight κ hP a b)]
  simp only [tripleComparison, Iso.trans_hom, whiskerLeftIso_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, reassoc_of% (hκl f (b ≫ P)),
    ← G.map_comp, ← G.map_comp, associator_inv_naturality_left]

variable {Q : x ⟶ y} (hQ : ∀ c d : x' ⟶ x', Function.Bijective fun f : c ⟶ d => f ▷ G.obj Q)

include hP hQ hκl hκr in
/-- A 2-morphism `u : P ⟶ A ≫ Q` whose whiskerings separate morphisms forces the mixed hexagon
at `A`. -/
theorem mixed_hexagon {A : x ⟶ x} (u : P ⟶ A ≫ Q)
    (hu : ∀ c z : x' ⟶ x', Function.Injective fun f : c ≫ F.obj A ⟶ z =>
      c ◁ (G.map u ≫ (κ A Q).inv) ≫ (α_ c (F.obj A) (G.obj Q)).inv ≫ f ▷ G.obj Q)
    (a b : x ⟶ x) :
    (tensorator κ hP a b).hom ▷ F.obj A ≫ (tensorator κ hQ (a ≫ b) A).hom ≫
        F.map (α_ a b A).hom =
      (α_ (F.obj a) (F.obj b) (F.obj A)).hom ≫ F.obj a ◁ (tensorator κ hQ b A).hom ≫
        (tensorator κ hQ a (b ≫ A)).hom := by
  -- the comparison at `A ≫ Q`, through the tensorator at `Q`
  have hAQ : ∀ c : x ⟶ x, F.obj c ◁ (κ A Q).hom ≫ (κ c (A ≫ Q)).hom =
      (α_ (F.obj c) (F.obj A) (G.obj Q)).inv ≫ (tensorator κ hQ c A).hom ▷ G.obj Q ≫
        (κ (c ≫ A) Q).hom ≫ G.map (α_ c A Q).hom := by
    intro c
    rw [reassoc_of% (tensorator_whiskerRight κ hQ c A)]
    simp [tripleComparison, ← G.map_comp]
  have main : (F.obj a ≫ F.obj b) ◁ G.map u ≫
        (tensorator κ hP a b).hom ▷ G.obj (A ≫ Q) ≫ (κ (a ≫ b) (A ≫ Q)).hom =
      (F.obj a ≫ F.obj b) ◁ G.map u ≫ (tripleComparison κ a b (A ≫ Q)).hom := by
    rw [whisker_exchange_assoc, hκr, reassoc_of% (tensorator_whiskerRight κ hP a b),
      tripleComparison_naturality κ hκr]
  refine hu _ _ ?_
  dsimp only
  rw [← cancel_mono (κ (a ≫ b ≫ A) Q).hom]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [hκl, ← cancel_mono (G.map ((α_ a b A).inv ▷ Q ≫ (α_ (a ≫ b) A Q).hom))]
  simp only [Category.assoc, ← G.map_comp, hom_inv_whiskerRight_assoc]
  refine Eq.trans ?_ (Eq.trans main ?_)
  · congr 1
    rw [← associator_inv_naturality_left_assoc, ← hAQ, ← whisker_exchange_assoc,
      whiskerLeft_inv_hom_assoc]
  · congr 1
    simp only [tripleComparison, Iso.trans_hom, whiskerLeftIso_hom, Functor.mapIso_hom,
      Iso.symm_hom]
    have h1 : F.obj b ◁ (κ A Q).inv ≫ (α_ (F.obj b) (F.obj A) (G.obj Q)).inv ≫
        (tensorator κ hQ b A).hom ▷ G.obj Q ≫ (κ (b ≫ A) Q).hom ≫ G.map (α_ b A Q).hom =
          (κ b (A ≫ Q)).hom := by
      rw [← hAQ, whiskerLeft_inv_hom_assoc]
    have h2 : F.obj a ◁ (κ (b ≫ A) Q).hom ≫ (κ a ((b ≫ A) ≫ Q)).hom =
        (α_ _ _ _).inv ≫ (tensorator κ hQ a (b ≫ A)).hom ▷ G.obj Q ≫ (κ (a ≫ b ≫ A) Q).hom ≫
          G.map (α_ a (b ≫ A) Q).hom := by
      rw [reassoc_of% (tensorator_whiskerRight κ hQ a (b ≫ A))]
      simp [tripleComparison, ← G.map_comp]
    rw [← h1]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% (hκr a (α_ b A Q).hom), reassoc_of% h2]
    simp only [← G.map_comp]
    rw [← associator_naturality_right_assoc, associator_inv_naturality_middle_assoc]
    simp

include hP hQ hκl hκr in
/-- If moreover maps into `A` separate morphisms into the values of `F`, then `F` is monoidal:
the associators of the two composition laws agree. -/
theorem exists_monoidal {A : x ⟶ x} (u : P ⟶ A ≫ Q)
    (hu : ∀ c z : x' ⟶ x', Function.Injective fun f : c ≫ F.obj A ⟶ z =>
      c ◁ (G.map u ≫ (κ A Q).inv) ≫ (α_ c (F.obj A) (G.obj Q)).inv ≫ f ▷ G.obj Q)
    (hA : ∀ (a b c : x ⟶ x) (z : x' ⟶ x') (g h : z ⟶ F.obj (a ≫ b ≫ c)),
      (∀ s : c ⟶ A, g ≫ F.map (a ◁ b ◁ s) = h ≫ F.map (a ◁ b ◁ s)) → g = h)
    (ι : 𝟙 x' ≅ F.obj (𝟙 x)) :
    Nonempty (Functor.Monoidal (F : EndMonoidal x ⥤ EndMonoidal x')) := by
  have H : ∀ a b c : x ⟶ x,
      (tensorator κ hP a b).hom ▷ F.obj c ≫ (tensorator κ hQ (a ≫ b) c).hom ≫
          F.map (α_ a b c).hom =
        (α_ (F.obj a) (F.obj b) (F.obj c)).hom ≫ F.obj a ◁ (tensorator κ hQ b c).hom ≫
          (tensorator κ hQ a (b ≫ c)).hom := by
    intro a b c
    refine hA a b c _ _ _ fun s => ?_
    have h := (F.obj a ≫ F.obj b) ◁ F.map s ≫=
      mixed_hexagon κ hP hκl hκr hQ u hu a b
    rw [whisker_exchange_assoc, reassoc_of% (tensorator_naturality_right κ hQ hκl hκr (a ≫ b) s),
      ← F.map_comp, associator_naturality_right, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc, tensorator_naturality_right κ hQ hκl hκr b s,
      whiskerLeft_comp_assoc, tensorator_naturality_right κ hQ hκl hκr a (b ◁ s),
      F.map_comp] at h
    simpa only [Category.assoc] using h
  obtain ⟨h, -⟩ := exists_monoidal_of_mixed (C := EndMonoidal x) (D := EndMonoidal x') (F := F) ι
    (fun a b => tensorator κ hQ a b) (fun a b => tensorator κ hP a b)
    (fun a _ _ g => tensorator_naturality_right κ hQ hκl hκr a g)
    (fun f b => tensorator_naturality_left κ hQ hκl f b) H
  exact ⟨h⟩

end FusionFieldTheory.Coherence
