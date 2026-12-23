/-
Word-reversing maps of graded bicategories on the completed categories of shifted 1-morphisms.
-/
import Canon.Lemmas.Bicategory.Hcomp
import Canon.Bicategory.Shifted
import Canon.Lemmas.FoamCategories.Invariance.SingleEntry
import Mathlib.CategoryTheory.Idempotents.FunctorExtension
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Graded maps that reverse horizontal composition

A map between graded bicategories that reverses 1-morphisms and horizontal composition and keeps
vertical composition and degrees gives additive functors on the completed categories of shifted
1-morphisms, keeping the shifts (`FoamCat.GradedMirror.completed`).  They send a composite to the
composite of the images in the other order, naturally in both factors
(`FoamCat.GradedMirror.completedComp`, `FoamCat.GradedMirror.completed_map_karCompMap`).
-/

universe w v u u'

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Idempotents

open scoped Bicategory

namespace FoamCat

variable (B : Type u) [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  (B' : Type u') [Bicategory.{w, v} B'] [∀ a b : B', Preadditive (a ⟶ b)] [Grading B']

/-- A map between graded bicategories that reverses horizontal composition, keeps vertical
composition and keeps degrees. -/
structure GradedMirror where
  /-- The map on objects. -/
  obj : B → B'
  /-- The map on 1-morphisms. -/
  hom : ∀ {a b : B}, (a ⟶ b) → (obj b ⟶ obj a)
  /-- Composites go to composites in the opposite order. -/
  hom_comp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), hom (f ≫ g) = hom g ≫ hom f
  /-- The map on 2-morphisms. -/
  map : ∀ {a b : B} {f g : a ⟶ b}, (f ⟶ g) →+ (hom f ⟶ hom g)
  /-- Identities are kept. -/
  map_id : ∀ {a b : B} (f : a ⟶ b), map (𝟙 f) = 𝟙 (hom f)
  /-- Vertical composition is kept. -/
  map_comp : ∀ {a b : B} {f g h : a ⟶ b} (x : f ⟶ g) (y : g ⟶ h),
    map (x ≫ y) = map x ≫ map y
  /-- Left whiskering becomes right whiskering. -/
  map_whiskerLeft : ∀ {a b c : B} (p : a ⟶ b) {f g : b ⟶ c} (x : f ⟶ g),
    map (p ◁ x) = eqToHom (hom_comp p f) ≫ (map x ▷ hom p) ≫ eqToHom (hom_comp p g).symm
  /-- Right whiskering becomes left whiskering. -/
  map_whiskerRight : ∀ {a b c : B} {f g : a ⟶ b} (x : f ⟶ g) (p : b ⟶ c),
    map (x ▷ p) = eqToHom (hom_comp f p) ≫ (hom p ◁ map x) ≫ eqToHom (hom_comp g p).symm
  /-- Degrees are kept. -/
  map_mem : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} {x : f ⟶ g},
    x ∈ Grading.deg f g n → map x ∈ Grading.deg (hom f) (hom g) n

/-- The underlying 2-morphism of one coming from an equality of shifted 1-morphisms. -/
theorem shifted_eqToHom_val {a b : Shifted B} {x y : a ⟶ b} (e : x = y) :
    (eqToHom e : x ⟶ y).1 = eqToHom (congrArg Shifted.Hom.hom e) := by
  subst e
  rfl

variable {B B'}

namespace GradedMirror

variable (S : GradedMirror B B')

/-- A horizontal composite goes to the horizontal composite in the opposite order. -/
theorem map_hcomp {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (x : f ⟶ f') (y : g ⟶ g') :
    S.map (hcomp₂B x y) = eqToHom (S.hom_comp f g) ≫ hcomp₂B (S.map y) (S.map x) ≫
      eqToHom (S.hom_comp f' g').symm := by
  simp only [hcomp₂B, S.map_comp, S.map_whiskerRight, S.map_whiskerLeft, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← whisker_exchange_assoc]

/-- The functor on shifted 1-morphisms: the shifts are kept. -/
noncomputable def shifted (a b : Shifted B) :
    (a ⟶ b) ⥤ ((Shifted.mk (S.obj b.as) : Shifted B') ⟶ Shifted.mk (S.obj a.as)) where
  obj f := Shifted.Hom.mk (S.hom f.hom) f.shift
  map x := ⟨S.map x.1, S.map_mem x.2⟩
  map_id _ := Subtype.ext (S.map_id _)
  map_comp _ _ := Subtype.ext (S.map_comp _ _)

instance shifted_additive (a b : Shifted B) : (S.shifted a b).Additive where
  map_add := Subtype.ext (map_add S.map _ _)

instance mapMat_shifted_additive (a b : Shifted B) : (S.shifted a b).mapMat_.Additive where
  map_add := by
    intros
    ext i j
    exact (S.shifted a b).map_add

/-- The functor on the completed category of shifted 1-morphisms. -/
noncomputable def completed (a b : Shifted B) :
    Karoubi (Mat_ (a ⟶ b)) ⥤
      Karoubi (Mat_ ((Shifted.mk (S.obj b.as) : Shifted B') ⟶ Shifted.mk (S.obj a.as))) :=
  (functorExtension₂ _ _).obj (S.shifted a b).mapMat_

instance completed_additive (a b : Shifted B) : (S.completed a b).Additive where
  map_add {P Q φ ψ} := by
    ext : 1
    exact (S.shifted a b).mapMat_.map_add

variable {a b c : Shifted B}

/-- The image of a composite of shifted 1-morphisms. -/
theorem shifted_obj_comp (f : a ⟶ b) (g : b ⟶ c) :
    (S.shifted a c).obj (f ≫ g) = (S.shifted b c).obj g ≫ (S.shifted a b).obj f :=
  Shifted.Hom.ext (S.hom_comp f.hom g.hom) (add_comm f.shift g.shift)

/-- The shifted functor on a horizontal composite. -/
theorem shifted_map_hcomp {f f' : a ⟶ b} {g g' : b ⟶ c} (x : f ⟶ f') (y : g ⟶ g') :
    (S.shifted a c).map (hcomp₂B x y) ≫ eqToHom (S.shifted_obj_comp f' g') =
      eqToHom (S.shifted_obj_comp f g) ≫
        hcomp₂B ((S.shifted b c).map y) ((S.shifted a b).map x) := by
  refine Subtype.ext ?_
  show S.map (hcomp₂B x.1 y.1) ≫ (eqToHom (S.shifted_obj_comp f' g')).1 =
    (eqToHom (S.shifted_obj_comp f g)).1 ≫ hcomp₂B (S.map y.1) (S.map x.1)
  rw [shifted_eqToHom_val, shifted_eqToHom_val, S.map_hcomp]
  erw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rfl

variable {M M' M'' : Mat_ (a ⟶ b)} {N N' N'' : Mat_ (b ⟶ c)}

/-- The image of `matCompMap f g` seen in the composite of the images in the opposite order. -/
noncomputable def swapMap (f : M ⟶ M') (g : N ⟶ N') :
    (S.shifted a c).mapMat_.obj (matComp M N) ⟶
      matComp ((S.shifted b c).mapMat_.obj N') ((S.shifted a b).mapMat_.obj M') :=
  fun x y => eqToHom (S.shifted_obj_comp (M.X x.1) (N.X x.2)) ≫
    hcomp₂B ((S.shifted b c).map (g x.2 y.1)) ((S.shifted a b).map (f x.1 y.2))

/-- The other direction of `swapMap`. -/
noncomputable def swapInvMap (f : M ⟶ M') (g : N ⟶ N') :
    matComp ((S.shifted b c).mapMat_.obj N) ((S.shifted a b).mapMat_.obj M) ⟶
      (S.shifted a c).mapMat_.obj (matComp M' N') :=
  fun x y => hcomp₂B ((S.shifted b c).map (g x.1 y.2)) ((S.shifted a b).map (f x.2 y.1)) ≫
    eqToHom (S.shifted_obj_comp (M'.X y.1) (N'.X y.2)).symm

/-- The image of a product followed by a swap is one swap of the composites. -/
theorem map_matCompMap_swapMap (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N') (g' : N' ⟶ N'') :
    (S.shifted a c).mapMat_.map (matCompMap f g) ≫ S.swapMap f' g' =
      S.swapMap (f ≫ f') (g ≫ g') := by
  ext x y
  show (∑ z : M'.ι × N'.ι, (S.shifted a c).map (hcomp₂B (f x.1 z.1) (g x.2 z.2)) ≫
      (eqToHom (S.shifted_obj_comp (M'.X z.1) (N'.X z.2)) ≫
        hcomp₂B ((S.shifted b c).map (g' z.2 y.1)) ((S.shifted a b).map (f' z.1 y.2)))) =
    eqToHom (S.shifted_obj_comp (M.X x.1) (N.X x.2)) ≫
      hcomp₂B ((S.shifted b c).map (∑ q, g x.2 q ≫ g' q y.1))
        ((S.shifted a b).map (∑ p, f x.1 p ≫ f' p y.2))
  simp only [Functor.map_sum, hcomp₂_sum_left (B := Shifted B'),
    hcomp₂_sum_right (B := Shifted B'), Preadditive.comp_sum, Functor.map_comp]
  refine (Fintype.sum_prod_type_right _).trans
    (Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_)
  rw [hcomp₂_comp, ← Category.assoc, ← Category.assoc, ← S.shifted_map_hcomp]

/-- A swap followed by a product of images is one swap of the composites. -/
theorem swapMap_matCompMap (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N') (g' : N' ⟶ N'') :
    S.swapMap f g ≫ matCompMap ((S.shifted b c).mapMat_.map g') ((S.shifted a b).mapMat_.map f') =
      S.swapMap (f ≫ f') (g ≫ g') := by
  ext x y
  show (∑ z : N'.ι × M'.ι, (eqToHom (S.shifted_obj_comp (M.X x.1) (N.X x.2)) ≫
      hcomp₂B ((S.shifted b c).map (g x.2 z.1)) ((S.shifted a b).map (f x.1 z.2))) ≫
        hcomp₂B ((S.shifted b c).map (g' z.1 y.1)) ((S.shifted a b).map (f' z.2 y.2))) =
    eqToHom (S.shifted_obj_comp (M.X x.1) (N.X x.2)) ≫
      hcomp₂B ((S.shifted b c).map (∑ q, g x.2 q ≫ g' q y.1))
        ((S.shifted a b).map (∑ p, f x.1 p ≫ f' p y.2))
  simp only [Functor.map_sum, hcomp₂_sum_left (B := Shifted B'),
    hcomp₂_sum_right (B := Shifted B'), Preadditive.comp_sum, Functor.map_comp]
  refine (Fintype.sum_prod_type _).trans
    (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_)
  rw [hcomp₂_comp, Category.assoc]

/-- A product of images followed by the inverse swap is one inverse swap of the composites. -/
theorem matCompMap_swapInvMap (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N') (g' : N' ⟶ N'') :
    matCompMap ((S.shifted b c).mapMat_.map g) ((S.shifted a b).mapMat_.map f) ≫
        S.swapInvMap f' g' = S.swapInvMap (f ≫ f') (g ≫ g') := by
  ext x y
  show (∑ z : N'.ι × M'.ι,
      hcomp₂B ((S.shifted b c).map (g x.1 z.1)) ((S.shifted a b).map (f x.2 z.2)) ≫
        (hcomp₂B ((S.shifted b c).map (g' z.1 y.2)) ((S.shifted a b).map (f' z.2 y.1)) ≫
          eqToHom (S.shifted_obj_comp (M''.X y.1) (N''.X y.2)).symm)) =
    hcomp₂B ((S.shifted b c).map (∑ q, g x.1 q ≫ g' q y.2))
        ((S.shifted a b).map (∑ p, f x.2 p ≫ f' p y.1)) ≫
      eqToHom (S.shifted_obj_comp (M''.X y.1) (N''.X y.2)).symm
  simp only [Functor.map_sum, hcomp₂_sum_left (B := Shifted B'),
    hcomp₂_sum_right (B := Shifted B'), Preadditive.sum_comp, Functor.map_comp]
  refine (Fintype.sum_prod_type _).trans
    (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_)
  rw [hcomp₂_comp, Category.assoc]

/-- The shifted functor on a horizontal composite, with the comparisons on the outside. -/
theorem shifted_map_hcomp' {f f' : a ⟶ b} {g g' : b ⟶ c} (x : f ⟶ f') (y : g ⟶ g') :
    (S.shifted a c).map (hcomp₂B x y) = eqToHom (S.shifted_obj_comp f g) ≫
      hcomp₂B ((S.shifted b c).map y) ((S.shifted a b).map x) ≫
        eqToHom (S.shifted_obj_comp f' g').symm := by
  rw [← Category.assoc, ← S.shifted_map_hcomp, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

/-- The inverse swap followed by the image of a product is one inverse swap of the composites. -/
theorem swapInvMap_map_matCompMap (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N') (g' : N' ⟶ N'') :
    S.swapInvMap f g ≫ (S.shifted a c).mapMat_.map (matCompMap f' g') =
      S.swapInvMap (f ≫ f') (g ≫ g') := by
  ext x y
  show (∑ z : M'.ι × N'.ι,
      (hcomp₂B ((S.shifted b c).map (g x.1 z.2)) ((S.shifted a b).map (f x.2 z.1)) ≫
        eqToHom (S.shifted_obj_comp (M'.X z.1) (N'.X z.2)).symm) ≫
          (S.shifted a c).map (hcomp₂B (f' z.1 y.1) (g' z.2 y.2))) =
    hcomp₂B ((S.shifted b c).map (∑ q, g x.1 q ≫ g' q y.2))
        ((S.shifted a b).map (∑ p, f x.2 p ≫ f' p y.1)) ≫
      eqToHom (S.shifted_obj_comp (M''.X y.1) (N''.X y.2)).symm
  simp only [Functor.map_sum, hcomp₂_sum_left (B := Shifted B'),
    hcomp₂_sum_right (B := Shifted B'), Preadditive.sum_comp, Functor.map_comp]
  refine (Fintype.sum_prod_type_right _).trans
    (Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_)
  rw [S.shifted_map_hcomp', hcomp₂_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- A swap followed by the inverse swap is the image of the product of the composites. -/
theorem swapMap_swapInvMap (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N') (g' : N' ⟶ N'') :
    S.swapMap f g ≫ S.swapInvMap f' g' =
      (S.shifted a c).mapMat_.map (matCompMap (f ≫ f') (g ≫ g')) := by
  ext x y
  show (∑ z : N'.ι × M'.ι, (eqToHom (S.shifted_obj_comp (M.X x.1) (N.X x.2)) ≫
      hcomp₂B ((S.shifted b c).map (g x.2 z.1)) ((S.shifted a b).map (f x.1 z.2))) ≫
        (hcomp₂B ((S.shifted b c).map (g' z.1 y.2)) ((S.shifted a b).map (f' z.2 y.1)) ≫
          eqToHom (S.shifted_obj_comp (M''.X y.1) (N''.X y.2)).symm)) =
    (S.shifted a c).map (hcomp₂B (∑ p, f x.1 p ≫ f' p y.1) (∑ q, g x.2 q ≫ g' q y.2))
  rw [S.shifted_map_hcomp']
  simp only [Functor.map_sum, hcomp₂_sum_left (B := Shifted B'),
    hcomp₂_sum_right (B := Shifted B'), Preadditive.comp_sum, Preadditive.sum_comp,
    Functor.map_comp]
  refine (Fintype.sum_prod_type _).trans
    (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_)
  rw [hcomp₂_comp]
  simp only [Category.assoc]

/-- The inverse swap followed by a swap is the product of the images of the composites. -/
theorem swapInvMap_swapMap (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N') (g' : N' ⟶ N'') :
    S.swapInvMap f g ≫ S.swapMap f' g' =
      matCompMap ((S.shifted b c).mapMat_.map (g ≫ g'))
        ((S.shifted a b).mapMat_.map (f ≫ f')) := by
  ext x y
  show (∑ z : M'.ι × N'.ι,
      (hcomp₂B ((S.shifted b c).map (g x.1 z.2)) ((S.shifted a b).map (f x.2 z.1)) ≫
        eqToHom (S.shifted_obj_comp (M'.X z.1) (N'.X z.2)).symm) ≫
          (eqToHom (S.shifted_obj_comp (M'.X z.1) (N'.X z.2)) ≫
            hcomp₂B ((S.shifted b c).map (g' z.2 y.1)) ((S.shifted a b).map (f' z.1 y.2)))) =
    hcomp₂B ((S.shifted b c).map (∑ q, g x.1 q ≫ g' q y.1))
      ((S.shifted a b).map (∑ p, f x.2 p ≫ f' p y.2))
  simp only [Functor.map_sum, hcomp₂_sum_left (B := Shifted B'),
    hcomp₂_sum_right (B := Shifted B'), Functor.map_comp]
  refine (Fintype.sum_prod_type_right _).trans
    (Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_)
  rw [hcomp₂_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The image of a composite is the composite of the images in the opposite order. -/
noncomputable def completedComp (P : Karoubi (Mat_ (a ⟶ b))) (Q : Karoubi (Mat_ (b ⟶ c))) :
    (S.completed a c).obj (karComp P Q) ≅
      karComp ((S.completed b c).obj Q) ((S.completed a b).obj P) where
  hom :=
    { f := S.swapMap P.p Q.p
      comm := by
        show (S.shifted a c).mapMat_.map (matCompMap P.p Q.p) ≫ S.swapMap P.p Q.p ≫
          matCompMap ((S.shifted b c).mapMat_.map Q.p) ((S.shifted a b).mapMat_.map P.p) = _
        rw [S.swapMap_matCompMap, S.map_matCompMap_swapMap]
        simp only [Karoubi.idem] }
  inv :=
    { f := S.swapInvMap P.p Q.p
      comm := by
        show matCompMap ((S.shifted b c).mapMat_.map Q.p) ((S.shifted a b).mapMat_.map P.p) ≫
          S.swapInvMap P.p Q.p ≫ (S.shifted a c).mapMat_.map (matCompMap P.p Q.p) = _
        rw [S.swapInvMap_map_matCompMap, S.matCompMap_swapInvMap]
        simp only [Karoubi.idem] }
  hom_inv_id := by
    refine Karoubi.hom_ext _ _ ?_
    show S.swapMap P.p Q.p ≫ S.swapInvMap P.p Q.p =
      (S.shifted a c).mapMat_.map (matCompMap P.p Q.p)
    rw [S.swapMap_swapInvMap]
    simp only [Karoubi.idem]
  inv_hom_id := by
    refine Karoubi.hom_ext _ _ ?_
    show S.swapInvMap P.p Q.p ≫ S.swapMap P.p Q.p =
      matCompMap ((S.shifted b c).mapMat_.map Q.p) ((S.shifted a b).mapMat_.map P.p)
    rw [S.swapInvMap_swapMap]
    simp only [Karoubi.idem]

/-- The comparison of composites is natural in both factors. -/
theorem completed_map_karCompMap {P P' : Karoubi (Mat_ (a ⟶ b))}
    {Q Q' : Karoubi (Mat_ (b ⟶ c))} (φ : P ⟶ P') (ψ : Q ⟶ Q') :
    (S.completed a c).map (karCompMap φ ψ) ≫ (S.completedComp P' Q').hom =
      (S.completedComp P Q).hom ≫
        karCompMap ((S.completed b c).map ψ) ((S.completed a b).map φ) := by
  refine Karoubi.hom_ext _ _ ?_
  show (S.shifted a c).mapMat_.map (matCompMap φ.f ψ.f) ≫ S.swapMap P'.p Q'.p =
    S.swapMap P.p Q.p ≫
      matCompMap ((S.shifted b c).mapMat_.map ψ.f) ((S.shifted a b).mapMat_.map φ.f)
  rw [S.map_matCompMap_swapMap, S.swapMap_matCompMap, Karoubi.p_comp, Karoubi.comp_p,
    Karoubi.p_comp, Karoubi.comp_p]

end GradedMirror

section Idem

variable (S : GradedMirror B B') {a b : B} {f l : a ⟶ b} {g g' : S.obj b ⟶ S.obj a}
  {t t' s s' : ℤ} {e : f ⟶ f} {el : l ⟶ l} {e' : g ⟶ g} {el' : g' ⟶ g'}
  {he : e ≫ e = e} {hd : e ∈ Grading.deg f f 0} {hel : el ≫ el = el}
  {hdl : el ∈ Grading.deg l l 0} {he' : e' ≫ e' = e'} {hd' : e' ∈ Grading.deg g g 0}
  {hel' : el' ≫ el' = el'} {hdl' : el' ∈ Grading.deg g' g' 0}
  (p : S.hom f = g) (ht : t = t')
  (h₁ : (eqToHom p.symm ≫ S.map e ≫ eqToHom p) ≫ e' = e')
  (h₂ : e' ≫ eqToHom p.symm ≫ S.map e ≫ eqToHom p =
    eqToHom p.symm ≫ S.map e ≫ eqToHom p)
  (q : S.hom l = g') (hs : s = s')
  (k₁ : (eqToHom q.symm ≫ S.map el ≫ eqToHom q) ≫ el' = el')
  (k₂ : el' ≫ eqToHom q.symm ≫ S.map el ≫ eqToHom q =
    eqToHom q.symm ≫ S.map el ≫ eqToHom q)

/-- The image of the image of an idempotent is the image of an idempotent that absorbs the image
of the first and is absorbed by it. -/
noncomputable def GradedMirror.completedIdemIso :
    (S.completed (Shifted.mk a) (Shifted.mk b)).obj (Shifted.idemObj f t e he hd) ≅
      Shifted.idemObj g t' e' he' hd' where
  hom := idemMap (B := B') (f := S.hom f) (g := g) (t := t) (t' := t') (e := S.map e)
    (he := by rw [← S.map_comp, he]) (hd := S.map_mem hd) (he' := he') (hd' := hd')
    (eqToHom p ≫ e')
    (by
      subst p ht
      simpa using hd')
    (by
      subst p
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h₁ ⊢
      rw [he', h₁])
  inv := idemMap (B := B') (f := g) (g := S.hom f) (t := t') (t' := t) (e' := S.map e)
    (he := he') (hd := hd') (he' := by rw [← S.map_comp, he]) (hd' := S.map_mem hd)
    (eqToHom p.symm ≫ S.map e)
    (by
      subst p ht
      simpa using S.map_mem hd)
    (by
      subst p
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h₂ ⊢
      rw [← S.map_comp, he, h₂])
  hom_inv_id := by
    apply singleEntry_injective (B := B') (f := S.hom f) (g := S.hom f) (t := t) (t' := t)
      (e := S.map e) (e' := S.map e) (he := by rw [← S.map_comp, he]) (hd := S.map_mem hd)
      (he' := by rw [← S.map_comp, he]) (hd' := S.map_mem hd)
    refine (singleEntry_comp (B := B') _ _).trans ?_
    show (eqToHom p ≫ e') ≫ eqToHom p.symm ≫ S.map e = S.map e
    subst p
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h₂ ⊢
    exact h₂
  inv_hom_id := by
    apply singleEntry_injective
    refine (singleEntry_comp (B := B') _ _).trans ?_
    show (eqToHom p.symm ≫ S.map e) ≫ eqToHom p ≫ e' = e'
    subst p
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h₁ ⊢
    exact h₁

/-- The entry of a morphism between images of idempotents carried over by these
isomorphisms. -/
theorem GradedMirror.singleEntry_completedIdemIso_conj
    (φ : Shifted.idemObj f t e he hd ⟶ Shifted.idemObj l s el hel hdl) :
    singleEntry ((S.completedIdemIso (he' := he') (hd' := hd') p ht h₁ h₂).inv ≫
        (S.completed (Shifted.mk a) (Shifted.mk b)).map φ ≫
          (S.completedIdemIso (he' := hel') (hd' := hdl') q hs k₁ k₂).hom) =
      eqToHom p.symm ≫ S.map (singleEntry φ) ≫ eqToHom q ≫ el' := by
  have hfix : e ≫ singleEntry φ = singleEntry φ := by
    have h := congrArg singleEntry (Category.id_comp φ)
    rwa [singleEntry_comp, singleEntry_id] at h
  have he₀ : S.map e ≫ S.map e = S.map e := by rw [← S.map_comp, he]
  have hel₀ : S.map el ≫ S.map el = S.map el := by rw [← S.map_comp, hel]
  let u : Shifted.idemObj g t' e' he' hd' ⟶
      Shifted.idemObj (S.hom f) t (S.map e) he₀ (S.map_mem hd) :=
    (S.completedIdemIso (hd := hd) (he := he) (he' := he') (hd' := hd') p ht h₁ h₂).inv
  let v : Shifted.idemObj (S.hom f) t (S.map e) he₀ (S.map_mem hd) ⟶
      Shifted.idemObj (S.hom l) s (S.map el) hel₀ (S.map_mem hdl) :=
    (S.completed (Shifted.mk a) (Shifted.mk b)).map φ
  let w : Shifted.idemObj (S.hom l) s (S.map el) hel₀ (S.map_mem hdl) ⟶
      Shifted.idemObj g' s' el' hel' hdl' :=
    (S.completedIdemIso (hd := hdl) (he := hel) (he' := hel') (hd' := hdl') q hs k₁ k₂).hom
  have hu : singleEntry u = eqToHom p.symm ≫ S.map e := rfl
  have hv : singleEntry v = S.map (singleEntry φ) := rfl
  have hw : singleEntry w = eqToHom q ≫ el' := rfl
  change singleEntry (u ≫ v ≫ w) = _
  rw [singleEntry_comp, singleEntry_comp, hu, hv, hw]
  rw [Category.assoc, ← Category.assoc (S.map e), ← S.map_comp, hfix]

end Idem

end FoamCat
