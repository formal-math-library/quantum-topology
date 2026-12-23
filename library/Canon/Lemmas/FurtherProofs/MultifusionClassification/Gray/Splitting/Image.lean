/-
The images of splittings of separable monads under pseudofunctors.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Splitting.Hom
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Splitting.Pseudofunctor

/-!
# Images of splittings

Pseudofunctors preserve separable monads, bimodules that are free on both sides, and their maps.

* `FurtherProofs.GrayCategories.Splitting.image F P`: the image of a splitting.
* `FurtherProofs.GrayCategories.Splitting.Hom.image F G`,
  `FurtherProofs.GrayCategories.Splitting.Hom.imageMap F θ`: the images of 1- and 2-morphisms.
* `FurtherProofs.GrayCategories.Splitting.Hom.image_comp_iso`,
  `FurtherProofs.GrayCategories.Splitting.Hom.image_whiskerLeft`,
  `FurtherProofs.GrayCategories.Splitting.Hom.image_whiskerRight`: the comparison of the images of
  composites.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory

namespace FurtherProofs.GrayCategories

namespace Splitting

variable {X : Type u} [Bicategory.{w, v} X] {E : Type u₁} [Bicategory.{w₁, v₁} E]
  (F : UnitalFun X E) {P Q R : Splitting X}

/-- The cell of the multiplication of an image. -/
theorem cell_image_mul (P : Splitting X) : cell ((F.comp P.fn P.fn).hom ≫
    eqToHom (by rw [P.sq_eq]) ≫ F.map P.mul : _ ⟶ F.fn P.fn) =
      cell (F.comp P.fn P.fn).hom ++ F.on (cell P.mul) := by
  rw [cell_comp_eqToHom_comp, F.on_cell]

/-- The multiplication of an image, followed by a 1-morphism. -/
theorem image_mul_horiz (P : Splitting X) {z : X} (u : P.obj ⟶ z) :
    ((cell (F.comp P.fn P.fn).hom ++ F.on (cell P.mul)) * arr (F.fn u)) ++
        cell (F.comp P.fn u).hom =
      (cell (F.comp P.fn P.fn).hom * arr (F.fn u)) ++ (cell (F.comp (P.fn ≫ P.fn) u).hom ++
        F.on (cell P.mul * arr u)) := by
  rw [F.on_cell, vert_horiz_arr_of _ (by rw [P.sq_eq]), vert_assoc, ← F.on_cell, ← F.on_arr,
    F.on_horiz, F.comp_congr P.sq_eq rfl]

/-- The multiplication of an image, behind a 1-morphism. -/
theorem horiz_image_mul (P : Splitting X) {z : X} (p : z ⟶ P.obj) :
    (arr (F.fn p) * (cell (F.comp P.fn P.fn).hom ++ F.on (cell P.mul))) ++
        cell (F.comp p P.fn).hom =
      (arr (F.fn p) * cell (F.comp P.fn P.fn).hom) ++ (cell (F.comp p (P.fn ≫ P.fn)).hom ++
        F.on (arr p * cell P.mul)) := by
  rw [F.on_cell, arr_horiz_vert_of _ _ (by rw [P.sq_eq]), vert_assoc, ← F.on_cell, ← F.on_arr,
    F.on_horiz, F.comp_congr rfl P.sq_eq]

/-- The multiplication of an image behind an inverse comparison. -/
theorem inv_horiz_image_mul (P : Splitting X) {z : X} (q : z ⟶ P.obj) :
    (cell (F.comp q P.fn).inv * arr (F.fn P.fn)) ++
        (arr (F.fn q) * (cell (F.comp P.fn P.fn).hom ++ F.on (cell P.mul))) =
      cell (F.comp (q ≫ P.fn) P.fn).hom ++
        (F.on (arr q * cell P.mul) ++ cell (F.comp q P.fn).inv) := by
  rw [F.on_cell, arr_horiz_vert_of _ _ (by rw [P.sq_eq]), ← vert_assoc, F.comp_inv_assoc,
    vert_assoc, ← F.on_cell, F.inv_congr rfl P.sq_eq.symm, F.inv_arr_on_horiz]

/-- The multiplication of an image behind an inverse comparison. -/
theorem inv_image_mul_horiz (P : Splitting X) {z : X} (v : P.obj ⟶ z) :
    (arr (F.fn P.fn) * cell (F.comp P.fn v).inv) ++
        ((cell (F.comp P.fn P.fn).hom ++ F.on (cell P.mul)) * arr (F.fn v)) =
      cell (F.comp P.fn (P.fn ≫ v)).hom ++
        (F.on (cell P.mul * arr v) ++ cell (F.comp P.fn v).inv) := by
  rw [F.on_cell, vert_horiz_arr_of _ (by rw [P.sq_eq]), ← vert_assoc, F.inv_comp_assoc,
    vert_assoc, ← F.on_cell, F.inv_congr P.sq_eq.symm rfl, F.inv_on_horiz_arr]

variable [Strict X]

/-- The image of a splitting under a pseudofunctor. -/
abbrev image (P : Splitting X) : Splitting E where
  obj := F.obj P.obj
  one := F.fn P.one
  one_eq := by rw [P.one_eq, F.fn_id]
  fn := F.fn P.fn
  sq := F.fn P.fn ≫ F.fn P.fn
  sq_eq := rfl
  unit := F.map P.unit
  mul := (F.comp P.fn P.fn).hom ≫ eqToHom (by rw [P.sq_eq]) ≫ F.map P.mul
  unit_mul := by
    have h := F.comp_id_left P.fn
    rw [F.comp_congr P.one_eq.symm rfl] at h
    rw [cell_image_mul, ← F.on_cell, ← F.on_arr, ← vert_assoc, F.on_horiz, h, ← cell_whiskerRight,
      vert_assoc, ← F.on_vert _ P.sq_eq.symm, cell_whiskerRight, P.unit_mul, F.on_arr, arr_vert]
  mul_unit := by
    have h := F.comp_id_right P.fn
    rw [F.comp_congr rfl P.one_eq.symm] at h
    rw [cell_image_mul, ← F.on_cell, ← F.on_arr, ← vert_assoc, F.on_horiz, h, ← cell_whiskerLeft,
      vert_assoc, ← F.on_vert _ P.sq_eq.symm, cell_whiskerLeft, P.mul_unit, F.on_arr, arr_vert]
  mul_mul := by
    rw [cell_image_mul, ← vert_assoc, ← vert_assoc, image_mul_horiz, horiz_image_mul, vert_assoc,
      vert_assoc, vert_assoc, vert_assoc, ← cell_whiskerRight P.mul, ← cell_whiskerLeft P.fn P.mul,
      ← F.on_vert _ P.sq_eq.symm, ← F.on_vert _ P.sq_eq.symm, cell_whiskerRight, cell_whiskerLeft,
      P.mul_mul, ← vert_assoc, F.comp_assoc, vert_assoc]
  separable := by
    obtain ⟨s, h₁, h₂, h₃⟩ := P.separable
    have h : cell (F.map s ≫ eqToHom (congrArg F.fn P.sq_eq) ≫ (F.comp P.fn P.fn).inv) =
        F.on (cell s) ++ cell (F.comp P.fn P.fn).inv := by
      rw [cell_comp_eqToHom_comp, F.on_cell]
    refine ⟨F.map s ≫ eqToHom (congrArg F.fn P.sq_eq) ≫ (F.comp P.fn P.fn).inv, ?_, ?_, ?_⟩
    · rw [h, cell_image_mul, vert_assoc, ← vert_assoc (cell (F.comp P.fn P.fn).inv), ← cell_comp,
        Iso.inv_hom_id, F.on_cell P.mul, arr_vert_of (congrArg F.fn P.sq_eq.symm), ← F.on_cell,
        ← F.on_vert _ rfl, h₁, F.on_arr]
    · rw [h, cell_image_mul, F.on_cell s, F.on_cell P.mul,
        arr_horiz_vert_of _ _ (congrArg F.fn P.sq_eq),
        vert_horiz_arr_of _ (congrArg F.fn P.sq_eq.symm), vert_assoc,
        ← vert_assoc (arr (F.fn P.fn) * cell (F.comp P.fn P.fn).inv), F.inv_comp_assoc, vert_assoc,
        ← F.on_cell, ← F.on_cell, ← F.on_arr, F.inv_congr P.sq_eq.symm rfl,
        F.comp_congr rfl P.sq_eq.symm, F.inv_on_horiz, ← vert_assoc, F.on_horiz, vert_assoc,
        vert_assoc, ← vert_assoc (F.on _), ← vert_assoc (F.on _), ← cell_whiskerLeft,
        ← cell_whiskerRight, ← F.on_vert _ (by rw [P.sq_eq, Strict.assoc]), ← F.on_vert _ rfl,
        cell_whiskerLeft, cell_whiskerRight, h₂]
    · rw [h, cell_image_mul, F.on_cell s, F.on_cell P.mul,
        vert_horiz_arr_of _ (congrArg F.fn P.sq_eq),
        arr_horiz_vert_of _ _ (congrArg F.fn P.sq_eq.symm), vert_assoc,
        ← vert_assoc (cell (F.comp P.fn P.fn).inv * _), F.comp_inv_assoc, vert_assoc,
        ← F.on_cell, ← F.on_cell, ← F.on_arr, F.inv_congr rfl P.sq_eq.symm,
        F.comp_congr P.sq_eq.symm rfl, F.inv_on_horiz, ← vert_assoc, F.on_horiz, vert_assoc,
        vert_assoc, ← vert_assoc (F.on _), ← vert_assoc (F.on _), ← cell_whiskerLeft,
        ← cell_whiskerRight, ← F.on_vert _ (by rw [P.sq_eq, Strict.assoc]), ← F.on_vert _ rfl,
        cell_whiskerLeft, cell_whiskerRight, h₃]

/-- Maps of free right modules are carried to maps of free right modules. -/
theorem IsRightLinear.conj {a : X} {p q p' q' : a ⟶ P.obj} {t : p' ⟶ q'}
    (h : P.IsRightLinear p q t) (hp : p' = p ≫ P.fn) (hq : q' = q ≫ P.fn) :
    (image F P).IsRightLinear (F.fn p) (F.fn q) (F.conj hp hq t) := by
  have e₁ : cell (F.conj hp hq t) * arr (F.fn P.fn) =
      (cell (F.comp p P.fn).hom * arr (F.fn P.fn)) ++ ((F.on (cell t) * arr (F.fn P.fn)) ++
        (cell (F.comp q P.fn).inv * arr (F.fn P.fn))) := by
    rw [F.cell_conj, F.on_cell, vert_horiz_arr_triple _ (by rw [hp]) _ (by rw [hq])]
  rw [IsRightLinear, e₁, cell_image_mul, vert_assoc, vert_assoc, inv_horiz_image_mul,
    ← vert_assoc (F.on _ * _), F.comp_congr hq.symm rfl, F.on_horiz_arr, vert_assoc,
    ← vert_assoc (F.on _), ← cell_whiskerRight t, ← cell_whiskerLeft q,
    ← F.on_vert _ (by rw [hq, P.sq_eq, Strict.assoc]), cell_whiskerRight,
    cell_whiskerLeft, h, ← cell_whiskerLeft, F.on_vert _ hp.symm, cell_whiskerLeft, F.cell_conj,
    ← vert_assoc (_ * (_ ++ _)), horiz_image_mul,
    F.comp_congr hp rfl, ← vert_assoc (_ * _), F.comp_assoc]
  simp only [vert_assoc]

/-- Maps of free left modules are carried to maps of free left modules. -/
theorem IsLeftLinear.conj {z : X} {u v u' v' : P.obj ⟶ z} {s : u' ⟶ v'}
    (h : P.IsLeftLinear u v s) (hu : u' = P.fn ≫ u) (hv : v' = P.fn ≫ v) :
    (image F P).IsLeftLinear (F.fn u) (F.fn v) (F.conj hu hv s) := by
  have e₁ : arr (F.fn P.fn) * cell (F.conj hu hv s) =
      (arr (F.fn P.fn) * cell (F.comp P.fn u).hom) ++ ((arr (F.fn P.fn) * F.on (cell s)) ++
        (arr (F.fn P.fn) * cell (F.comp P.fn v).inv)) := by
    rw [F.cell_conj, F.on_cell, arr_horiz_vert_triple _ _ (by rw [hu]) _ (by rw [hv])]
  rw [IsLeftLinear, e₁, cell_image_mul, vert_assoc, vert_assoc, inv_image_mul_horiz,
    ← vert_assoc (_ * F.on _), F.comp_congr rfl hv.symm, F.arr_on_horiz, vert_assoc,
    ← vert_assoc (F.on _), ← cell_whiskerRight P.mul, ← cell_whiskerLeft _ s,
    ← F.on_vert _ (by rw [hv, P.sq_eq, Strict.assoc]), cell_whiskerRight,
    cell_whiskerLeft, h, ← cell_whiskerRight, F.on_vert _ hu.symm, cell_whiskerRight, F.cell_conj,
    ← vert_assoc ((_ ++ _) * _), image_mul_horiz,
    F.comp_congr rfl hu, ← vert_assoc (_ * _), ← F.comp_assoc]
  simp only [vert_assoc]

variable [Strict E]

namespace Hom

/-- The cell of the right action of an image. -/
theorem cell_image_rightAction (G : Hom P Q) :
    cell ((image F Q).rightAction (f := F.fn G.head) rfl (F.conjIso G.lft_eq G.car_eq G.iso)) =
      (arr (F.fn P.fn) * cell (F.comp G.tail Q.fn).hom) ++
        cell (F.conj (g := G.tail ≫ Q.fn) (by rw [G.lft_eq, Strict.assoc]) G.lft_eq
          (Q.rightAction G.car_eq G.iso)) := by
  have e₁ : cell (F.conjIso G.lft_eq G.car_eq G.iso).hom * arr (F.fn Q.fn) =
      (cell (F.comp P.fn G.tail).hom * arr (F.fn Q.fn)) ++
        ((F.on (cell G.iso.hom) * arr (F.fn Q.fn)) ++
          (cell (F.comp G.head Q.fn).inv * arr (F.fn Q.fn))) := by
    rw [UnitalFun.conjIso, F.cell_conj, F.on_cell, vert_horiz_arr_triple _ (by rw [G.lft_eq]) _
      (by rw [G.car_eq])]
  refine (cell_rightAction (Q := Splitting.image F Q) (f := F.fn G.head) rfl _).trans ?_
  have e₂ : cell (F.comp G.head Q.fn).inv ++ cell (F.conjIso G.lft_eq G.car_eq G.iso).inv =
      F.on (cell G.iso.inv) ++ cell (F.comp P.fn G.tail).inv := by
    rw [UnitalFun.conjIso, F.cell_conj, ← vert_assoc, ← cell_comp, Iso.inv_hom_id, ← vert_assoc,
      F.on_cell, arr_vert_of (by rw [G.car_eq])]
  rw [e₁, cell_image_mul, vert_assoc, vert_assoc, ← vert_assoc (cell (F.comp G.head Q.fn).inv * _),
    inv_horiz_image_mul, vert_assoc, vert_assoc, e₂, ← vert_assoc (F.on (cell G.iso.hom) * _),
    F.comp_congr G.car_eq.symm rfl, F.on_horiz_arr, vert_assoc, ← vert_assoc (_ * _),
    F.comp_congr G.lft_eq rfl, F.comp_assoc, F.cell_conj, cell_rightAction,
    ← cell_whiskerRight G.iso.hom, ← cell_whiskerLeft G.head,
    F.on_vert_triple _ (by rw [G.car_eq, Q.sq_eq, Strict.assoc]) _ G.car_eq.symm]
  simp only [vert_assoc]

/-- The image of a 1-morphism between splittings. -/
abbrev image (G : Hom P Q) : Hom (Splitting.image F P) (Splitting.image F Q) where
  head := F.fn G.head
  tail := F.fn G.tail
  car := F.fn G.head ≫ F.fn Q.fn
  car_eq := rfl
  lft := F.fn P.fn ≫ F.fn G.tail
  lft_eq := rfl
  iso := F.conjIso G.lft_eq G.car_eq G.iso
  comm := by
    have h := (isLeftLinear_whiskerLeft (P := Splitting.image F P) (F.comp G.tail Q.fn).hom).comp
      (G.comm.conj F (by rw [G.lft_eq, Strict.assoc]) G.lft_eq)
    rw [IsLeftLinear, cell_comp, cell_whiskerLeft] at h
    rw [IsLeftLinear, cell_image_rightAction]
    exact h

variable {G G' G'' : Hom P Q} {H H' : Hom Q R}

/-- The image of a 2-morphism. -/
def imageMap (θ : G ⟶ G') : image F G ⟶ image F G' :=
  ⟨F.conj G.car_eq G'.car_eq θ.1, θ.2.1.conj F G.car_eq G'.car_eq, by
    have h := θ.2.2.conj F G.lft_eq G'.lft_eq
    rw [F.conj_comp G.lft_eq G.car_eq G'.lft_eq, F.conj_comp G.car_eq G'.car_eq G'.lft_eq] at h
    exact h⟩

/-- The cell of the image of a 2-morphism. -/
theorem cell_imageMap (θ : G ⟶ G') : cell (imageMap F θ).1 = cell (F.comp G.head Q.fn).hom ++
    (F.on (cell θ.1) ++ cell (F.comp G'.head Q.fn).inv) :=
  F.cell_conj G.car_eq G'.car_eq θ.1

/-- The cell of the image of a map of generators. -/
theorem cell_imageMap_of {θ : G ⟶ G'} {f : G.head ⟶ G'.head} (h : cell θ.1 = cell f * arr Q.fn) :
    cell (imageMap F θ).1 = cell (F.map f) * arr (F.fn Q.fn) := by
  rw [cell_imageMap, h, ← F.inv_on_horiz_arr, ← vert_assoc, ← cell_comp, Iso.hom_inv_id, F.on_cell,
    ← cell_whiskerRight, arr_vert]

/-- The image of an identity. -/
theorem imageMap_id (G : Hom P Q) : imageMap F (𝟙 G) = 𝟙 (image F G) :=
  Subtype.ext (F.conj_id G.car_eq)

/-- The image of a composite. -/
theorem imageMap_comp (θ : G ⟶ G') (κ : G' ⟶ G'') :
    imageMap F (θ ≫ κ) = imageMap F θ ≫ imageMap F κ :=
  Subtype.ext (F.conj_comp G.car_eq G'.car_eq G''.car_eq θ.1 κ.1)

/-- The isomorphism of the image of a composite. -/
theorem image_comp_iso (G : Hom P Q) (H : Hom Q R) :
    cell ((image F G).comp (image F H)).iso.hom ++
        (cell (F.comp G.head H.head).hom * arr (F.fn R.fn)) =
      (arr (F.fn P.fn) * cell (F.comp G.tail H.tail).hom) ++ cell (image F (G.comp H)).iso.hom := by
  have h₁ : ((cell (F.comp G.head H.head).hom * arr (F.fn R.fn)) ++
      cell (F.comp (G.head ≫ H.head) R.fn).hom) = F.triple G.head H.head R.fn := F.comp_assoc _ _ _
  have h₂ : cell (image F (G.comp H)).iso.hom ++ cell (F.comp (G.head ≫ H.head) R.fn).hom =
      cell (F.comp P.fn (G.tail ≫ H.tail)).hom ++ F.on (cell (compIso G H).hom) :=
    F.conj_comp_hom (G.comp H).lft_eq (G.comp H).car_eq _
  have h₃ : (arr (F.fn G.head) * cell (image F H).iso.hom) ++ F.triple G.head H.head R.fn =
      F.triple G.head Q.fn H.tail ++ F.on (arr G.head * cell H.iso.hom) :=
    F.arr_conj_triple _ H.lft_eq H.car_eq _
  have h₄ : (cell (image F G).iso.hom * arr (F.fn H.tail)) ++ F.triple G.head Q.fn H.tail =
      F.triple P.fn G.tail H.tail ++ F.on (cell G.iso.hom * arr H.tail) :=
    F.conj_arr_triple _ G.lft_eq G.car_eq _
  have h : (cell ((image F G).comp (image F H)).iso.hom ++
      (cell (F.comp G.head H.head).hom * arr (F.fn R.fn))) ++
        cell (F.comp (G.head ≫ H.head) R.fn).hom =
      ((arr (F.fn P.fn) * cell (F.comp G.tail H.tail).hom) ++
        cell (image F (G.comp H)).iso.hom) ++ cell (F.comp (G.head ≫ H.head) R.fn).hom := by
    rw [vert_assoc, h₁, vert_assoc, h₂, cell_compIso_hom, vert_assoc, h₃, ← vert_assoc, h₄,
      cell_compIso_hom, ← cell_whiskerRight G.iso.hom, ← cell_whiskerLeft G.head,
      F.on_vert _ (by rw [G.car_eq, H.lft_eq, Strict.assoc]), UnitalFun.triple]
    simp only [vert_assoc]
  have e := congrArg (· ++ cell (F.comp (G.head ≫ H.head) R.fn).inv) h
  simp only [vert_assoc] at e
  rw [← cell_comp, Iso.hom_inv_id, vert_arr, ← cell_whiskerRight, vert_arr] at e
  rwa [← cell_whiskerRight]

omit [Strict E] in
/-- The comparison of the images of composites, as a cell. -/
theorem comp_horiz_arr_conj (G : Hom P Q) (H : Hom Q R) {G' : Hom P Q} {H' : Hom Q R}
    (θ : (G.comp H).car ⟶ (G'.comp H').car)
    {κ : (F.fn G.head ≫ F.fn H.head ≫ F.fn R.fn) ⟶ (F.fn G'.head ≫ F.fn H'.head ≫ F.fn R.fn)}
    (h : cell κ ++ F.triple G'.head H'.head R.fn = F.triple G.head H.head R.fn ++ F.on (cell θ)) :
    cell κ ++ (cell (F.comp G'.head H'.head).hom * arr (F.fn R.fn)) =
      (cell (F.comp G.head H.head).hom * arr (F.fn R.fn)) ++
        cell (F.conj (G.comp H).car_eq (G'.comp H').car_eq θ) := by
  have h₁ (G : Hom P Q) (H : Hom Q R) : ((cell (F.comp G.head H.head).hom * arr (F.fn R.fn)) ++
      cell (F.comp (G.head ≫ H.head) R.fn).hom) = F.triple G.head H.head R.fn := F.comp_assoc _ _ _
  have h₂ := F.conj_comp_hom (G.comp H).car_eq (G'.comp H').car_eq θ
  have h₃ : (cell κ ++ (cell (F.comp G'.head H'.head).hom * arr (F.fn R.fn))) ++
        cell (F.comp (G'.head ≫ H'.head) R.fn).hom =
      ((cell (F.comp G.head H.head).hom * arr (F.fn R.fn)) ++
        cell (F.conj (G.comp H).car_eq (G'.comp H').car_eq θ)) ++
          cell (F.comp (G'.head ≫ H'.head) R.fn).hom := by
    rw [vert_assoc, h₁, h, vert_assoc, h₂, ← vert_assoc, h₁]
  have e := congrArg (· ++ cell (F.comp (G'.head ≫ H'.head) R.fn).inv) h₃
  simp only [vert_assoc] at e
  rw [← cell_comp, Iso.hom_inv_id, vert_arr, ← cell_whiskerRight, vert_arr] at e
  rwa [← cell_whiskerRight]

/-- The comparison of the images of composites is natural in the second factor. -/
theorem image_whiskerLeft (G : Hom P Q) (β : H ⟶ H') :
    cell (whiskerLeft (image F G) (imageMap F β)).1 ++
        (cell (F.comp G.head H'.head).hom * arr (F.fn R.fn)) =
      (cell (F.comp G.head H.head).hom * arr (F.fn R.fn)) ++
        cell (imageMap F (whiskerLeft G β)).1 := by
  refine comp_horiz_arr_conj F G H (whiskerLeft G β).1 ?_
  change cell (F.fn G.head ◁ F.conj H.car_eq H'.car_eq β.1) ++ _ = _ ++ F.on (cell (G.head ◁ β.1))
  rw [cell_whiskerLeft, F.arr_conj_triple, cell_whiskerLeft]

/-- The comparison of the images of composites is natural in the first factor. -/
theorem image_whiskerRight (α : G ⟶ G') (H : Hom Q R) :
    cell (whiskerRight (imageMap F α) (image F H)).1 ++
        (cell (F.comp G'.head H.head).hom * arr (F.fn R.fn)) =
      (cell (F.comp G.head H.head).hom * arr (F.fn R.fn)) ++
        cell (imageMap F (whiskerRight α H)).1 := by
  refine comp_horiz_arr_conj F G H (whiskerRight α H).1 ?_
  change cell ((image F H).push (image F G).car_eq (image F G').car_eq
    (F.conj G.car_eq G'.car_eq α.1)) ++ _ = _ ++ F.on (cell (H.push G.car_eq G'.car_eq α.1))
  have h₁ : (arr (F.fn G'.head) * cell (image F H).iso.hom) ++ F.triple G'.head H.head R.fn =
      F.triple G'.head Q.fn H.tail ++ F.on (arr G'.head * cell H.iso.hom) :=
    F.arr_conj_triple _ H.lft_eq H.car_eq _
  have h₂ : (arr (F.fn G.head) * cell (image F H).iso.inv) ++ F.triple G.head Q.fn H.tail =
      F.triple G.head H.head R.fn ++ F.on (arr G.head * cell H.iso.inv) :=
    F.arr_conj_triple _ H.car_eq H.lft_eq _
  rw [cell_push, cell_push, vert_assoc, vert_assoc, h₁, ← vert_assoc (cell (F.conj _ _ _) * _)]
  rw [F.conj_arr_triple, vert_assoc, ← vert_assoc (arr _ * _), h₂]
  rw [vert_assoc, ← cell_whiskerLeft, ← cell_whiskerLeft, ← cell_whiskerRight,
    ← F.on_vert_triple _ (by rw [G.car_eq, H.lft_eq, Strict.assoc]) _
      (by rw [G'.car_eq, H.lft_eq, Strict.assoc])]

end Hom

end Splitting

end FurtherProofs.GrayCategories
