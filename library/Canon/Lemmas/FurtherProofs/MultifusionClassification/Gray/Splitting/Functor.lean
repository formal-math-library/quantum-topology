/-
The splittings of separable monads as a functor on linear Gray categories.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Functors
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.StrictFunctors
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Splitting.Products

/-!
# The functor of splittings

* `FurtherProofs.GrayCategories.Splitting.functor`: the linear Gray categories of separable
  monads, as a functor on linear Gray categories.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k]

namespace Splitting

section

variable {B C : LinearTwoCat.{w, u} k} {f : B → C} (Φ : LinearTwoFun B C f)

/-- The images of sets of cells under a strict 2-functor. -/
def on (S : Cells B) : Cells C :=
  (fun c => ⟨f c.src, f c.tgt, (Φ.map _ _).obj c.dom, (Φ.map _ _).obj c.cod,
    (Φ.map _ _).map c.hom⟩) '' S

/-- The image of the cell of a 2-morphism. -/
theorem on_cell {x y : B} {p q : x ⟶ y} (α : p ⟶ q) : on Φ (cell α) = cell ((Φ.map x y).map α) :=
  Set.image_singleton

/-- The image of the cell of a 1-morphism. -/
theorem on_arr {x y : B} (p : x ⟶ y) : on Φ (arr p) = arr ((Φ.map x y).obj p) := by
  rw [on_cell, CategoryTheory.Functor.map_id]

/-- The image of a vertical product. -/
theorem on_vert {x y : B} {p q q' r : x ⟶ y} (α : p ⟶ q) (e : q = q') (β : q' ⟶ r) :
    on Φ (cell α ++ cell β) = on Φ (cell α) ++ on Φ (cell β) := by
  subst e
  rw [← cell_comp, on_cell, on_cell, on_cell, Functor.map_comp, cell_comp]

/-- The image of a vertical product of three 2-morphisms. -/
theorem on_vert_triple {x y : B} {p q q' r r' t : x ⟶ y} (α : p ⟶ q) (e : q = q') (β : q' ⟶ r)
    (e' : r = r') (γ : r' ⟶ t) : on Φ (cell α ++ (cell β ++ cell γ)) =
      on Φ (cell α) ++ (on Φ (cell β) ++ on Φ (cell γ)) := by
  subst e e'
  rw [← on_vert Φ β rfl, ← cell_comp, on_vert Φ α rfl]

/-- The image of a horizontal product. -/
theorem on_horiz {x y z : B} {p p' : x ⟶ y} {q q' : y ⟶ z} (α : p ⟶ p') (β : q ⟶ q') :
    on Φ (cell α * cell β) = on Φ (cell α) * on Φ (cell β) := by
  rw [cell_horiz, on_cell, on_cell, on_cell, cell_map_horiz]

/-- The image of a splitting under a strict 2-functor. -/
abbrev strictImage (P : Splitting B) : Splitting C where
  obj := f P.obj
  one := (Φ.map _ _).obj P.one
  one_eq := by rw [P.one_eq, Φ.map_id]
  fn := (Φ.map _ _).obj P.fn
  sq := (Φ.map _ _).obj P.sq
  sq_eq := by rw [P.sq_eq, Φ.map_comp]
  unit := (Φ.map _ _).map P.unit
  mul := (Φ.map _ _).map P.mul
  unit_mul := by
    have h := congrArg (on Φ) P.unit_mul
    rw [← cell_whiskerRight, on_vert Φ _ P.sq_eq.symm, cell_whiskerRight, on_horiz] at h
    simpa only [on_cell, CategoryTheory.Functor.map_id] using h
  mul_unit := by
    have h := congrArg (on Φ) P.mul_unit
    rw [← cell_whiskerLeft, on_vert Φ _ P.sq_eq.symm, cell_whiskerLeft, on_horiz] at h
    simpa only [on_cell, CategoryTheory.Functor.map_id] using h
  mul_mul := by
    have h := congrArg (on Φ) P.mul_mul
    rw [← cell_whiskerRight, ← cell_whiskerLeft, on_vert Φ _ P.sq_eq.symm,
      on_vert Φ _ P.sq_eq.symm, cell_whiskerRight, cell_whiskerLeft, on_horiz, on_horiz] at h
    simpa only [on_cell, CategoryTheory.Functor.map_id] using h
  separable := by
    obtain ⟨s, h₁, h₂, h₃⟩ := P.separable
    replace h₁ := congrArg (on Φ) h₁
    replace h₂ := congrArg (on Φ) h₂
    replace h₃ := congrArg (on Φ) h₃
    rw [on_vert Φ _ rfl] at h₁
    rw [← cell_whiskerRight, ← cell_whiskerLeft, on_vert Φ _ (by rw [P.sq_eq, Strict.assoc]),
      on_vert Φ _ rfl, cell_whiskerRight, cell_whiskerLeft, on_horiz, on_horiz] at h₂ h₃
    simp only [on_cell, CategoryTheory.Functor.map_id] at h₁ h₂ h₃
    exact ⟨(Φ.map _ _).map s, h₁, h₂, h₃⟩

/-- Maps of free right modules are carried to maps of free right modules. -/
theorem IsRightLinear.strictImage {P : Splitting B} {a : B} {p q p' q' : a ⟶ P.obj} {t : p' ⟶ q'}
    (h : P.IsRightLinear p q t) (hp : p' = p ≫ P.fn) (hq : q' = q ≫ P.fn) :
    (strictImage Φ P).IsRightLinear ((Φ.map _ _).obj p) ((Φ.map _ _).obj q)
      ((Φ.map _ _).map t) := by
  replace h := congrArg (on Φ) h
  rw [← cell_whiskerRight, ← cell_whiskerLeft, ← cell_whiskerLeft,
    on_vert Φ _ (by rw [hq, P.sq_eq, Strict.assoc]), on_vert Φ _ hp.symm, cell_whiskerRight,
    cell_whiskerLeft, cell_whiskerLeft, on_horiz, on_horiz, on_horiz] at h
  simp only [on_cell, CategoryTheory.Functor.map_id] at h
  exact h

/-- Maps of free left modules are carried to maps of free left modules. -/
theorem IsLeftLinear.strictImage {P : Splitting B} {a : B} {p q p' q' : P.obj ⟶ a} {t : p' ⟶ q'}
    (h : P.IsLeftLinear p q t) (hp : p' = P.fn ≫ p) (hq : q' = P.fn ≫ q) :
    (strictImage Φ P).IsLeftLinear ((Φ.map _ _).obj p) ((Φ.map _ _).obj q) ((Φ.map _ _).map t) := by
  replace h := congrArg (on Φ) h
  rw [← cell_whiskerLeft, ← cell_whiskerRight, ← cell_whiskerRight,
    on_vert Φ _ (by rw [hq, P.sq_eq, Strict.assoc]), on_vert Φ _ hp.symm, cell_whiskerRight,
    cell_whiskerLeft, cell_whiskerRight, on_horiz, on_horiz, on_horiz] at h
  simp only [on_cell, CategoryTheory.Functor.map_id] at h
  exact h

/-- The right action of an image. -/
theorem cell_strictImage_rightAction {P : Splitting B} {x : B} {p q c : x ⟶ P.obj}
    (hc : c = p ≫ P.fn) (e : q ≅ c) : cell ((Φ.map _ _).map (P.rightAction hc e)) =
      cell ((strictImage Φ P).rightAction (by rw [hc, Φ.map_comp]) ((Φ.map _ _).mapIso e)) := by
  refine Eq.trans ?_ (cell_rightAction (Q := strictImage Φ P) (by rw [hc, Φ.map_comp])
    ((Φ.map x P.obj).mapIso e)).symm
  have h : cell (P.rightAction hc e) = cell (e.hom ▷ P.fn) ++ (cell (p ◁ P.mul) ++ cell e.inv) := by
    rw [cell_rightAction, cell_whiskerLeft, cell_whiskerRight]
  rw [← on_cell, h, on_vert_triple Φ _ (by rw [hc, P.sq_eq, Strict.assoc]) _ hc.symm,
    cell_whiskerLeft, cell_whiskerRight, on_horiz, on_horiz]
  simp only [on_cell, CategoryTheory.Functor.map_id]
  rfl

/-- The image of an object with the trivial monad. -/
theorem strictImage_whole (x : B) : strictImage Φ (whole x) = whole (f x) :=
  ext_cell (by
    change cell ((Φ.map x x).map (𝟙 (𝟙 x))) = cell (𝟙 (𝟙 (f x)))
    rw [CategoryTheory.Functor.map_id, Φ.map_id]) (by
    change cell ((Φ.map x x).map (𝟙 (𝟙 x))) = cell (𝟙 (𝟙 (f x)))
    rw [CategoryTheory.Functor.map_id, Φ.map_id])

/-- The image of a 1-morphism of splittings under a strict 2-functor. -/
abbrev Hom.strictImage {P Q : Splitting B} (F : Hom P Q) :
    Hom (Splitting.strictImage Φ P) (Splitting.strictImage Φ Q) where
  head := (Φ.map _ _).obj F.head
  tail := (Φ.map _ _).obj F.tail
  car := (Φ.map _ _).obj F.car
  car_eq := by rw [F.car_eq, Φ.map_comp]
  lft := (Φ.map _ _).obj F.lft
  lft_eq := by rw [F.lft_eq, Φ.map_comp]
  iso := (Φ.map _ _).mapIso F.iso
  comm := by
    have h := F.comm.strictImage Φ (by rw [F.lft_eq, Strict.assoc]) F.lft_eq
    rw [IsLeftLinear, cell_strictImage_rightAction, Φ.map_comp F.tail Q.fn] at h
    exact h

/-- The images of 2-morphisms. -/
def imageFunctor (P Q : Splitting B) : Hom P Q ⥤ Hom (strictImage Φ P) (strictImage Φ Q) where
  obj := Hom.strictImage Φ
  map {F F'} θ := ⟨(Φ.map _ _).map θ.1, θ.2.1.strictImage Φ F.car_eq F'.car_eq, by
    have h := θ.2.2.strictImage Φ F.lft_eq F'.lft_eq
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h⟩
  map_id F := Subtype.ext (CategoryTheory.Functor.map_id _ F.car)
  map_comp θ κ := Subtype.ext (Functor.map_comp _ θ.1 κ.1)

/-- The images of 2-morphisms are linear. -/
theorem imageFunctor_linear (P Q : Splitting B) :
    (imageFunctor Φ P Q).Additive ∧ (imageFunctor Φ P Q).Linear k := by
  have := (Φ.linear P.obj Q.obj).1
  have := (Φ.linear P.obj Q.obj).2
  exact ⟨⟨Subtype.ext (Functor.map_add _)⟩, ⟨fun θ c => Subtype.ext (Functor.map_smul _ c θ.1)⟩⟩

/-- The image of an identity. -/
theorem Hom.strictImage_one (P : Splitting B) :
    (one P).strictImage Φ = one (Splitting.strictImage Φ P) :=
  Hom.ext_cell rfl rfl (congrArg cell (CategoryTheory.Functor.map_id (Φ.map _ _) P.fn))

/-- The image of a composite. -/
theorem Hom.strictImage_comp {P Q R : Splitting B} (F : Hom P Q) (G : Hom Q R) :
    (F.comp G).strictImage Φ = (F.strictImage Φ).comp (G.strictImage Φ) :=
  Hom.ext_cell (Φ.map_comp _ _) (Φ.map_comp _ _) (by
    refine Eq.trans ?_ (cell_compIso_hom (F.strictImage Φ) (G.strictImage Φ)).symm
    change cell ((Φ.map _ _).map (compIso F G).hom) = _
    have h : cell (compIso F G).hom = cell (F.iso.hom ▷ G.tail) ++ cell (F.head ◁ G.iso.hom) := by
      rw [cell_compIso_hom, cell_whiskerLeft, cell_whiskerRight]
    rw [← on_cell, h, on_vert Φ _ (by rw [F.car_eq, G.lft_eq, Strict.assoc]), cell_whiskerLeft,
      cell_whiskerRight, on_horiz, on_horiz]
    simp only [on_cell, CategoryTheory.Functor.map_id]
    rfl)

/-- The image of a composite with a 1-morphism on the left. -/
theorem imageFunctor_whiskerLeft {P Q R : Splitting B} (F : Hom P Q) {G G' : Hom Q R} (κ : G ⟶ G') :
    (imageFunctor Φ P R).map (Hom.whiskerLeft F κ) ≍
      Hom.whiskerLeft (F.strictImage Φ) ((imageFunctor Φ Q R).map κ) :=
  Hom.heq_of_cell (Hom.strictImage_comp Φ F G) (Hom.strictImage_comp Φ F G') (by
    change cell ((Φ.map _ _).map (F.head ◁ κ.1)) =
      cell ((Φ.map _ _).obj F.head ◁ (Φ.map _ _).map κ.1)
    rw [← on_cell, cell_whiskerLeft, on_horiz, cell_whiskerLeft]
    simp only [on_cell, CategoryTheory.Functor.map_id])

/-- The image of a composite with a 1-morphism on the right. -/
theorem imageFunctor_whiskerRight {P Q R : Splitting B} {F F' : Hom P Q} (θ : F ⟶ F')
    (G : Hom Q R) : (imageFunctor Φ P R).map (Hom.whiskerRight θ G) ≍
      Hom.whiskerRight ((imageFunctor Φ P Q).map θ) (G.strictImage Φ) :=
  Hom.heq_of_cell (Hom.strictImage_comp Φ F G) (Hom.strictImage_comp Φ F' G) (by
    refine Eq.trans ?_ (Hom.whiskerRight_cell ((imageFunctor Φ P Q).map θ) (G.strictImage Φ)).symm
    change cell ((Φ.map _ _).map (Hom.whiskerRight θ G).1) = _
    have h : cell (Hom.whiskerRight θ G).1 = cell (F.head ◁ G.iso.inv) ++
        (cell (θ.1 ▷ G.tail) ++ cell (F'.head ◁ G.iso.hom)) := by
      rw [Hom.whiskerRight_cell, cell_whiskerLeft, cell_whiskerRight, cell_whiskerLeft]
    rw [← on_cell, h, on_vert_triple Φ _ (by rw [F.car_eq, G.lft_eq, Strict.assoc]) _
      (by rw [F'.car_eq, G.lft_eq, Strict.assoc]), cell_whiskerLeft, cell_whiskerLeft,
      cell_whiskerRight, on_horiz, on_horiz, on_horiz]
    simp only [on_cell, CategoryTheory.Functor.map_id]
    rfl)

/-- The strict 2-functor of splittings. -/
def twoFun : LinearTwoFun (core B).toTwoCat (core C).toTwoCat (strictImage Φ) :=
  mkTwoFun _ (imageFunctor Φ) (imageFunctor_linear Φ) (fun P => Hom.strictImage_one Φ P)
    (fun F G => Hom.strictImage_comp Φ F G) (fun F _ _ κ => imageFunctor_whiskerLeft Φ F κ)
    (fun θ G => imageFunctor_whiskerRight Φ θ G)

end

variable {ι ι' : Type} {D : GrayBox.{w, u} k ι} {E : GrayBox.{w, u} k ι'} {f : ι → ι'}
  (Φ : GrayBox.Hom D E f) {i j l : ι}

section

variable {x x' a a' : D.hom i j} {y y' b b' : D.hom j l} {p : x ⟶ a} {p' : a ⟶ x'} {q : x ⟶ a'}
  {q' : a' ⟶ x'} {c d : x ⟶ x'} {p₁ : y ⟶ b} {p₁' : b ⟶ y'} {q₁ : y ⟶ b'} {q₁' : b' ⟶ y'}
  {c₁ d₁ : y ⟶ y'}

/-- Strict functors preserve products from composites. -/
theorem cell_fn_gather (hc : c = p ≫ p') (α : c ⟶ d) (hc₁ : c₁ = p₁ ≫ p₁') (β : c₁ ⟶ d₁) :
    cell (((Φ.fn i l).map _ _).map (D.gather hc α hc₁ β)) =
      cell (E.gather (by rw [hc, (Φ.fn i j).map_comp]) (((Φ.fn i j).map _ _).map α)
        (by rw [hc₁, (Φ.fn j l).map_comp]) (((Φ.fn j l).map _ _).map β)) := by
  rw [← on_cell, GrayBox.gather, GrayBox.gather, cell_comp_eqToHom_comp, cell_comp_eqToHom_comp,
    on_vert _ _ (by rw [hc, hc₁]), on_cell, on_cell, Φ.map, Φ.comp]

/-- Strict functors preserve products of 2-morphisms between composites. -/
theorem cell_fn_carry (hc : c = p ≫ p') (hd : d = q ≫ q') (α : c ⟶ d) (hc₁ : c₁ = p₁ ≫ p₁')
    (hd₁ : d₁ = q₁ ≫ q₁') (β : c₁ ⟶ d₁) :
    cell (((Φ.fn i l).map _ _).map (D.carry hc hd α hc₁ hd₁ β)) =
      cell (E.carry (by rw [hc, (Φ.fn i j).map_comp]) (by rw [hd, (Φ.fn i j).map_comp])
        (((Φ.fn i j).map _ _).map α) (by rw [hc₁, (Φ.fn j l).map_comp])
          (by rw [hd₁, (Φ.fn j l).map_comp]) (((Φ.fn j l).map _ _).map β)) := by
  have h := cell_inv (e := ((Φ.fn i l).map _ _).mapIso (D.comp q q₁ q' q₁')) (Φ.comp q q₁ q' q₁')
  rw [CategoryTheory.Functor.mapIso_inv] at h
  rw [← on_cell, GrayBox.carry, GrayBox.carry, cell_comp_casts, cell_comp_casts,
    on_vert_triple _ _ (by rw [hc, hc₁]) _ (by rw [hd, hd₁]), on_cell, on_cell, on_cell, Φ.map,
    Φ.comp, h]

end

/-- Strict functors preserve products of splittings. -/
theorem strictImage_tensor (P : Splitting (D.hom i j)) (Q : Splitting (D.hom j l)) :
    strictImage (Φ.fn i l) (tensor D P Q) =
      tensor E (strictImage (Φ.fn i j) P) (strictImage (Φ.fn j l) Q) :=
  ext_cell (Φ.map P.unit Q.unit) (cell_fn_gather Φ P.sq_eq P.mul Q.sq_eq Q.mul)

variable {P P' P'' : Splitting (D.hom i j)} {Q Q' Q'' : Splitting (D.hom j l)}

/-- Strict functors preserve products of 1-morphisms of splittings. -/
theorem Hom.strictImage_box (F : Hom P P') (G : Hom Q Q') : (box D F G).strictImage (Φ.fn i l) ≍
    box E (F.strictImage (Φ.fn i j)) (G.strictImage (Φ.fn j l)) :=
  heq_of_cells (strictImage_tensor Φ P Q) (strictImage_tensor Φ P' Q')
    (Φ.arr_box F.head G.head) (Φ.arr_box F.tail G.tail)
    (cell_fn_carry Φ F.lft_eq F.car_eq F.iso.hom G.lft_eq G.car_eq G.iso.hom)

/-- Strict functors preserve products of 2-morphisms of splittings. -/
theorem total_imageFunctor_boxMap {F F' : Hom P P'} {G G' : Hom Q Q'} (α : F ⟶ F') (β : G ⟶ G') :
    (core (E.hom (f i) (f l))).total
        ((imageFunctor (Φ.fn i l) _ _).map (Hom.boxMap D α β)) =
      (core (E.hom (f i) (f l))).total (Hom.boxMap E ((imageFunctor (Φ.fn i j) _ _).map α)
        ((imageFunctor (Φ.fn j l) _ _).map β)) :=
  total_eq (strictImage_tensor Φ P Q) (strictImage_tensor Φ P' Q') (Hom.strictImage_box Φ F G)
    (Hom.strictImage_box Φ F' G') (cell_fn_carry Φ F.car_eq F'.car_eq α.1 G.car_eq G'.car_eq β.1)

/-- Strict functors preserve the comparison of splittings. -/
theorem total_imageFunctor_boxComp (F : Hom P P') (G : Hom Q Q') (F' : Hom P' P'')
    (G' : Hom Q' Q'') : (core (E.hom (f i) (f l))).total
        ((imageFunctor (Φ.fn i l) _ _).map (Hom.boxComp D F G F' G').hom) =
      (core (E.hom (f i) (f l))).total (Hom.boxComp E (F.strictImage (Φ.fn i j))
        (G.strictImage (Φ.fn j l)) (F'.strictImage (Φ.fn i j))
          (G'.strictImage (Φ.fn j l))).hom := by
  refine total_eq (strictImage_tensor Φ P Q) (strictImage_tensor Φ P'' Q'') ?_ ?_ ?_
  · refine (heq_of_eq (Hom.strictImage_comp (Φ.fn i l) (Hom.box D F G) (Hom.box D F' G'))).trans ?_
    exact Hom.comp_heq (strictImage_tensor Φ P Q) (strictImage_tensor Φ P' Q')
      (strictImage_tensor Φ P'' Q'') (Hom.strictImage_box Φ F G) (Hom.strictImage_box Φ F' G')
  · rw [← Hom.strictImage_comp, ← Hom.strictImage_comp]
    exact Hom.strictImage_box Φ (F.comp F') (G.comp G')
  · refine Eq.trans ?_ (Hom.cell_boxComp E (F.strictImage (Φ.fn i j)) (G.strictImage (Φ.fn j l))
      (F'.strictImage (Φ.fn i j)) (G'.strictImage (Φ.fn j l))).symm
    refine Eq.trans ?_ (congrArg₂ (· * ·) (Φ.comp F.head G.head F'.head G'.head)
      (congrArg (fun X : Splitting (E.hom (f i) (f l)) => arr X.fn) (strictImage_tensor Φ P'' Q'')))
    change cell (((Φ.fn i l).map _ _).map (Hom.boxComp D F G F' G').hom.1) = _
    rw [← on_cell, Hom.cell_boxComp, on_horiz, on_cell, on_arr]

/-- The strict functor of splittings, in terms of products. -/
def boxHom : GrayBox.Hom (grayCore D).toGrayBox (grayCore E).toGrayBox f where
  obj i j := strictImage (Φ.fn i j)
  fn i j := twoFun (Φ.fn i j)
  obj_unit i := (strictImage_whole (Φ.fn i i) (D.unit i)).trans (congrArg whole (Φ.obj_unit i))
  map α β := TwoCatCore.cell_of_total (total_imageFunctor_boxMap Φ α β)
  comp F G F' G' := TwoCatCore.cell_of_total (total_imageFunctor_boxComp Φ F G F' G')

/-- The linear Gray categories of splittings, as a functor. -/
def functor {ι : Type} : LinearGrayCat.{w, u} k ι ⥤ LinearGrayCat.{w, u} k ι where
  obj D := (grayCore (toBox D)).toGrayBox.toGrayCat
  map Φ := (boxHom (GrayCategories.boxHom Φ)).toFunctor
  map_id _ := rfl
  map_comp _ _ := rfl

end Splitting

end FurtherProofs.GrayCategories
