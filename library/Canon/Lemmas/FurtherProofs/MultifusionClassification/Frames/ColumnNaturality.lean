/-
The naturality of images of 1-morphisms at all columns.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Columns
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.FreeSections
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Transport

/-!
# The naturality of images at columns

The image of a 1-morphism `f` of a linear Gray category with frames is a transformation of strict
2-functors of free left modules, whose naturality at evaluations is the interchange with `f`.  It is
the interchange at all columns: evaluations have sections up to isomorphism and every homomorphism
between free left modules commutes with them.

## Main definitions

* `IsInterchange θ y f T q p`: the naturality of `T` at `p` is the interchange of `f` with `q`.

## Main results

* `cell_eq_of_section`: whiskering by a 1-morphism with a section is injective.
* `IsNamed.cell_map`: strict 2-functors with a name, on 2-morphisms.
* `IsImage.cell_nat_column`: the naturality of an image at all columns.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Algebroid ModuleHom
open Cells (left right tensorLeft tensorRight mapFun)
open CoherentSections (isUnit_cell)

/-- Whiskering by a 1-morphism with a section up to isomorphism is injective. -/
theorem cell_eq_of_section {B : Type*} [Bicategory B] {a b c b' c' : B} {f : a ⟶ b} {s : b ⟶ a}
    (e : s ≫ f ≅ 𝟙 b) {g h : b ⟶ c} {g' h' : b' ⟶ c'} {η : g ⟶ h} {η' : g' ⟶ h'}
    (hg : arr g = arr g') (hh : arr h = arr h')
    (H : left f (Cells.cell η) = left f (Cells.cell η')) : Cells.cell η = Cells.cell η' := by
  cases hg
  obtain rfl := eq_of_arr hh
  rw [Cells.left_cell, Cells.left_cell, Cells.cell_inj] at H
  have e₁ : (s ≫ f) ◁ η = (s ≫ f) ◁ η' := by
    rw [comp_whiskerLeft, comp_whiskerLeft, H]
  have e₂ : 𝟙 b ◁ η = 𝟙 b ◁ η' := by
    refine (cancel_epi (e.hom ▷ g)).1 ?_
    rw [← whisker_exchange, ← whisker_exchange, e₁]
  rw [id_whiskerLeft, id_whiskerLeft, cancel_epi, cancel_mono] at e₂
  exact congrArg Cells.cell e₂

variable {k : Type w} [Field k] {ι : Type} {W : LinearGrayCat.{w, u} k ι} {o : ι}
  {D : LinearGrayCat.{w, u} k (Fin 1)} {θ : (W.reindex fun _ => o) ⟶ D} {G : ι → Type u}
  {y : ∀ i, G i → Frame W i o} {A : ∀ i, Algebroid D (G i)} {hA : ∀ i, (A i).IsCoherent} {i j : ι}

/-- The values of the free left modules on the unit. -/
theorem value_one_of_frames (hy : ∀ i, A i = (ofFrames W o (y i)).map θ) (l m : G j) :
    (A j).value (l, D.unit 0) m = θ.obj 0 0 (W.tensor (y j m).dual (y j l).obj) :=
  (D.tensor_unit _).trans (obj_eq hy m l)

/-- Products with the source of an evaluation. -/
theorem Frame.tensor_ev_left (z : Frame W i o) {l : ι} (r : W.hom i l) :
    W.tensor z.ev.left r = W.tensor z.obj (W.tensor z.dual r) :=
  (congrArg (W.tensor · r) z.isEvaluation.left).trans (W.tensor_assoc _ _ _)

/-- Products with the target of an evaluation. -/
theorem Frame.tensor_ev_right (z : Frame W i o) {l : ι} (r : W.hom i l) :
    W.tensor z.ev.right r = r :=
  (congrArg (W.tensor · r) z.isEvaluation.right).trans (W.unit_tensor _)

/-- Images of products with an object on the left. -/
theorem mapFun_tensorLeft_corner (r : W.hom o o) (z : Cells (W.hom o o)) :
    mapFun (θ.fn 0 0) (tensorLeft W r z) =
      tensorLeft D (θ.obj 0 0 r) (mapFun (θ.fn 0 0) z) :=
  Cells.mapFun_tensorLeft θ (i := 0) (j := 0) (l := 0) r z

/-- Strict 2-functors with a name, on maps with the values of a word. -/
theorem IsNamed.cell_map (hy : ∀ i, A i = (ofFrames W o (y i)).map θ) {x : W.hom i j}
    {U : (moduleFamily hA).Fun i j} (hx : IsNamed θ y hA x U) {X Y : (moduleFamily hA).hom j}
    {p q : X ⟶ Y} {κ : p ⟶ q} {z : Cells (W.hom j o)}
    (h : ∀ m, Cells.cell (component κ m) = mapFun (θ.fn 0 0) (tensorLeft W (y j m).dual z))
    (g : G i) : Cells.cell (component ((U.fn.map X Y).map κ) g) =
      mapFun (θ.fn 0 0) (tensorLeft W (y i g).dual (tensorLeft W x z)) := by
  cases hx with
  | one =>
    rw [Cells.tensorLeft_unit]
    exact h g
  | word g₀ r m =>
    rw [Cells.tensorLeft_tensor, Cells.tensorLeft_tensor,
      ← Cells.tensorLeft_tensor W _ (y i g₀).obj, mapFun_tensorLeft_corner,
      mapFun_tensorLeft_corner, ← obj_eq hy, ← h m]
    rfl

variable (θ y) in
/-- The naturality of the transformation `T` at `p` is the interchange of `f` with `q`. -/
def IsInterchange {x x' : W.hom i j} {U V : (moduleFamily hA).Fun i j} (f : x ⟶ x')
    (T : ActedFamily.Trans U V) (q : Quiver.Total (W.hom j o)) {X Y : (moduleFamily hA).hom j}
    (p : X ⟶ Y) : Prop :=
  ∀ g : G i, Cells.cell (component (T.nat p).hom g) =
    mapFun (θ.fn 0 0) (tensorLeft W (y i g).dual (Cells.cross W f q.hom))

variable {x x' : W.hom i j} {U V : (moduleFamily hA).Fun i j} {f : x ⟶ x'}
  {T : ActedFamily.Trans U V}

/-- The naturality at a composite, at an element. -/
theorem cell_nat_comp (T : ActedFamily.Trans U V) {X Y Z : (moduleFamily hA).hom j} (p : X ⟶ Y)
    (p' : Y ⟶ Z) (g : G i) : Cells.cell (component (T.nat (p ≫ p')).hom g) =
      right (ModuleHom.app ((V.fn.map Y Z).obj p') g) (Cells.cell (component (T.nat p).hom g)) *
        left (ModuleHom.app ((U.fn.map X Y).obj p) g) (Cells.cell (component (T.nat p').hom g)) :=
  (congrArg (mapFun (valueFun (hA i) g)) (T.nat_comp p p')).trans
    ((map_mul (mapFun (valueFun (hA i) g)) _ _).trans
      (congrArg₂ (· * ·) (Cells.mapFun_right _ _ _) (Cells.mapFun_left _ _ _)))

/-- The naturality depends only on the homomorphism with its ends. -/
theorem cell_nat_of_arr (T : ActedFamily.Trans U V) {X Y X' Y' : (moduleFamily hA).hom j}
    {p : X ⟶ Y} {p' : X' ⟶ Y'} (h : arr p = arr p') (g : G i) :
    Cells.cell (component (T.nat p).hom g) = Cells.cell (component (T.nat p').hom g) := by
  cases h
  rfl

namespace IsInterchange

variable {X Y Z : (moduleFamily hA).hom j} {p : X ⟶ Y} {p' : Y ⟶ Z}

/-- The naturality at a composite. -/
theorem comp (hy : ∀ i, A i = (ofFrames W o (y i)).map θ) (hx : IsNamed θ y hA x U)
    (hx' : IsNamed θ y hA x' V) {a b c : W.hom j o} {q : a ⟶ b} {q' : b ⟶ c}
    (hp : IsColumn θ y (arr q) p) (hp' : IsColumn θ y (arr q') p')
    (h : IsInterchange θ y f T (arr q) p) (h' : IsInterchange θ y f T (arr q') p') :
    IsInterchange θ y f T (arr (q ≫ q')) (p ≫ p') := fun g => by
  refine (cell_nat_comp T p p' g).trans (Eq.trans ?_ (congrArg (mapFun (frameFun θ (y i) g))
    (Cells.cross_comp_right W f q q')).symm)
  rw [map_mul]
  refine congrArg₂ (· * ·) ?_ ?_
  · exact (DFunLike.congr_fun (right_of_arr ((hp'.map hy hx').arr_app g)) _).trans
      ((congrArg _ (h g)).trans (Cells.mapFun_right (frameFun θ (y i) g) _ _).symm)
  · exact (DFunLike.congr_fun (left_of_arr ((hp.map hy hx).arr_app g)) _).trans
      ((congrArg _ (h' g)).trans (Cells.mapFun_left (frameFun θ (y i) g) _ _).symm)

/-- The naturality at a product with an object on the right. -/
theorem act {q : Quiver.Total (W.hom j o)} (h : IsInterchange θ y f T q p) (r : W.hom o o) :
    IsInterchange θ y f T (rightArr W r q)
      ((((moduleFamily hA).fn (θ.obj 0 0 r)).map X Y).obj p) := fun g => by
  refine (congrArg (mapFun (valueFun (hA i) g)) (T.nat_act (θ.obj 0 0 r) p)).trans
    ((cell_actMap _ _ g).trans ((congrArg (tensorRight D _) (h g)).trans
      ((Cells.mapFun_tensorRight θ r _).symm.trans (congrArg (mapFun (θ.fn 0 0)) ?_))))
  exact (Cells.tensorLeft_tensorRight W _ r _).symm.trans
    (congrArg (tensorLeft W (y i g).dual) (Cells.tensorRight_cross W r f q.hom))

end IsInterchange

/-- Columns do not depend on the names of their ends. -/
theorem IsColumn.congr {B : Algebroid D (G i)} {X Y X' Y' : G i × D.hom 0 0} (hX : X = X')
    (hY : Y = Y') {p : B.ModuleHom X Y} {p' : B.ModuleHom X' Y'} (hp : p ≍ p')
    {q : Quiver.Total (W.hom i o)} (h : IsColumn θ y q p) : IsColumn θ y q p' := by
  subst hX hY
  rwa [← eq_of_heq hp]

/-- The values of a transformation at multiples of frames. -/
theorem IsImage.isColumn_of_eq (h : IsImage θ y f T) {X : (moduleFamily hA).hom j} {l : G j}
    {r : W.hom o o} (hX : X = (l, θ.obj 0 0 r)) :
    IsColumn θ y (rightArr W (W.tensor (y j l).obj r) (arr f)) (T.app X) := by
  have e : (moduleFamily hA).act (θ.obj 0 0 r) (l, D.unit 0) = X :=
    (congrArg (Prod.mk l) (D.unit_tensor _)).trans hX.symm
  rw [← rightArr_rightArr]
  exact ((h.isColumn l).act r).congr ((U.obj_act _ _).symm.trans (congrArg U.obj e))
    ((V.obj_act _ _).symm.trans (congrArg V.obj e)) ((T.app_act _ _).symm.trans (T.app_heq e))

/-- The naturality of an image at free left modules of images of 1-morphisms. -/
theorem IsImage.isInterchange_freeHom (h : IsImage θ y f T) (l : G j)
    {u : Quiver.Total (W.hom o o)} {a b : D.hom 0 0} {v : a ⟶ b}
    (hv : arr v = mapArr (θ.fn 0 0) u) : IsInterchange θ y f T (leftArr W (y j l).obj u)
      (X := (l, a)) (Y := (l, b)) ((A j).freeHom l v) := fun g => by
  have e : arr (B := modules (hA j)) ((A j).freeHom l v) =
      arr (actEdge (hA j) v (l, D.unit 0)) :=
    congrArg (mapArr (freeFun l (hA j))) (leftArr_unit D (arr v)).symm
  refine (cell_nat_of_arr T e g).trans ?_
  refine (congrArg (mapFun (valueFun (hA i) g)) (T.nat_edge v (l, D.unit 0))).trans ?_
  refine (cell_actSwap (hA i) v (T.app (l, D.unit 0)) g).trans ?_
  refine (cross_of_arr_left ((h.isColumn l).arr_app g) v).trans ((cross_of_arr _ hv).trans
    ((Cells.mapFun_cross θ _ _).symm.trans (congrArg (mapFun (θ.fn 0 0)) ?_)))
  exact (Cells.tensorLeft_cross W (y i g).dual _ _).symm.trans
    (congrArg _ (Cells.cross_middle W (y j l).obj f u.hom))

/-- The naturality at isomorphic homomorphisms. -/
theorem IsInterchange.of_iso (hy : ∀ i, A i = (ofFrames W o (y i)).map θ)
    (hx : IsNamed θ y hA x U) (hx' : IsNamed θ y hA x' V) {X Y : (moduleFamily hA).hom j}
    {p p' : X ⟶ Y} {a b : W.hom j o} {q q' : a ⟶ b}
    (hX : ∀ g, arr (ModuleHom.app (T.app X) g) =
      mapArr (θ.fn 0 0) (leftArr W (y i g).dual (rightArr W a (arr f))))
    (hY : ∀ g, arr (ModuleHom.app (T.app Y) g) =
      mapArr (θ.fn 0 0) (leftArr W (y i g).dual (rightArr W b (arr f))))
    (e : p ≅ p') (η : q ⟶ q') (he : ∀ m, Cells.cell (component e.hom m) =
      mapFun (θ.fn 0 0) (tensorLeft W (y j m).dual (Cells.cell η)))
    (h : IsInterchange θ y f T (arr q') p') : IsInterchange θ y f T (arr q) p := fun g => by
  have e₁ : left (ModuleHom.app (T.app X) g)
        (Cells.cell (component ((V.fn.map X Y).map e.hom) g)) *
          Cells.cell (component (T.nat p').hom g) = Cells.cell (component (T.nat p).hom g) *
      right (ModuleHom.app (T.app Y) g) (Cells.cell (component ((U.fn.map X Y).map e.hom) g)) :=
    (congrArg (· * _) (Cells.mapFun_left (valueFun (hA i) g) _ _).symm).trans
      ((map_mul (mapFun (valueFun (hA i) g)) _ _).symm.trans
        ((congrArg (mapFun (valueFun (hA i) g)) (T.cell_natural e.hom)).trans
          ((map_mul (mapFun (valueFun (hA i) g)) _ _).trans
            (congrArg (_ * ·) (Cells.mapFun_right (valueFun (hA i) g) _ _)))))
  have e₂ := congrArg (mapFun (frameFun θ (y i) g)) (Cells.cross_natural_right W f η)
  rw [map_mul, map_mul] at e₂
  refine (((isUnit_cell ((U.fn.map X Y).mapIso e)).map (mapFun (valueFun (hA i) g))).map
    (right (ModuleHom.app (T.app Y) g))).mul_right_cancel ?_
  refine e₁.symm.trans (Eq.trans ?_ (e₂.trans (congrArg (_ * ·) ?_)))
  · refine congrArg₂ (· * ·) ?_ (h g)
    refine (DFunLike.congr_fun (left_of_arr (hX g)) _).trans ((congrArg _
      (hx'.cell_map hy he g)).trans (Cells.mapFun_left (frameFun θ (y i) g) _ _).symm)
  · refine (Cells.mapFun_right (frameFun θ (y i) g) _ _).trans (Eq.trans ?_
      (DFunLike.congr_fun (right_of_arr (hY g).symm) _))
    exact congrArg _ (hx.cell_map hy he g).symm

/-- The naturality at a composite with a homomorphism with a section determines that at the other
factor. -/
theorem IsInterchange.of_comp (hy : ∀ i, A i = (ofFrames W o (y i)).map θ)
    (hx : IsNamed θ y hA x U) (hx' : IsNamed θ y hA x' V) {X Y Z : (moduleFamily hA).hom j}
    {s : Y ⟶ X} {e : X ⟶ Y} {p : Y ⟶ Z} (σ : s ≫ e ≅ 𝟙 Y) {a b c : W.hom j o} {q₀ : a ⟶ b}
    {q : b ⟶ c}
    (hY : ∀ g, arr (ModuleHom.app (T.app Y) g) =
      mapArr (θ.fn 0 0) (leftArr W (y i g).dual (rightArr W b (arr f))))
    (hZ : ∀ g, arr (ModuleHom.app (T.app Z) g) =
      mapArr (θ.fn 0 0) (leftArr W (y i g).dual (rightArr W c (arr f))))
    (he : IsColumn θ y (arr q₀) e) (hp : IsColumn θ y (arr q) p)
    (h₀ : IsInterchange θ y f T (arr q₀) e) (h : IsInterchange θ y f T (arr (q₀ ≫ q)) (e ≫ p)) :
    IsInterchange θ y f T (arr q) p := fun g => by
  have e₁ := congrArg (mapFun (frameFun θ (y i) g)) (Cells.cross_comp_right W f q₀ q)
  rw [map_mul] at e₁
  have e₂ := (cell_nat_comp T e p g).symm.trans ((h g).trans e₁)
  let σ₁ : (U.fn.map Y X).obj s ≫ (U.fn.map X Y).obj e ≅ 𝟙 (U.obj Y) :=
    eqToIso (U.fn.map_comp s e).symm ≪≫ (U.fn.map Y Y).mapIso σ ≪≫ eqToIso (U.fn.map_id Y)
  let σ₂ : ModuleHom.app ((U.fn.map Y X).obj s) g ≫ ModuleHom.app ((U.fn.map X Y).obj e) g ≅ 𝟙 _ :=
    ⟨component σ₁.hom g, component σ₁.inv g, congrFun (congrArg Subtype.val σ₁.hom_inv_id) g,
      congrFun (congrArg Subtype.val σ₁.inv_hom_id) g⟩
  have e₃ {a b c : W.hom i o} (u : a ⟶ b) (v : b ⟶ c) :
      mapArr (θ.fn 0 0) (leftArr W (y i g).dual (arr (u ≫ v))) =
        hcomp (mapArr (θ.fn 0 0) (leftArr W (y i g).dual (arr u)))
          (mapArr (θ.fn 0 0) (leftArr W (y i g).dual (arr v))) := by
    rw [arr_comp_eq, leftArr_hcomp]
    exact mapArr_hcomp (θ.fn 0 0) rfl
  refine cell_eq_of_section σ₂ ?_ ?_ ?_
  · refine (arr_comp_eq _ _).trans (Eq.trans ?_ (e₃ _ _).symm)
    exact congrArg₂ hcomp (hY g) ((hp.map hy hx').arr_app g)
  · refine (arr_comp_eq _ _).trans (Eq.trans ?_ (e₃ _ _).symm)
    exact congrArg₂ hcomp ((hp.map hy hx).arr_app g) (hZ g)
  · refine (((isUnit_cell (T.nat e)).map (mapFun (valueFun (hA i) g))).map
      (right (ModuleHom.app ((V.fn.map Y Z).obj p) g))).mul_left_cancel (e₂.trans ?_)
    refine congrArg₂ (· * ·) ?_ ?_
    · refine (Cells.mapFun_right (frameFun θ (y i) g) _ _).trans ?_
      exact (DFunLike.congr_fun (right_of_arr ((hp.map hy hx').arr_app g).symm) _).trans
        (congrArg _ (h₀ g).symm)
    · refine (Cells.mapFun_left (frameFun θ (y i) g) _ _).trans ?_
      exact DFunLike.congr_fun (left_of_arr ((he.map hy hx).arr_app g).symm) _

/-- The naturality at evaluations at products with an object on the right. -/
theorem IsImage.isInterchange_evaluation (h : IsImage θ y f T) (l m : G j)
    (r : W.hom o o) :
    IsInterchange θ y f T (rightArr W (W.tensor (y j l).obj r) (y j m).ev)
      (X := (m, _)) (Y := (l, θ.obj 0 0 r)) (evaluation (hA j) (l, θ.obj 0 0 r) m) := fun g => by
  rw [← rightArr_rightArr]
  exact (cell_nat_of_arr T (arr_evaluation (hA j) l m _) g).trans
    (IsInterchange.act (fun g => h.cell_nat l m g) r g)

/-- **The naturality of an image at a column is the interchange.** -/
theorem IsImage.cell_nat_column (hy : ∀ i, A i = (ofFrames W o (y i)).map θ)
    (hx : IsNamed θ y hA x U) (hx' : IsNamed θ y hA x' V) (h : IsImage θ y f T) {l l' : G j}
    {r r' : W.hom o o} {X X' : (moduleFamily hA).hom j} (hX : X = (l, θ.obj 0 0 r))
    (hX' : X' = (l', θ.obj 0 0 r')) {q : W.tensor (y j l).obj r ⟶ W.tensor (y j l').obj r'}
    {p : X ⟶ X'} (hp : IsColumn θ y (arr q) p) (g : G i) :
    Cells.cell (component (T.nat p).hom g) =
      mapFun (θ.fn 0 0) (tensorLeft W (y i g).dual (Cells.cross W f q)) := by
  subst hX hX'
  obtain ⟨s, ⟨σ⟩⟩ := exists_free_section (hA j) (l, θ.obj 0 0 r)
  have ha := isColumn_evaluation_tensor (hA := hA) hy l l r
  have hb := isColumn_evaluation_tensor (hA := hA) hy l' l r'
  have ia := h.isInterchange_evaluation l l r
  have ib := h.isInterchange_evaluation l' l r'
  have e := (y j l).leftArr_ev_right (arr q)
  have hF := isColumn_freeHom_of_arr (hy j) l (hp.arr_app l)
  have iF := h.isInterchange_freeHom l (hp.arr_app l)
  rw [← (y j l).leftArr_ev_left] at hF iF
  have i₂ := IsInterchange.comp hy hx hx' hF hb iF ib
  have hT (l' : G j) (r' : W.hom o o) (g : G i) :
      arr (ModuleHom.app (T.app (l, (A j).value (l', θ.obj 0 0 r') l)) g) =
        mapArr (θ.fn 0 0) (leftArr W (y i g).dual
          (rightArr W (W.tensor (y j l).ev.left (W.tensor (y j l').obj r')) (arr f))) := by
    rw [Frame.tensor_ev_left]
    exact (h.isColumn_of_eq (congrArg (Prod.mk l) (value_frames (hy j) l' r' l))).arr_app g
  have hY (l' : G j) (r' : W.hom o o) (g : G i) :
      arr (ModuleHom.app (T.app (l', θ.obj 0 0 r')) g) =
      mapArr (θ.fn 0 0) (leftArr W (y i g).dual
        (rightArr W (W.tensor (y j l).ev.right (W.tensor (y j l').obj r')) (arr f))) := by
    rw [Frame.tensor_ev_right]
    exact (h.isColumn_of_eq rfl).arr_app g
  have i₁ := i₂.of_iso hy hx hx' (hT l r) (hY l' r') (evalSwap (hA j) p l)
    (W.interchange (y j l).ev.hom q).hom fun m => hp.cell_nat m l
  have i₀ := IsInterchange.of_comp hy hx hx' σ (hY l r) (hY l' r') ha
    (Eq.mp (congrArg (fun q => IsColumn θ y q p) e.symm) hp) ia i₁
  exact Eq.mp (congrArg (fun q => IsInterchange θ y f T q p) e) i₀ g

end FurtherProofs.MultifusionClassification
