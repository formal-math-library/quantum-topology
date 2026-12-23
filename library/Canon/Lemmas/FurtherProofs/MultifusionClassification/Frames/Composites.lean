/-
Composites of strict 2-functors that commute with an action.
-/
import Canon.HigherFusion.FusionTwo.Classification.UnitMap
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Transformations
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Values

/-!
# Composites of strict 2-functors that commute with an action

## Main definitions

* `ActedFamily.Fun.comp U V`: the strict 2-functor `V` followed by `U`.
* `ActedFamily.Trans.under U F`: the image of a transformation under a 2-functor.
* `ActedFamily.Trans.after F V`: the restriction of a transformation along a 2-functor.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells
open LinearTwoCat (heq_obj map_obj_heq)

/-- Equal functors to 1-morphisms have equal composites with a functor. -/
theorem comp_heq {k : Type w} [Field k] {B : LinearTwoCat.{w, u} k} {A A' : Type*} [Category A]
    [Category A'] (P : A ⥤ A') {x y x' y' : B} {Q : A' ⥤ (x ⟶ y)} {Q' : A' ⥤ (x' ⟶ y')}
    (hx : x = x') (hy : y = y') (h : Q ≍ Q') : P ⋙ Q ≍ P ⋙ Q' := by
  subst hx hy
  rw [eq_of_heq h]

namespace ActedFamily

variable {k : Type w} [Field k] {ι : Type} {S : Type u} [Quiver.{u} S]
  {M : ActedFamily.{w, u} k ι S} {i j l m : ι}

namespace Fun

/-- Strict 2-functors that commute with the action are equal if they have the same values. -/
theorem ext' {U V : M.Fun i j} (h : ∀ x, U.obj x = V.obj x)
    (h' : ∀ x y, U.fn.map x y ≍ V.fn.map x y) : U = V := by
  obtain ⟨o, ⟨f, _, _, _, _, _⟩, _, _, _, _⟩ := U
  obtain ⟨o', ⟨f', _, _, _, _, _⟩, _, _, _, _⟩ := V
  obtain rfl : o = o' := funext h
  obtain rfl : f = f' := funext fun x => funext fun y => eq_of_heq (h' x y)
  rfl

variable (M i) in
/-- The identity. -/
protected def id : M.Fun i i where
  obj x := x
  fn := LinearTwoFun.id (M.hom i)
  obj_act _ _ := rfl
  fn_act _ _ _ := HEq.rfl
  fn_edge _ _ := HEq.rfl
  fn_swap _ _ _ _ := rfl

/-- A strict 2-functor that commutes with the action does so on 1-morphisms. -/
theorem fn_act_obj (U : M.Fun i j) (r : S) {x y : M.hom j} (p : x ⟶ y) :
    (U.fn.map _ _).obj (((M.fn r).map x y).obj p) ≍ ((M.fn r).map _ _).obj ((U.fn.map x y).obj p) :=
  heq_obj (U.obj_act r x) (U.obj_act r y) (U.fn_act r x y) p

/-- A strict 2-functor that commutes with the action does so on words. -/
theorem mapFun_act (U : M.Fun i j) (r : S) (W : Cells (M.hom j)) :
    mapFun U.fn (mapFun (M.fn r) W) = mapFun (M.fn r) (mapFun U.fn W) := by
  refine DFunLike.congr_fun (f := (mapFun U.fn).comp (mapFun (M.fn r)))
    (g := (mapFun (M.fn r)).comp (mapFun U.fn)) (hom_ext fun {x y f g} η => ?_) W
  exact cell_of_cell (GrayCategories.cell_functor (U.obj_act r x) (U.obj_act r y)
    (U.fn_act r x y) η)

/-- The composite. -/
def comp (U : M.Fun i j) (V : M.Fun j l) : M.Fun i l where
  obj x := U.obj (V.obj x)
  fn := V.fn.comp U.fn
  obj_act r x := (congrArg U.obj (V.obj_act r x)).trans (U.obj_act r _)
  fn_act r x y := (U.fn.heq_comp (V.obj_act r x) (V.obj_act r y) (V.fn_act r x y)).trans
    (comp_heq (V.fn.map x y) (U.obj_act r _) (U.obj_act r _) (U.fn_act r _ _))
  fn_edge φ x := (map_obj_heq U.fn (V.obj_act _ x) (V.obj_act _ x) (V.fn_edge φ x)).trans
    (U.fn_edge φ _)
  fn_swap φ _ _ p := (congrArg (mapFun U.fn) (V.fn_swap φ p)).trans (U.fn_swap φ _)

end Fun

namespace Trans

section

variable {U V : M.Fun i j} (F : Trans U V)

/-- The components do not depend on the names of objects. -/
theorem app_heq {x y : M.hom j} (h : x = y) : F.app x ≍ F.app y := by
  subst h
  rfl

/-- The naturality does not depend on the names of objects. -/
theorem cell_nat_heq {x y x' y' : M.hom j} (hx : x = x') (hy : y = y') {p : x ⟶ y} {p' : x' ⟶ y'}
    (h : p ≍ p') : cell (F.nat p).hom = cell (F.nat p').hom := by
  subst hx hy
  rw [eq_of_heq h]

end

/-- The image of the naturality of a transformation under a 2-functor. -/
def underNat (U : M.Fun i j) {V W : M.Fun j l} (F : Trans V W) {x y : M.hom l} (p : x ⟶ y) :
    (U.fn.map _ _).obj (F.app x) ≫ (U.fn.map _ _).obj ((W.fn.map x y).obj p) ≅
      (U.fn.map _ _).obj ((V.fn.map x y).obj p) ≫ (U.fn.map _ _).obj (F.app y) :=
  eqToIso (U.fn.map_comp _ _).symm ≪≫ (U.fn.map _ _).mapIso (F.nat p) ≪≫
    eqToIso (U.fn.map_comp _ _)

/-- The image of the naturality, in words. -/
theorem cell_underNat (U : M.Fun i j) {V W : M.Fun j l} (F : Trans V W) {x y : M.hom l}
    (p : x ⟶ y) : cell (underNat U F p).hom = mapFun U.fn (cell (F.nat p).hom) := by
  simp only [underNat, Iso.trans_hom, cell_comp, eqToIso.hom, cell_eqToHom, one_mul, mul_one,
    Functor.mapIso_hom]
  rfl

/-- The image of a transformation under a 2-functor. -/
def under (U : M.Fun i j) {V W : M.Fun j l} (F : Trans V W) : Trans (U.comp V) (U.comp W) where
  app x := (U.fn.map _ _).obj (F.app x)
  nat p := underNat U F p
  natural {x y p q} θ := by
    have h := congrArg (mapFun U.fn) (F.cell_natural θ)
    rw [map_mul, map_mul, mapFun_left, mapFun_right, left_cell, right_cell, ← cell_underNat,
      ← cell_underNat] at h
    exact cell_injective ((cell_comp _ _).trans (h.trans (cell_comp _ _).symm))
  nat_id x := (cell_underNat U F _).trans (by rw [F.nat_id, map_one])
  nat_comp p q := by
    refine (cell_underNat U F _).trans ?_
    rw [F.nat_comp, map_mul, mapFun_right, mapFun_left, ← mapFun_cell, ← mapFun_cell,
      ← cell_underNat, ← cell_underNat]
    rfl
  app_act r x := (map_obj_heq U.fn (V.obj_act r x) (W.obj_act r x) (F.app_act r x)).trans
    (U.fn_act_obj r _)
  nat_act r x y p := by
    refine (cell_underNat U F _).trans ?_
    rw [F.nat_act, U.mapFun_act, ← cell_underNat]
    rfl
  nat_edge φ x := (cell_underNat U F _).trans ((congrArg (mapFun U.fn) (F.nat_edge φ x)).trans
    (U.fn_swap φ _))

/-- The image of an identity. -/
theorem under_id (U : M.Fun i j) (V : M.Fun j l) : under U (Trans.id V) = Trans.id (U.comp V) :=
  ext' (fun _ => U.fn.map_id _) fun p => (cell_underNat U _ p).trans
    ((congrArg (mapFun U.fn) (cell_id_nat p)).trans ((map_one _).trans (cell_id_nat p).symm))

/-- The image of a composite. -/
theorem under_comp (U : M.Fun i j) {V W X : M.Fun j l} (F : Trans V W) (G : Trans W X) :
    under U (F.comp G) = (under U F).comp (under U G) :=
  ext' (fun _ => U.fn.map_comp _ _) fun p => by
    refine (cell_underNat U _ p).trans ((congrArg (mapFun U.fn) (F.cell_compNat G p)).trans ?_)
    rw [map_mul, mapFun_left, mapFun_right, ← mapFun_cell, ← mapFun_cell, ← cell_underNat,
      ← cell_underNat]
    exact ((under U F).cell_compNat (under U G) p).symm

/-- The image under the identity. -/
theorem id_under {U V : M.Fun i j} (F : Trans U V) : under (Fun.id M i) F = F :=
  ext' (fun _ => rfl) fun p => (cell_underNat _ F p).trans rfl

/-- The image under a composite. -/
theorem under_under (U : M.Fun i j) (V : M.Fun j l) {W X : M.Fun l m} (F : Trans W X) :
    under U (under V F) = under (U.comp V) F :=
  ext' (fun _ => rfl) fun p => (cell_underNat U _ p).trans
    ((congrArg (mapFun U.fn) (cell_underNat V F p)).trans (cell_underNat (U.comp V) F p).symm)

/-- The restriction of a transformation along a 2-functor. -/
def after {U V : M.Fun i j} (F : Trans U V) (W : M.Fun j l) : Trans (U.comp W) (V.comp W) where
  app x := F.app (W.obj x)
  nat p := F.nat ((W.fn.map _ _).obj p)
  natural θ := F.natural ((W.fn.map _ _).map θ)
  nat_id x := (F.cell_nat_heq rfl rfl (heq_of_eq (W.fn.map_id x))).trans (F.nat_id _)
  nat_comp p q := (F.cell_nat_heq rfl rfl (heq_of_eq (W.fn.map_comp p q))).trans (F.nat_comp _ _)
  app_act r x := (F.app_heq (W.obj_act r x)).trans (F.app_act r _)
  nat_act r x y p := (F.cell_nat_heq (W.obj_act r x) (W.obj_act r y) (W.fn_act_obj r p)).trans
    (F.nat_act r _)
  nat_edge φ x := (F.cell_nat_heq (W.obj_act _ x) (W.obj_act _ x) (W.fn_edge φ x)).trans
    (F.nat_edge φ _)

/-- An isomorphism of transformations from its components. -/
def isoMk {U V : M.Fun i j} {F G : Trans U V} (e : ∀ x, F.app x ≅ G.app x)
    (h : ∀ {x y : M.hom j} (p : x ⟶ y), right ((V.fn.map x y).obj p) (cell (e x).hom) *
      cell (G.nat p).hom = cell (F.nat p).hom * left ((U.fn.map x y).obj p) (cell (e y).hom))
    (h' : ∀ (r : S) (x : M.hom j), cell (e (M.act r x)).hom = mapFun (M.fn r) (cell (e x).hom)) :
    F ≅ G :=
  have e₁ (x : M.hom j) : cell (e x).hom * cell (e x).inv = 1 := by
    rw [← cell_comp, Iso.hom_inv_id, cell_id]
  have e₂ (x : M.hom j) : cell (e x).inv * cell (e x).hom = 1 := by
    rw [← cell_comp, Iso.inv_hom_id, cell_id]
  { hom := ⟨fun x => (e x).hom, mem_modifications h h'⟩
    inv := ⟨fun x => (e x).inv, mem_modifications
      (fun {x y} p => by
        have h₁ := congrArg (right ((V.fn.map x y).obj p)) (e₂ x)
        have h₂ := congrArg (left ((U.fn.map x y).obj p)) (e₁ y)
        rw [map_mul, map_one] at h₁ h₂
        rw [← mul_one (cell (F.nat p).hom), ← h₂, ← mul_assoc (cell (F.nat p).hom), ← h,
          ← mul_assoc, ← mul_assoc, h₁, one_mul])
      fun r x => by
        have h₁ := e₂ (M.act r x)
        have h₂ := congrArg (mapFun (M.fn r)) (e₁ x)
        rw [map_mul, map_one] at h₂
        rw [← mul_one (cell (e (M.act r x)).inv), ← h₂, ← mul_assoc, ← h', h₁, one_mul]⟩
    hom_inv_id := Subtype.ext (funext fun x => (e x).hom_inv_id)
    inv_hom_id := Subtype.ext (funext fun x => (e x).inv_hom_id) }

/-- The interchange of two transformations. -/
def cross {U U' : M.Fun i j} {V V' : M.Fun j l} (F : Trans U U') (G : Trans V V') :
    (F.after V).comp (under U' G) ≅ (under U G).comp (F.after V') :=
  isoMk (fun x => F.nat (G.app x))
    (fun {x y} p => by
      have h := F.cell_natural (G.nat p).hom
      rw [F.nat_comp, F.nat_comp, ← mapFun_cell, ← mapFun_cell, ← cell_underNat,
        ← cell_underNat] at h
      refine (congrArg (_ * ·) ((under U G).cell_compNat (F.after V') p)).trans (Eq.trans ?_
        (congrArg (· * _) ((F.after V).cell_compNat (under U' G) p)).symm)
      refine (mul_assoc _ _ _).symm.trans (h.symm.trans (mul_assoc _ _ _).symm))
    fun r x => (F.cell_nat_heq (V.obj_act r x) (V'.obj_act r x) (G.app_act r x)).trans
      (F.nat_act r _)

end Trans

/-- The image of a modification under a 2-functor. -/
def mapUnder (U : M.Fun i j) {V W : M.Fun j l} {F G : Trans V W} (Γ : F ⟶ G) :
    Trans.under U F ⟶ Trans.under U G :=
  ⟨fun x => (U.fn.map _ _).map (component Γ x), mem_modifications
    (fun {x y} p => by
      have h := congrArg (mapFun U.fn) (cell_modification Γ p)
      rw [map_mul, map_mul, mapFun_right, mapFun_left, ← Trans.cell_underNat,
        ← Trans.cell_underNat] at h
      exact h)
    fun r x => (congrArg (mapFun U.fn) (cell_modification_act Γ r x)).trans (U.mapFun_act r _)⟩

/-- The components of a modification do not depend on the names of objects. -/
theorem cell_component_congr {U V : M.Fun i j} {F G : Trans U V} (Γ : F ⟶ G) {x y : M.hom j}
    (h : x = y) : cell (component Γ x) = cell (component Γ y) := by
  subst h
  rfl

/-- The restriction of a modification along a 2-functor. -/
def mapAfter {U V : M.Fun i j} {F G : Trans U V} (Γ : F ⟶ G) (W : M.Fun j l) :
    F.after W ⟶ G.after W :=
  ⟨fun x => component Γ (W.obj x), mem_modifications
    (fun p => cell_modification Γ ((W.fn.map _ _).obj p))
    fun r x => (cell_component_congr Γ (W.obj_act r x)).trans (cell_modification_act Γ r _)⟩

end ActedFamily

end FurtherProofs.MultifusionClassification
