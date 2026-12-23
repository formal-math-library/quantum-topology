/-
Free left modules of 1-morphisms and the action of 1-morphisms on free left modules.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Commutant
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.RightAction

/-!
# Free left modules with the action on the right

The 1-morphisms of a linear Gray monoid give homomorphisms of free left modules over an algebroid,
and act on free left modules on the right by transformations.

## Main definitions

* `Algebroid.freeHom A l u`: the homomorphism of free left modules at `l` of a 1-morphism `u`.
* `Algebroid.valueFun hA g`: the values at `g`, as a strict 2-functor.
* `Algebroid.freeFun l hA`: the free left modules at `l`, as a strict 2-functor.
* `moduleFamily hA`: the free left modules over some algebroids, with their action on the right.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open GrayCategories (mkTwoFun)
open Cells (left right tensorLeft tensorRight mapFun left_comp_apply right_comp_apply
  left_right_apply)

namespace Algebroid

open ModuleHom

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)} {G : Type u}

/-- Interchange depends only on the first 1-morphism with its ends. -/
theorem cross_of_arr_left {a a' c c' b b' : D.hom 0 0} {f : a ⟶ a'} {f' : c ⟶ c'}
    (h : arr f = arr f') (g : b ⟶ b') : Cells.cross D f g = Cells.cross D f' g := by
  cases h
  rfl

variable (A : Algebroid D G)

/-- The source of an associator, as a composite of multiplications. -/
theorem arr_dom_assoc (g h l m : G) : arr (A.assoc g h l m).dom =
    arr (((D.right (A.obj l m)).map _ _).obj (A.mulHom g h l) ≫ A.mulHom g l m) := by
  rw [arr_comp_eq, A.assoc_dom]
  exact (congrArg₂ (fun p q => hcomp (rightArr D (A.obj l m) p) q) (arr_castArr _ _ _)
    (arr_castArr _ _ _)).symm

/-- The target of an associator, as a composite of multiplications. -/
theorem arr_cod_assoc (g h l m : G) : arr (A.assoc g h l m).cod =
    arr (((D.left (A.obj g h)).map _ _).obj (A.mulHom h l m) ≫ A.mulHom g h m) := by
  rw [arr_comp_eq, A.assoc_cod]
  exact (congrArg₂ (fun p q => hcomp (leftArr D (A.obj g h) p) q) (arr_castArr _ _ _)
    (arr_castArr _ _ _)).symm

/-- The action on a free left module, with its ends. -/
theorem arr_action (X : G × D.hom 0 0) (g h : G) :
    arr (A.action X g h) = rightArr D X.2 (arr (A.mulHom g h X.1)) := arr_castArr _ _ _

variable (l : G) {s t : D.hom 0 0} (u : s ⟶ t)

/-- The commutation of the product with a 1-morphism. -/
def freeNat (g h : G) : A.action (l, s) g h ≫ ((D.left (A.obj g l)).map s t).obj u ≅
    ((D.left (A.obj g h)).map _ _).obj (((D.left (A.obj h l)).map s t).obj u) ≫
      A.action (l, t) g h :=
  castIso (D.interchange (A.mulHom g h l) u)
    (by
      rw [arr_comp_eq, arr_comp_eq, arr_action]
      rfl)
    (by
      rw [arr_comp_eq, arr_comp_eq, arr_action]
      exact congrArg (hcomp · _) (leftArr_leftArr D (A.obj g h) (A.obj h l) (arr u)).symm)

/-- The commutation of the product with a 1-morphism, in words. -/
theorem cell_freeNat (g h : G) :
    Cells.cell (A.freeNat l u g h).hom = Cells.cross D (A.mulHom g h l) u :=
  cell_of_cell (cell_castIso_hom _ _ _)

/-- The homomorphism of free left modules of a 1-morphism. -/
def freeHom : A.ModuleHom (l, s) (l, t) where
  app g := ((D.left (A.obj g l)).map s t).obj u
  nat := A.freeNat l u
  nat_mul g h m := by
    have e := Cells.cross_natural_left D (A.assoc g h m l).hom u
    rw [cross_of_arr_left (A.arr_dom_assoc g h m l), cross_of_arr_left (A.arr_cod_assoc g h m l),
      Cells.cross_comp_left, Cells.cross_comp_left, Cells.cross_middle] at e
    rw [cell_freeNat, cell_freeNat, cell_freeNat, Cells.tensorLeft_cross, ← mul_assoc]
    refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_).trans (e.symm.trans
      (congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ ?_)))
    · exact DFunLike.congr_fun (left_of_arr
        (rightArr_rightArr D (A.obj m l) s (arr (A.mulHom g h m))).symm) _
    · exact DFunLike.congr_fun (right_of_arr (A.arr_action (l, t) g m)) _
    · refine DFunLike.congr_fun (left_of_arr ?_) _
      change leftArr D _ (leftArr D _ (leftArr D _ (arr u))) = leftArr D _ (arr u)
      rw [leftArr_leftArr, leftArr_leftArr, A.assoc_src, D.tensor_assoc]
    · refine DFunLike.congr_fun (right_of_arr ?_) _
      change leftArr D _ (arr u) = leftArr D _ (arr u)
      rw [A.assoc_tgt]
    · refine DFunLike.congr_fun (left_of_arr ?_) _
      exact (leftArr_rightArr D (A.obj g h) s (arr (A.mulHom h m l))).symm.trans
        (congrArg (leftArr D (A.obj g h)) (A.arr_action (l, s) h m).symm)
    · exact DFunLike.congr_fun (right_of_arr (A.arr_action (l, t) g h).symm) _

namespace ModuleHom

variable {A} {X Y : G × D.hom 0 0}

/-- An isomorphism of homomorphisms from its values. -/
def isoMk {p q : A.ModuleHom X Y} (e : ∀ g, p.app g ≅ q.app g)
    (h : ∀ g h, left (A.action X g h) (Cells.cell (e g).hom) * Cells.cell (q.nat g h).hom =
      Cells.cell (p.nat g h).hom *
        right (A.action Y g h) (tensorLeft D (A.obj g h) (Cells.cell (e h).hom))) : p ≅ q where
  hom := ⟨fun g => (e g).hom, mem_maps h⟩
  inv := ⟨fun g => (e g).inv, mem_maps fun g h' => by
    have e₁ : Cells.cell (e h').hom * Cells.cell (e h').inv = 1 := by
      rw [← Cells.cell_comp, Iso.hom_inv_id, Cells.cell_id]
    have e₂ : Cells.cell (e g).inv * Cells.cell (e g).hom = 1 := by
      rw [← Cells.cell_comp, Iso.inv_hom_id, Cells.cell_id]
    have h₁ := congrArg (fun x => right (A.action Y g h') (tensorLeft D (A.obj g h') x)) e₁
    have h₂ := congrArg (left (A.action X g h')) e₂
    simp only [map_mul, map_one] at h₁ h₂
    rw [← mul_one (left _ _ * _), ← h₁, ← mul_assoc, mul_assoc (left _ _), ← h, ← mul_assoc, h₂,
      one_mul]⟩
  hom_inv_id := Subtype.ext (funext fun g => (e g).hom_inv_id)
  inv_hom_id := Subtype.ext (funext fun g => (e g).inv_hom_id)

end ModuleHom

variable {A}

/-- The map of free left modules of a 2-morphism. -/
def freeMap {u v : s ⟶ t} (α : u ⟶ v) : A.freeHom l u ⟶ A.freeHom l v :=
  ⟨fun g => ((D.left (A.obj g l)).map s t).map α, mem_maps fun g h => by
    have e := Cells.cross_natural_right D (A.mulHom g h l) α
    refine (congrArg (_ * ·) (A.cell_freeNat l v g h)).trans (Eq.trans ?_
      (congrArg (· * _) (A.cell_freeNat l u g h)).symm)
    refine Eq.trans ?_ (e.trans (congrArg (_ * ·) ?_))
    · exact congrArg (· * _) (DFunLike.congr_fun (left_of_arr (A.arr_action (l, s) g h)) _)
    · rw [Cells.tensorLeft_tensor]
      exact DFunLike.congr_fun (right_of_arr (A.arr_action (l, t) g h).symm) _⟩

variable (A s t) in
/-- The functor of free left modules on 1-morphisms. -/
def freeFunctor : (s ⟶ t) ⥤ A.ModuleHom (l, s) (l, t) where
  obj u := A.freeHom l u
  map α := freeMap l α
  map_id u := Subtype.ext (funext fun g => ((D.left (A.obj g l)).map s t).map_id u)
  map_comp α β := Subtype.ext (funext fun g => ((D.left (A.obj g l)).map s t).map_comp α β)

/-- The functor of free left modules is linear. -/
theorem freeFunctor_linear : (A.freeFunctor l s t).Additive ∧ (A.freeFunctor l s t).Linear k :=
  ⟨⟨fun {_ _ α β} => Subtype.ext (funext fun g =>
      ((D.left (A.obj g l)).linear s t).1.map_add (f := α) (g := β))⟩,
    ⟨fun α c => Subtype.ext (funext fun g => ((D.left (A.obj g l)).linear s t).2.map_smul α c)⟩⟩

/-- Free left modules preserve identities. -/
theorem freeHom_id : A.freeHom l (𝟙 s) = ModuleHom.id (l, s) :=
  ModuleHom.ext' (fun g => (D.left (A.obj g l)).map_id s) fun g h =>
    (A.cell_freeNat l (𝟙 s) g h).trans ((Cells.cross_id_right D _ s).trans (cell_id_nat g h).symm)

/-- Free left modules preserve composition. -/
theorem freeHom_comp {t' : D.hom 0 0} (u : s ⟶ t) (v : t ⟶ t') :
    A.freeHom l (u ≫ v) = (A.freeHom l u).comp (A.freeHom l v) :=
  ModuleHom.ext' (fun g => (D.left (A.obj g l)).map_comp u v) fun g h => by
    refine (A.cell_freeNat l (u ≫ v) g h).trans ((Cells.cross_comp_right D _ u v).trans (Eq.trans ?_
      ((A.freeHom l u).cell_compNat (A.freeHom l v) g h).symm))
    refine congrArg₂ (· * ·) (congrArg _ (A.cell_freeNat l u g h).symm) ?_
    exact (DFunLike.congr_fun (left_of_arr (leftArr_leftArr D _ _ (arr u)).symm) _).trans
      (congrArg _ (A.cell_freeNat l v g h).symm)

/-- The free left modules at an element, as a strict 2-functor. -/
def freeFun (hA : A.IsCoherent) : LinearTwoFun (D.hom 0 0) (modules hA) (fun s => (l, s)) :=
  mkTwoFun _ (A.freeFunctor l) (fun _ _ => freeFunctor_linear l) (fun _ => freeHom_id l)
    (fun u v => freeHom_comp l u v)
    (fun u v v' α => maps_heq (freeHom_comp l u v) (freeHom_comp l u v') fun g =>
      GrayWords.cell_map_whiskerLeft (D.left (A.obj g l)) u α)
    (fun {_ _ _ u u'} α v => maps_heq (freeHom_comp l u v) (freeHom_comp l u' v) fun g =>
      GrayWords.cell_map_whiskerRight (D.left (A.obj g l)) α v)

variable (hA : A.IsCoherent)

/-- The values of free left modules at an element, as a strict 2-functor. -/
def valueFun (g : G) : LinearTwoFun (modules hA) (D.hom 0 0) (fun X => A.value X g) :=
  mkTwoFun _ (fun _ _ =>
      { obj := fun p => ModuleHom.app p g
        map := fun κ => component κ g
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl })
    (fun _ _ => ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => HEq.rfl)
    (fun _ _ => HEq.rfl)

/-- A map of homomorphisms of free left modules is determined by the words of its values. -/
theorem ext_valueFun {X Y : modules hA} {p q : X ⟶ Y} {κ κ' : p ⟶ q}
    (h : ∀ g, mapFun (valueFun hA g) (Cells.cell κ) = mapFun (valueFun hA g) (Cells.cell κ')) :
    κ = κ' := maps_ext h

variable {r s : D.hom 0 0} (φ : r ⟶ s)

/-- The action of a 1-morphism on free left modules, on the right. -/
def actEdge (X : modules hA) : actObj hA r X ⟶ actObj hA s X :=
  A.freeHom X.1 (((D.left X.2).map _ _).obj φ)

/-- The value of the action of a 1-morphism, with its ends. -/
theorem arr_actEdge (X : modules hA) (g : G) :
    arr (ModuleHom.app (actEdge hA φ X) g) = leftArr D (A.value X g) (arr φ) :=
  leftArr_leftArr D (A.obj g X.1) X.2 (arr φ)

/-- The commutation of the action of a 1-morphism, in words. -/
theorem cell_actEdge (X : modules hA) (g h : G) :
    Cells.cell (ModuleHom.nat (actEdge hA φ X) g h).hom = Cells.cross D (A.action X g h) φ :=
  (A.cell_freeNat X.1 (((D.left X.2).map _ _).obj φ) g h).trans
    ((Cells.cross_middle D X.2 (A.mulHom g h X.1) φ).symm.trans
      (cross_of_arr_left (A.arr_action X g h).symm φ))

/-- The values of the naturality of the action of a 1-morphism. -/
def swapApp {X Y : modules hA} (p : X ⟶ Y) (g : G) :
    ModuleHom.app (((actFun hA r).map X Y).obj p ≫ actEdge hA φ Y) g ≅
      ModuleHom.app (actEdge hA φ X ≫ ((actFun hA s).map X Y).obj p) g :=
  castIso (D.interchange (ModuleHom.app p g) φ)
    (by
      refine (arr_comp_eq _ _).trans (Eq.trans ?_ (arr_comp_eq _ _).symm)
      exact congrArg₂ hcomp (arr_actApp r p g).symm (arr_actEdge hA φ Y g).symm)
    (by
      refine (arr_comp_eq _ _).trans (Eq.trans ?_ (arr_comp_eq _ _).symm)
      exact congrArg₂ hcomp (arr_actEdge hA φ X g).symm (arr_actApp s p g).symm)

/-- The naturality of the action of a 1-morphism, in words. -/
theorem cell_swapApp {X Y : modules hA} (p : X ⟶ Y) (g : G) :
    Cells.cell (swapApp hA φ p g).hom = Cells.cross D (ModuleHom.app p g) φ :=
  cell_of_cell (cell_castIso_hom _ _ _)

/-- The action of a 1-morphism is natural. -/
def actSwap {X Y : modules hA} (p : X ⟶ Y) :
    ((actFun hA r).map X Y).obj p ≫ actEdge hA φ Y ≅
      actEdge hA φ X ≫ ((actFun hA s).map X Y).obj p :=
  isoMk (swapApp hA φ p) fun g h => by
    rw [cell_swapApp, cell_swapApp]
    refine (congrArg (_ * ·) ((actEdge hA φ X).cell_compNat (act s p) g h)).trans (Eq.trans ?_
      (congrArg (· * _) ((act r p).cell_compNat (actEdge hA φ Y) g h)).symm)
    have e := Cells.cross_natural_left D (ModuleHom.nat p g h).hom φ
    rw [Cells.cross_comp_left, Cells.cross_comp_left] at e
    refine (mul_assoc _ _ _).symm.trans ((congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_).trans
      (e.symm.trans ((congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ ?_)).trans
        (mul_assoc _ _ _).symm)))
    · exact DFunLike.congr_fun (left_of_arr (arr_action_tensor r g h)) _
    · exact (congrArg _ (cell_actEdge hA φ X g h)).trans
        (DFunLike.congr_fun (right_of_arr (arr_actApp s p g)) _)
    · refine (congrArg _ (cell_actNat s p g h)).trans (DFunLike.congr_fun (left_of_arr ?_) _)
      exact (congrArg (leftArr D (A.obj g h)) (arr_actEdge hA φ X h)).trans
        (leftArr_leftArr D (A.obj g h) (A.value X h) (arr φ))
    · refine (DFunLike.congr_fun (right_of_arr ?_) _).trans (congrArg _ (cell_actNat r p g h).symm)
      exact (arr_actEdge hA φ Y g).symm
    · refine (DFunLike.congr_fun (left_of_arr ?_) _).trans
        (congrArg _ (cell_actEdge hA φ Y g h).symm)
      exact (leftArr_rightArr D (A.obj g h) r (arr (ModuleHom.app p h))).symm.trans
        (congrArg (leftArr D (A.obj g h)) (arr_actApp r p h).symm)
    · rw [Cells.tensorLeft_cross]
      exact DFunLike.congr_fun (right_of_arr (arr_action_tensor s g h).symm) _

/-- The naturality of the action of a 1-morphism, in words. -/
theorem cell_actSwap {X Y : modules hA} (p : X ⟶ Y) (g : G) :
    Cells.cell (component (actSwap hA φ p).hom g) = Cells.cross D (ModuleHom.app p g) φ :=
  cell_swapApp hA φ p g

/-- The naturality of the action of a 1-morphism at an identity. -/
theorem cell_actSwap_id (X : modules hA) : Cells.cell (actSwap hA φ (𝟙 X)).hom = 1 := by
  have h : ((actFun hA r).map X X).obj (𝟙 X) ≫ actEdge hA φ X =
      actEdge hA φ X ≫ ((actFun hA s).map X X).obj (𝟙 X) := by
    rw [(actFun hA r).map_id, (actFun hA s).map_id, Strict.id_comp, Strict.comp_id]
  rw [← Cells.cell_eqToHom h]
  refine congrArg _ (ext_valueFun hA fun g => ?_)
  rw [Cells.cell_eqToHom, map_one]
  exact (cell_actSwap hA φ (𝟙 X) g).trans (Cells.cross_id_left D _ φ)

/-- The naturality of the action of a 1-morphism at a composite. -/
theorem cell_actSwap_comp {X Y Z : modules hA} (p : X ⟶ Y) (q : Y ⟶ Z) :
    Cells.cell (actSwap hA φ (p ≫ q)).hom =
      left (((actFun hA r).map X Y).obj p) (Cells.cell (actSwap hA φ q).hom) *
        right (((actFun hA s).map Y Z).obj q) (Cells.cell (actSwap hA φ p).hom) := by
  have h₁ : ((actFun hA r).map X Z).obj (p ≫ q) ≫ actEdge hA φ Z =
      ((actFun hA r).map X Y).obj p ≫ ((actFun hA r).map Y Z).obj q ≫ actEdge hA φ Z := by
    rw [(actFun hA r).map_comp, Strict.assoc]
  have h₂ : (actEdge hA φ X ≫ ((actFun hA s).map X Y).obj p) ≫ ((actFun hA s).map Y Z).obj q =
      actEdge hA φ X ≫ ((actFun hA s).map X Z).obj (p ≫ q) := by
    rw [(actFun hA s).map_comp, Strict.assoc]
  have e : Cells.cell (eqToHom h₁ ≫ ((actFun hA r).map X Y).obj p ◁ (actSwap hA φ q).hom ≫
      eqToHom (Strict.assoc _ _ _).symm ≫ (actSwap hA φ p).hom ▷ ((actFun hA s).map Y Z).obj q ≫
        eqToHom h₂) =
      left (((actFun hA r).map X Y).obj p) (Cells.cell (actSwap hA φ q).hom) *
        right (((actFun hA s).map Y Z).obj q) (Cells.cell (actSwap hA φ p).hom) := by
    simp only [Cells.cell_comp, Cells.cell_eqToHom, one_mul, mul_one, ← Cells.left_cell,
      ← Cells.right_cell]
  rw [← e]
  refine congrArg _ (ext_valueFun hA fun g => ?_)
  rw [e, map_mul, Cells.mapFun_left, Cells.mapFun_right]
  refine (cell_actSwap hA φ (p ≫ q) g).trans ((Cells.cross_comp_left D _ _ φ).trans
    (congrArg₂ (· * ·) ?_ ?_))
  · exact (DFunLike.congr_fun (left_of_arr (arr_actApp r p g).symm) _).trans
      (congrArg _ (cell_actSwap hA φ q g).symm)
  · exact (DFunLike.congr_fun (right_of_arr (arr_actApp s q g).symm) _).trans
      (congrArg _ (cell_actSwap hA φ p g).symm)

end Algebroid

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k (Fin 1)} {G : ι → Type u}
  {A : ∀ i, Algebroid D (G i)}

/-- The free left modules over some algebroids, with the action of `D` on the right. -/
def moduleFamily (hA : ∀ i, (A i).IsCoherent) : ActedFamily.{w, u} k ι (D.hom 0 0) where
  hom i := Algebroid.modules (hA i)
  act {i} := Algebroid.actObj (hA i)
  fn {i} := Algebroid.actFun (hA i)
  edge {i} _ _ := Algebroid.actEdge (hA i)
  swap {i} _ _ φ _ _ := Algebroid.actSwap (hA i) φ
  swap_id φ x := Algebroid.cell_actSwap_id _ φ x
  swap_comp φ _ _ _ p q := Algebroid.cell_actSwap_comp _ φ p q

end FurtherProofs.MultifusionClassification
