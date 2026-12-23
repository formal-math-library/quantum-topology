/-
The action of objects on free left modules over an algebroid, on the right.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Modules
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.StrictFunctors

/-!
# Products of free left modules with objects

Free left modules over an algebroid are tensored with objects on the right, by strict 2-functors.

## Main definitions

* `Algebroid.modules hA`: the 2-category of free left modules over a coherent algebroid.
* `Algebroid.actFun hA r`: the product with the object `r` on the right.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open GrayCategories (mkTwoFun)
open Cells (left right tensorLeft tensorRight mapFun left_comp_apply right_comp_apply
  left_right_apply)

section

variable {k : Type w} [Field k] {B C : LinearTwoCat.{w, u} k} {F : B → C} (Φ : LinearTwoFun B C F)
  {a b b' c : B}

/-- The image of a whiskering, with another name for the object in the middle. -/
theorem mapFun_left_of_eq (h : b = b') (f : a ⟶ b) {g g' : b' ⟶ c} (η : g ⟶ g') :
    mapFun Φ (left f (Cells.cell η)) = left ((Φ.map a b).obj f) (mapFun Φ (Cells.cell η)) := by
  subst h
  exact Cells.mapFun_left Φ f η

/-- The image of a whiskering, with another name for the object in the middle. -/
theorem mapFun_right_of_eq (h : b = b') (g : b' ⟶ c) {f f' : a ⟶ b} (η : f ⟶ f') :
    mapFun Φ (right g (Cells.cell η)) = right ((Φ.map b' c).obj g) (mapFun Φ (Cells.cell η)) := by
  subst h
  exact Cells.mapFun_right Φ g η

end

namespace Algebroid

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)} {G : Type u}
  {A : Algebroid D G}

namespace ModuleHom

variable (r : D.hom 0 0) {X Y Z : G × D.hom 0 0}

/-- Whiskering depends only on the 1-morphism with its ends. -/
theorem right_of_arr {B : Type*} [Bicategory B] {a b a' b' : B} {f : a ⟶ b} {f' : a' ⟶ b'}
    (h : arr f = arr f') : right f = right f' := by
  cases h
  rfl

theorem cell_of_cell {B : Type*} [Bicategory B] {a b a' b' : B} {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    {θ : f ⟶ g} {θ' : f' ⟶ g'} (h : cell θ = cell θ') : Cells.cell θ = Cells.cell θ' := by
  cases h
  rfl

/-- Interchange depends only on the second 1-morphism with its ends. -/
theorem cross_of_arr {a a' b b' c c' : D.hom 0 0} (f : a ⟶ a') {g : b ⟶ b'} {g' : c ⟶ c'}
    (h : arr g = arr g') : Cells.cross D f g = Cells.cross D f g' := by
  cases h
  rfl

/-- The action on a product. -/
theorem arr_action_tensor (g h : G) : arr (A.action (X.1, D.tensor X.2 r) g h) =
    rightArr D r (arr (A.action X g h)) := by
  refine (arr_castArr _ _ _).trans ?_
  rw [action, arr_castArr]
  exact (rightArr_rightArr D X.2 r (arr (A.mulHom g h X.1))).symm

/-- The value of the product of a homomorphism with an object on the right. -/
def actApp (p : A.ModuleHom X Y) (g : G) :
    A.value (X.1, D.tensor X.2 r) g ⟶ A.value (Y.1, D.tensor Y.2 r) g :=
  castArr (((D.right r).map _ _).obj (p.app g)) (D.tensor_assoc _ _ _) (D.tensor_assoc _ _ _)

/-- The value of a product, with its ends. -/
theorem arr_actApp (p : A.ModuleHom X Y) (g : G) :
    arr (actApp r p g) = rightArr D r (arr (p.app g)) := arr_castArr _ _ _

/-- The commutation of a product with the actions. -/
def actNat (p : A.ModuleHom X Y) (g h : G) :
    A.action (X.1, D.tensor X.2 r) g h ≫ actApp r p g ≅
      ((D.left (A.obj g h)).map _ _).obj (actApp r p h) ≫ A.action (Y.1, D.tensor Y.2 r) g h :=
  castIso (((D.right r).map _ _).mapIso (p.nat g h))
    (by
      refine (congrArg arr ((D.right r).map_comp _ _)).trans ?_
      rw [arr_comp_eq, arr_comp_eq, arr_action_tensor, arr_actApp]
      rfl)
    (by
      refine (congrArg arr ((D.right r).map_comp _ _)).trans ?_
      rw [arr_comp_eq, arr_comp_eq, arr_action_tensor]
      refine congrArg (hcomp · _) ((leftArr_rightArr D (A.obj g h) r (arr (p.app h))).symm.trans ?_)
      exact congrArg (leftArr D (A.obj g h)) (arr_actApp r p h).symm)

/-- The commutation of a product, in words. -/
theorem cell_actNat (p : A.ModuleHom X Y) (g h : G) :
    Cells.cell (actNat r p g h).hom = tensorRight D r (Cells.cell (p.nat g h).hom) :=
  cell_of_cell (cell_castIso_hom _ _ _)

/-- The associator of a product. -/
theorem associator_tensor (g h l : G) : A.associator (X.1, D.tensor X.2 r) g h l =
    tensorRight D r (A.associator X g h l) := Cells.tensorRight_tensor D _ _ _

/-- The product of a homomorphism with an object on the right. -/
def act (p : A.ModuleHom X Y) : A.ModuleHom (X.1, D.tensor X.2 r) (Y.1, D.tensor Y.2 r) where
  app := actApp r p
  nat := actNat r p
  nat_mul g h l := by
    have e := congrArg (tensorRight D r) (p.nat_mul g h l)
    simp only [map_mul] at e
    rw [cell_actNat, cell_actNat, cell_actNat, associator_tensor, associator_tensor,
      cross_of_arr (A.mulHom g h l) (arr_actApp r p l)]
    have h₁ : D.tensor (A.obj g h) (D.tensor (A.obj h l) (A.value Y l)) =
        D.tensor (A.assoc g h l Y.1).src Y.2 := by
      rw [A.assoc_src, D.tensor_assoc, D.tensor_assoc]
    have h₂ : D.tensor (A.assoc g h l X.1).tgt X.2 = A.value X g :=
      congrArg (D.tensor · X.2) (A.assoc_tgt g h l X.1)
    refine (congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ ?_)).trans (e.trans
      (congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ ?_)).symm)
    · refine (DFunLike.congr_fun (left_of_arr ?_) _).trans (Cells.mapFun_left _ _ _).symm
      exact (congrArg (rightArr D · _) (D.tensor_assoc _ _ _).symm).trans
        (rightArr_rightArr D (A.value X l) r (arr (A.mulHom g h l))).symm
    · rw [← Cells.tensorRight_cross]
      exact (DFunLike.congr_fun (right_of_arr (arr_action_tensor r g l)) _).trans
        (Cells.mapFun_right _ _ _).symm
    · refine (DFunLike.congr_fun (left_of_arr ?_) _).trans
        (mapFun_left_of_eq (D.right r) h₁ _ _).symm
      change leftArr D (A.obj g h) (leftArr D (A.obj h l) (arr (actApp r p l))) =
        rightArr D r (leftArr D (A.obj g h) (leftArr D (A.obj h l) (arr (p.app l))))
      rw [arr_actApp, leftArr_rightArr, leftArr_rightArr]
    · exact (DFunLike.congr_fun (right_of_arr (arr_actApp r p g)) _).trans
        (mapFun_right_of_eq (D.right r) h₂ _ _).symm
    · refine (DFunLike.congr_fun (left_of_arr ?_) _).trans (Cells.mapFun_left _ _ _).symm
      change leftArr D (A.obj g h) (arr (A.action (X.1, D.tensor X.2 r) h l)) =
        rightArr D r (leftArr D (A.obj g h) (arr (A.action X h l)))
      rw [arr_action_tensor, leftArr_rightArr]
    · rw [Cells.tensorLeft_tensorRight]
      exact (DFunLike.congr_fun (right_of_arr (arr_action_tensor r g h)) _).trans
        (Cells.mapFun_right (D.right r) _ _).symm

/-- Whiskering a product with the action on a product. -/
theorem left_action_tensor (g h : G) {b : D.hom 0 0} {p q : A.value X g ⟶ b} (θ : p ⟶ q) :
    left (A.action (X.1, D.tensor X.2 r) g h) (tensorRight D r (Cells.cell θ)) =
      tensorRight D r (left (A.action X g h) (Cells.cell θ)) :=
  (DFunLike.congr_fun (left_of_arr (arr_action_tensor r g h)) _).trans
    (Cells.mapFun_left (D.right r) _ _).symm

/-- Whiskering a product with the action on a product. -/
theorem right_action_tensor (g h : G) {b : D.hom 0 0} {p q : b ⟶ D.tensor (A.obj g h) (A.value X h)}
    (θ : p ⟶ q) :
    right (A.action (X.1, D.tensor X.2 r) g h) (tensorRight D r (Cells.cell θ)) =
      tensorRight D r (right (A.action X g h) (Cells.cell θ)) :=
  (DFunLike.congr_fun (right_of_arr (arr_action_tensor r g h)) _).trans
    (Cells.mapFun_right (D.right r) _ _).symm

/-- The product of a map of homomorphisms with an object on the right. -/
def actMap {p q : A.ModuleHom X Y} (κ : p ⟶ q) : act r p ⟶ act r q :=
  ⟨fun g => castCell (((D.right r).map _ _).map (component κ g)) (arr_actApp r p g).symm
    (arr_actApp r q g).symm, mem_maps fun g h => by
      have e (g : G) : Cells.cell (castCell (((D.right r).map _ _).map (component κ g))
          (arr_actApp r p g).symm (arr_actApp r q g).symm) =
            tensorRight D r (Cells.cell (component κ g)) := cell_of_cell (cell_castCell _ _ _)
      refine (congrArg₂ (left _ · * ·) (e g) (cell_actNat r q g h)).trans (Eq.trans ?_
        (congrArg₂ (fun x y => x * right _ (tensorLeft D _ y)) (cell_actNat r p g h) (e h)).symm)
      rw [left_action_tensor, Cells.tensorLeft_tensorRight, Cells.mapFun_cell (D.left _),
        right_action_tensor, ← map_mul, ← map_mul]
      exact congrArg (tensorRight D r) (cell_maps κ g h)⟩

/-- The product of a map, in words. -/
theorem cell_actMap {p q : A.ModuleHom X Y} (κ : p ⟶ q) (g : G) :
    Cells.cell (component (actMap r κ) g) = tensorRight D r (Cells.cell (component κ g)) :=
  cell_of_cell (cell_castCell _ _ _)

/-- Maps are equal if their values are, in words. -/
theorem maps_ext {p q : A.ModuleHom X Y} {κ κ' : p ⟶ q}
    (h : ∀ g, Cells.cell (component κ g) = Cells.cell (component κ' g)) : κ = κ' :=
  Subtype.ext (funext fun g => Cells.cell_injective (h g))

end ModuleHom

/-- The 2-category of free left modules. -/
abbrev modules (hA : A.IsCoherent) : LinearTwoCat.{w, u} k := (moduleCore hA).toTwoCat

/-- The product of a free left module with an object on the right. -/
def actObj (hA : A.IsCoherent) (r : D.hom 0 0) (X : modules hA) : modules hA :=
  (X.1, D.tensor X.2 r)

open ModuleHom

variable (r : D.hom 0 0)

/-- Products with an object preserve identities. -/
theorem act_id (X : G × D.hom 0 0) : act r (ModuleHom.id (A := A) X) = ModuleHom.id _ :=
  ModuleHom.ext' (fun g => eq_of_arr ((arr_actApp r (ModuleHom.id X) g).trans
      ((congrArg arr ((D.right r).map_id (A.value X g))).trans
        (congrArg (fun x => arr (𝟙 x)) (D.tensor_assoc _ _ _))))) fun g h => by
    refine (cell_actNat r (ModuleHom.id X) g h).trans ?_
    exact (congrArg (tensorRight D r) (cell_id_nat g h)).trans
      ((map_one _).trans (cell_id_nat (A := A) g h).symm)

/-- Products with an object preserve composition. -/
theorem act_comp {X Y Z : G × D.hom 0 0} (p : A.ModuleHom X Y) (q : A.ModuleHom Y Z) :
    act r (p.comp q) = (act r p).comp (act r q) :=
  ModuleHom.ext' (fun g => eq_of_arr ((arr_actApp r (p.comp q) g).trans
      ((congrArg arr ((D.right r).map_comp (p.app g) (q.app g))).trans (arr_comp
        (arr_actApp r p g).symm (arr_actApp r q g).symm)))) fun g h => by
    refine (cell_actNat r (p.comp q) g h).trans ((congrArg (tensorRight D r)
      (p.cell_compNat q g h)).trans ((map_mul _ _ _).trans
        ((congrArg₂ (· * ·) ?_ ?_).trans ((act r p).cell_compNat (act r q) g h).symm)))
    · refine (Cells.mapFun_right (D.right r) _ _).trans ?_
      exact (DFunLike.congr_fun (right_of_arr (arr_actApp r q g).symm) _).trans
        (congrArg (right _) (cell_actNat r p g h).symm)
    · refine (Cells.mapFun_left (D.right r) _ _).trans ?_
      refine (DFunLike.congr_fun (left_of_arr ?_) _).trans
        (congrArg (left _) (cell_actNat r q g h).symm)
      exact (leftArr_rightArr D (A.obj g h) r (arr (p.app h))).symm.trans
        (congrArg (leftArr D (A.obj g h)) (arr_actApp r p h).symm)

/-- The functor on homomorphisms of the product with an object on the right. -/
def actFunctor (X Y : G × D.hom 0 0) :
    A.ModuleHom X Y ⥤ A.ModuleHom (X.1, D.tensor X.2 r) (Y.1, D.tensor Y.2 r) where
  obj := act r
  map := actMap r
  map_id p := maps_ext fun g => by
    refine (cell_actMap r (𝟙 p) g).trans ?_
    exact (congrArg (tensorRight D r) (Cells.cell_id _)).trans
      ((map_one _).trans (Cells.cell_id _).symm)
  map_comp κ κ' := maps_ext fun g => by
    refine (cell_actMap r (κ ≫ κ') g).trans ?_
    refine (congrArg (tensorRight D r) (Cells.cell_comp _ _)).trans ?_
    refine ((map_mul _ _ _).trans ?_).trans (Cells.cell_comp _ _).symm
    exact (congrArg₂ (· * ·) (cell_actMap r κ g) (cell_actMap r κ' g)).symm

section

variable {B : LinearTwoCat.{w, u} k} {a b a' b' : B} {f g : a ⟶ b} {f' g' : a' ⟶ b'}

/-- Names of ends do not change sums. -/
theorem castCell_add (θ κ : f ⟶ g) (hf : arr f = arr f') (hg : arr g = arr g') :
    castCell (θ + κ) hf hg = castCell θ hf hg + castCell κ hf hg := by
  cases hf
  cases hg
  rfl

/-- Names of ends do not change multiples. -/
theorem castCell_smul (c : k) (θ : f ⟶ g) (hf : arr f = arr f') (hg : arr g = arr g') :
    castCell (c • θ) hf hg = c • castCell θ hf hg := by
  cases hf
  cases hg
  rfl

end

/-- Products with an object are linear. -/
theorem actFunctor_linear (X Y : G × D.hom 0 0) :
    (actFunctor (A := A) r X Y).Additive ∧ (actFunctor (A := A) r X Y).Linear k :=
  ⟨⟨fun {p q κ κ'} => Subtype.ext (funext fun g => by
      have := ((D.right (i := 0) r).linear (A.value X g) (A.value Y g)).1
      exact (congrArg (castCell · _ _) (((D.right r).map _ _).map_add
        (f := component κ g) (g := component κ' g))).trans (castCell_add _ _ _ _))⟩,
    ⟨fun κ c => Subtype.ext (funext fun g => by
      have := ((D.right (i := 0) r).linear (A.value X g) (A.value Y g)).1
      have := ((D.right (i := 0) r).linear (A.value X g) (A.value Y g)).2
      exact (congrArg (castCell · _ _) (((D.right r).map _ _).map_smul c (component κ g))).trans
        (castCell_smul _ _ _ _))⟩⟩

variable {X Y Z : G × D.hom 0 0}

/-- Products with an object preserve whiskering on the left. -/
theorem cell_actMap_whiskerLeft (p : A.ModuleHom X Y) {q q' : A.ModuleHom Y Z} (κ : q ⟶ q')
    (g : G) : Cells.cell (component (actMap r (ModuleHom.whiskerLeft p κ)) g) =
      Cells.cell (component (ModuleHom.whiskerLeft (act r p) (actMap r κ)) g) := by
  refine (cell_actMap r _ g).trans ((congrArg (tensorRight D r) (Cells.left_cell _ _).symm).trans
    ((Cells.mapFun_left (D.right r) _ _).trans (Eq.trans ?_ (Cells.left_cell _ _))))
  exact (DFunLike.congr_fun (left_of_arr (arr_actApp r p g).symm) _).trans
    (congrArg (left _) (cell_actMap r κ g).symm)

/-- Products with an object preserve whiskering on the right. -/
theorem cell_actMap_whiskerRight {p p' : A.ModuleHom X Y} (κ : p ⟶ p') (q : A.ModuleHom Y Z)
    (g : G) : Cells.cell (component (actMap r (ModuleHom.whiskerRight κ q)) g) =
      Cells.cell (component (ModuleHom.whiskerRight (actMap r κ) (act r q)) g) := by
  refine (cell_actMap r _ g).trans ((congrArg (tensorRight D r) (Cells.right_cell _ _).symm).trans
    ((Cells.mapFun_right (D.right r) _ _).trans (Eq.trans ?_ (Cells.right_cell _ _))))
  exact (DFunLike.congr_fun (right_of_arr (arr_actApp r q g).symm) _).trans
    (congrArg (right _) (cell_actMap r κ g).symm)

/-- The action of an object on free left modules, on the right. -/
def actFun (hA : A.IsCoherent) (r : D.hom 0 0) :
    LinearTwoFun (modules hA) (modules hA) (actObj hA r) :=
  mkTwoFun _ (fun X Y => actFunctor r X Y)
    (fun X Y => actFunctor_linear r X Y)
    (act_id r)
    (fun p q => act_comp r p q)
    (fun p q q' κ => ModuleHom.maps_heq (act_comp r p q) (act_comp r p q')
      (cell_actMap_whiskerLeft r p κ))
    (fun {_ _ _ p p'} κ q => ModuleHom.maps_heq (act_comp r p q) (act_comp r p' q)
      (cell_actMap_whiskerRight r κ q))

end Algebroid

end FurtherProofs.MultifusionClassification
