/-
The image of free left modules over an algebroid under a strict functor.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.FamilyMaps
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.HomWords
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.ModuleWords

/-!
# Images of free left modules

A strict functor of linear Gray monoids carries free left modules over an algebroid to such modules
over the image of the algebroid, by strict 2-functors that commute with the actions on the right.

## Main definitions

* `Algebroid.mapModules Φ hA hA'`: the image of free left modules, as a strict 2-functor.
* `Algebroid.mapFamily Φ hA f hA'`: the image of free left modules with the action on the right.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification.Algebroid

open GrayCategories (mkTwoFun)
open Cells (left right tensorLeft tensorRight mapFun)
open ModuleHom (left_of_arr right_of_arr cell_of_cell cross_of_arr component maps_ext)

variable {k : Type w} [Field k]

section

variable {B C : LinearTwoCat.{w, u} k} {F : B → C} (Φ : LinearTwoFun B C F)
  {p : Quiver.Total B} {q : Quiver.Total C} (h : mapArr Φ p = q) {a b : B} {f g : a ⟶ b} (η : f ⟶ g)

include h

/-- A strict 2-functor preserves whiskering on the left. -/
theorem mapFun_left_hom (h' : p.right = a) : mapFun Φ (left p.hom (Cells.cell η)) =
    left q.hom (mapFun Φ (Cells.cell η)) :=
  (mapFun_left_of_eq Φ h' p.hom η).trans (DFunLike.congr_fun (left_of_arr h) _)

/-- A strict 2-functor preserves whiskering on the right. -/
theorem mapFun_right_hom (h' : b = p.left) : mapFun Φ (right p.hom (Cells.cell η)) =
    right q.hom (mapFun Φ (Cells.cell η)) :=
  (mapFun_right_of_eq Φ h' p.hom η).trans (DFunLike.congr_fun (right_of_arr h) _)

end

variable {D D' : LinearGrayCat.{w, u} k (Fin 1)} (Φ : LinearGrayCat.Functor D D')

section

variable {G : Type u} {A : Algebroid D G} {X Y Z : G × D.hom 0 0}

namespace ModuleHom

/-- The values of the image of a homomorphism. -/
def mapApp (p : A.ModuleHom X Y) (g : G) :
    (A.map Φ).value (X.1, Φ.obj 0 0 X.2) g ⟶ (A.map Φ).value (Y.1, Φ.obj 0 0 Y.2) g :=
  castArr (((Φ.fn 0 0).map _ _).obj (p.app g)) (Φ.obj_tensor _ _) (Φ.obj_tensor _ _)

/-- The values of the image of a homomorphism, with their ends. -/
theorem arr_mapApp (p : A.ModuleHom X Y) (g : G) :
    arr (p.mapApp Φ g) = mapArr (Φ.fn 0 0) (arr (p.app g)) := arr_castArr _ _ _

/-- The commutation of the image of a homomorphism with the actions. -/
def mapNat (p : A.ModuleHom X Y) (g h : G) :
    (A.map Φ).action (X.1, Φ.obj 0 0 X.2) g h ≫ p.mapApp Φ g ≅
      ((D'.left ((A.map Φ).obj g h)).map _ _).obj (p.mapApp Φ h) ≫
        (A.map Φ).action (Y.1, Φ.obj 0 0 Y.2) g h :=
  castIso (((Φ.fn 0 0).map _ _).mapIso (p.nat g h))
    (by
      refine (congrArg arr ((Φ.fn 0 0).map_comp _ _)).trans ?_
      rw [arr_comp_eq, arr_comp_eq, arr_map_action, arr_mapApp]
      rfl)
    (by
      refine (congrArg arr ((Φ.fn 0 0).map_comp _ _)).trans ?_
      rw [arr_comp_eq, arr_comp_eq, arr_map_action]
      refine congrArg (hcomp · _) ((mapArr_leftArr Φ (A.obj g h) (arr (p.app h))).trans ?_)
      exact congrArg (leftArr D' _) (arr_mapApp Φ p h).symm)

/-- The commutation of the image of a homomorphism, in words. -/
theorem cell_mapNat (p : A.ModuleHom X Y) (g h : G) :
    Cells.cell (p.mapNat Φ g h).hom = mapFun (Φ.fn 0 0) (Cells.cell (p.nat g h).hom) :=
  cell_of_cell (cell_castIso_hom _ _ _)

/-- The image of a homomorphism. -/
def map (p : A.ModuleHom X Y) :
    (A.map Φ).ModuleHom (X.1, Φ.obj 0 0 X.2) (Y.1, Φ.obj 0 0 Y.2) where
  app := p.mapApp Φ
  nat := p.mapNat Φ
  nat_mul g h l := by
    obtain ⟨_, _, h₁, h₂⟩ := exists_isOver_nat Φ (arr_mapApp Φ p) (cell_mapNat Φ p) g h l
    exact h₁.map_eq h₂ (p.nat_mul g h l)

/-- The values of the image of a homomorphism, with their ends. -/
theorem arr_map_app (p : A.ModuleHom X Y) (g : G) :
    arr ((p.map Φ).app g) = mapArr (Φ.fn 0 0) (arr (p.app g)) := arr_mapApp Φ p g

/-- The commutation of the image of a homomorphism, in words. -/
theorem cell_map_nat (p : A.ModuleHom X Y) (g h : G) :
    Cells.cell ((p.map Φ).nat g h).hom = mapFun (Φ.fn 0 0) (Cells.cell (p.nat g h).hom) :=
  cell_mapNat Φ p g h

/-- Whiskering an image with the action on an image. -/
theorem left_map_action (g h : G) {b : D.hom 0 0} {p q : A.value X g ⟶ b} (θ : p ⟶ q) :
    left ((A.map Φ).action (X.1, Φ.obj 0 0 X.2) g h) (mapFun (Φ.fn 0 0) (Cells.cell θ)) =
      mapFun (Φ.fn 0 0) (left (A.action X g h) (Cells.cell θ)) :=
  (mapFun_left_hom (Φ.fn 0 0) (p := arr (A.action X g h)) (arr_map_action Φ X g h).symm θ rfl).symm

/-- Whiskering an image with the action on an image. -/
theorem right_map_action (g h : G) {b : D.hom 0 0} {p q : b ⟶ D.tensor (A.obj g h) (A.value X h)}
    (θ : p ⟶ q) :
    right ((A.map Φ).action (X.1, Φ.obj 0 0 X.2) g h) (mapFun (Φ.fn 0 0) (Cells.cell θ)) =
      mapFun (Φ.fn 0 0) (right (A.action X g h) (Cells.cell θ)) :=
  (mapFun_right_hom (Φ.fn 0 0) (p := arr (A.action X g h)) (arr_map_action Φ X g h).symm θ
    rfl).symm

/-- The image of a map of homomorphisms. -/
def mapMap {p q : A.ModuleHom X Y} (κ : p ⟶ q) : p.map Φ ⟶ q.map Φ :=
  ⟨fun g => castCell (((Φ.fn 0 0).map _ _).map (component κ g)) (arr_map_app Φ p g).symm
    (arr_map_app Φ q g).symm, mem_maps fun g h => by
      have e (g : G) : Cells.cell (castCell (((Φ.fn 0 0).map _ _).map (component κ g))
          (arr_map_app Φ p g).symm (arr_map_app Φ q g).symm) =
            mapFun (Φ.fn 0 0) (Cells.cell (component κ g)) := cell_of_cell (cell_castCell _ _ _)
      refine (congrArg₂ (left _ · * ·) (e g) (cell_map_nat Φ q g h)).trans (Eq.trans ?_
        (congrArg₂ (fun x y => x * right _ (tensorLeft D' _ y)) (cell_map_nat Φ p g h) (e h)).symm)
      refine (congrArg (· * _) (left_map_action Φ g h _)).trans (((map_mul _ _ _).symm.trans
        ((congrArg (mapFun (Φ.fn 0 0)) (cell_maps κ g h)).trans (map_mul _ _ _))).trans
          (congrArg (_ * ·) ?_))
      refine (right_map_action Φ g h
        (((D.left (A.obj g h)).map _ _).map (component κ h))).symm.trans ?_
      exact congrArg (right _)
        (Cells.mapFun_tensorLeft Φ (A.obj g h) (Cells.cell (component κ h)))⟩

/-- The image of a map of homomorphisms, in words. -/
theorem cell_mapMap {p q : A.ModuleHom X Y} (κ : p ⟶ q) (g : G) :
    Cells.cell (component (mapMap Φ κ) g) = mapFun (Φ.fn 0 0) (Cells.cell (component κ g)) :=
  cell_of_cell (cell_castCell _ _ _)

variable (A X) in
/-- Images preserve identities. -/
theorem map_id : (ModuleHom.id (A := A) X).map Φ = ModuleHom.id (X.1, Φ.obj 0 0 X.2) :=
  ModuleHom.ext' (fun g => eq_of_arr ((arr_map_app Φ (ModuleHom.id X) g).trans
      ((mapArr_id (Φ.fn 0 0) (A.value X g)).trans
        (congrArg (fun x => arr (𝟙 x)) (Φ.obj_tensor _ _))))) fun g h => by
    refine (cell_map_nat Φ (ModuleHom.id X) g h).trans ?_
    exact (congrArg (mapFun (Φ.fn 0 0)) (cell_id_nat g h)).trans
      ((map_one _).trans (cell_id_nat (A := A.map Φ) g h).symm)

/-- Images preserve composition. -/
theorem map_comp (p : A.ModuleHom X Y) (q : A.ModuleHom Y Z) :
    (p.comp q).map Φ = (p.map Φ).comp (q.map Φ) :=
  ModuleHom.ext' (fun g => eq_of_arr ((arr_map_app Φ (p.comp q) g).trans
      ((congrArg arr ((Φ.fn 0 0).map_comp (p.app g) (q.app g))).trans (arr_comp
        (arr_map_app Φ p g).symm (arr_map_app Φ q g).symm)))) fun g h => by
    refine (cell_map_nat Φ (p.comp q) g h).trans ((congrArg (mapFun (Φ.fn 0 0))
      (p.cell_compNat q g h)).trans ((map_mul _ _ _).trans
        ((congrArg₂ (· * ·) ?_ ?_).trans ((p.map Φ).cell_compNat (q.map Φ) g h).symm)))
    · exact (mapFun_right_hom (Φ.fn 0 0) (p := arr (q.app g)) (arr_map_app Φ q g).symm
        (p.nat g h).hom rfl).trans (congrArg (right _) (cell_map_nat Φ p g h).symm)
    · refine (mapFun_left_hom (Φ.fn 0 0) (p := arr (((D.left (A.obj g h)).map _ _).obj (p.app h)))
        (q := arr (((D'.left ((A.map Φ).obj g h)).map _ _).obj ((p.map Φ).app h))) ?_
          (q.nat g h).hom rfl).trans (congrArg (left _) (cell_map_nat Φ q g h).symm)
      exact (mapArr_leftArr Φ _ (arr (p.app h))).trans
        (congrArg (leftArr D' _) (arr_map_app Φ p h).symm)

variable (A X Y) in
/-- The functor on homomorphisms of the image of free left modules. -/
def mapFunctor :
    A.ModuleHom X Y ⥤ (A.map Φ).ModuleHom (X.1, Φ.obj 0 0 X.2) (Y.1, Φ.obj 0 0 Y.2) where
  obj := map Φ
  map := mapMap Φ
  map_id p := maps_ext fun g => by
    refine (cell_mapMap Φ (𝟙 p) g).trans ?_
    exact (congrArg (mapFun (Φ.fn 0 0)) (Cells.cell_id _)).trans
      ((map_one _).trans (Cells.cell_id _).symm)
  map_comp κ κ' := maps_ext fun g => by
    refine (cell_mapMap Φ (κ ≫ κ') g).trans ?_
    refine (congrArg (mapFun (Φ.fn 0 0)) (Cells.cell_comp _ _)).trans ?_
    refine ((map_mul _ _ _).trans ?_).trans (Cells.cell_comp _ _).symm
    exact (congrArg₂ (· * ·) (cell_mapMap Φ κ g) (cell_mapMap Φ κ' g)).symm

/-- Images of homomorphisms are linear. -/
theorem mapFunctor_linear : (mapFunctor Φ A X Y).Additive ∧ (mapFunctor Φ A X Y).Linear k :=
  ⟨⟨fun {p q κ κ'} => Subtype.ext (funext fun g => by
      have := ((Φ.fn 0 0).linear (A.value X g) (A.value Y g)).1
      exact (congrArg (castCell · _ _) (((Φ.fn 0 0).map _ _).map_add
        (f := component κ g) (g := component κ' g))).trans (castCell_add _ _ _ _))⟩,
    ⟨fun κ c => Subtype.ext (funext fun g => by
      have := ((Φ.fn 0 0).linear (A.value X g) (A.value Y g)).1
      have := ((Φ.fn 0 0).linear (A.value X g) (A.value Y g)).2
      exact (congrArg (castCell · _ _) (((Φ.fn 0 0).map _ _).map_smul c (component κ g))).trans
        (castCell_smul _ _ _ _))⟩⟩

/-- Images preserve whiskering on the left. -/
theorem cell_mapMap_whiskerLeft (p : A.ModuleHom X Y) {q q' : A.ModuleHom Y Z} (κ : q ⟶ q')
    (g : G) : Cells.cell (component (mapMap Φ (ModuleHom.whiskerLeft p κ)) g) =
      Cells.cell (component (ModuleHom.whiskerLeft (p.map Φ) (mapMap Φ κ)) g) := by
  refine (cell_mapMap Φ _ g).trans ((congrArg (mapFun (Φ.fn 0 0)) (Cells.left_cell _ _).symm).trans
    ((mapFun_left_hom (Φ.fn 0 0) (p := arr (p.app g)) (arr_map_app Φ p g).symm (component κ g)
      rfl).trans (Eq.trans ?_ (Cells.left_cell _ _))))
  exact congrArg (left _) (cell_mapMap Φ κ g).symm

/-- Images preserve whiskering on the right. -/
theorem cell_mapMap_whiskerRight {p p' : A.ModuleHom X Y} (κ : p ⟶ p') (q : A.ModuleHom Y Z)
    (g : G) : Cells.cell (component (mapMap Φ (ModuleHom.whiskerRight κ q)) g) =
      Cells.cell (component (ModuleHom.whiskerRight (mapMap Φ κ) (q.map Φ)) g) := by
  refine (cell_mapMap Φ _ g).trans ((congrArg (mapFun (Φ.fn 0 0)) (Cells.right_cell _ _).symm).trans
    ((mapFun_right_hom (Φ.fn 0 0) (p := arr (q.app g)) (arr_map_app Φ q g).symm (component κ g)
      rfl).trans (Eq.trans ?_ (Cells.right_cell _ _))))
  exact congrArg (right _) (cell_mapMap Φ κ g).symm

end ModuleHom

variable (hA : A.IsCoherent) (hA' : (A.map Φ).IsCoherent)

/-- The image of a free left module. -/
def mapModule (X : modules hA) : modules hA' := (X.1, Φ.obj 0 0 X.2)

/-- The image of free left modules. -/
def mapModules : LinearTwoFun (modules hA) (modules hA') (mapModule Φ hA hA') :=
  mkTwoFun _ (fun X Y => ModuleHom.mapFunctor Φ A X Y)
    (fun _ _ => ModuleHom.mapFunctor_linear Φ)
    (fun X => ModuleHom.map_id Φ A X)
    (fun p q => ModuleHom.map_comp Φ p q)
    (fun p q q' κ => ModuleHom.maps_heq (ModuleHom.map_comp Φ p q) (ModuleHom.map_comp Φ p q')
      (ModuleHom.cell_mapMap_whiskerLeft Φ p κ))
    (fun {_ _ _ p p'} κ q => ModuleHom.maps_heq (ModuleHom.map_comp Φ p q)
      (ModuleHom.map_comp Φ p' q) (ModuleHom.cell_mapMap_whiskerRight Φ κ q))

/-- The values of the image of a homomorphism, with their ends. -/
theorem arr_mapModules_app {X Y : modules hA} (p : X ⟶ Y) (g : G) :
    arr (ModuleHom.app (((mapModules Φ hA hA').map X Y).obj p) g) =
      mapArr (Φ.fn 0 0) (arr (ModuleHom.app p g)) := ModuleHom.arr_map_app Φ p g

/-- The commutation of the image of a homomorphism, in words. -/
theorem cell_mapModules_nat {X Y : modules hA} (p : X ⟶ Y) (g h : G) :
    Cells.cell (ModuleHom.nat (((mapModules Φ hA hA').map X Y).obj p) g h).hom =
      mapFun (Φ.fn 0 0) (Cells.cell (ModuleHom.nat p g h).hom) := ModuleHom.cell_map_nat Φ p g h

/-- The image of a map of homomorphisms, in words. -/
theorem cell_mapModules_component {X Y : modules hA} {p q : X ⟶ Y} (α : p ⟶ q) (g : G) :
    Cells.cell (ModuleHom.component (((mapModules Φ hA hA').map X Y).map α) g) =
      mapFun (Φ.fn 0 0) (Cells.cell (ModuleHom.component α g)) := ModuleHom.cell_mapMap Φ α g

/-- Images commute with products on the right, on objects. -/
theorem mapModule_actObj (r : D.hom 0 0) (X : modules hA) :
    mapModule Φ hA hA' (actObj hA r X) = actObj hA' (Φ.obj 0 0 r) (mapModule Φ hA hA' X) :=
  congrArg (Prod.mk X.1) (Φ.obj_tensor _ _)

/-- Images commute with products on the right. -/
theorem mapModules_act (r : D.hom 0 0) (X Y : modules hA) :
    (actFun hA r).map X Y ⋙ (mapModules Φ hA hA').map _ _ ≍
      (mapModules Φ hA hA').map X Y ⋙ (actFun hA' (Φ.obj 0 0 r)).map _ _ := by
  refine ModuleHom.functor_heq (mapModule_actObj Φ hA hA' r X) (mapModule_actObj Φ hA hA' r Y)
    (fun p g => ?_) (fun p g h => ?_) fun α g => ?_
  · refine (ModuleHom.arr_map_app Φ (ModuleHom.act r p) g).trans
      (Eq.trans ?_ (ModuleHom.arr_actApp (Φ.obj 0 0 r) (ModuleHom.map Φ p) g).symm)
    exact (congrArg (mapArr _) (ModuleHom.arr_actApp r p g)).trans ((mapArr_rightArr Φ _ _).trans
      (congrArg (rightArr D' _) (ModuleHom.arr_map_app Φ p g).symm))
  · refine (ModuleHom.cell_map_nat Φ (ModuleHom.act r p) g h).trans
      (Eq.trans ?_ (ModuleHom.cell_actNat (Φ.obj 0 0 r) (ModuleHom.map Φ p) g h).symm)
    exact (congrArg (mapFun _) (ModuleHom.cell_actNat r p g h)).trans
      ((Cells.mapFun_tensorRight Φ _ _).trans
        (congrArg (tensorRight D' _) (ModuleHom.cell_map_nat Φ p g h).symm))
  · refine (ModuleHom.cell_mapMap Φ (ModuleHom.actMap r α) g).trans
      (Eq.trans ?_ (ModuleHom.cell_actMap (Φ.obj 0 0 r) (ModuleHom.mapMap Φ α) g).symm)
    exact (congrArg (mapFun _) (ModuleHom.cell_actMap r α g)).trans
      ((Cells.mapFun_tensorRight Φ _ _).trans
        (congrArg (tensorRight D' _) (ModuleHom.cell_mapMap Φ α g).symm))

/-- Images commute with products with 1-morphisms on the right. -/
theorem mapModules_edge {r s : D.hom 0 0} (φ : r ⟶ s) (X : modules hA) :
    ((mapModules Φ hA hA').map _ _).obj (actEdge hA φ X) ≍
      actEdge hA' (((Φ.fn 0 0).map r s).obj φ) (mapModule Φ hA hA' X) := by
  refine ModuleHom.heq_of_arr (mapModule_actObj Φ hA hA' r X) (mapModule_actObj Φ hA hA' s X)
    (fun g => ?_) fun g h => ?_
  · refine (ModuleHom.arr_map_app Φ (actEdge hA φ X) g).trans
      (Eq.trans ?_ (arr_actEdge hA' (((Φ.fn 0 0).map r s).obj φ) (mapModule Φ hA hA' X) g).symm)
    refine (congrArg (mapArr _) (arr_actEdge hA φ X g)).trans ((mapArr_leftArr Φ _ _).trans ?_)
    exact congrArg (leftArr D' · _) (Φ.obj_tensor _ _)
  · refine (ModuleHom.cell_map_nat Φ (actEdge hA φ X) g h).trans (Eq.trans ?_
      (cell_actEdge hA' (((Φ.fn 0 0).map r s).obj φ) (mapModule Φ hA hA' X) g h).symm)
    exact (congrArg (mapFun _) (cell_actEdge hA φ X g h)).trans ((Cells.mapFun_cross Φ _ _).trans
      (cross_of_arr_left (arr_map_action Φ X g h).symm _))

/-- Images preserve the naturality of products with 1-morphisms on the right. -/
theorem mapModules_swap {r s : D.hom 0 0} (φ : r ⟶ s) {X Y : modules hA} (p : X ⟶ Y) :
    Cells.cell (((mapModules Φ hA hA').map _ _).map (actSwap hA φ p).hom) =
      Cells.cell (actSwap hA' (((Φ.fn 0 0).map r s).obj φ)
        (((mapModules Φ hA hA').map X Y).obj p)).hom := by
  have eX (r : D.hom 0 0) := mapModule_actObj Φ hA hA' r X
  have eY (r : D.hom 0 0) := mapModule_actObj Φ hA hA' r Y
  refine ModuleHom.cell_congr (eX r) (eY s) ?_ ?_ fun g => ?_
  · exact (heq_of_eq ((mapModules Φ hA hA').map_comp _ _)).trans (LinearTwoCat.heq_comp
      (eX r) (eY r) (eY s) (LinearTwoCat.heq_obj (eX r) (eY r) (mapModules_act Φ hA hA' r X Y) p)
        (mapModules_edge Φ hA hA' φ Y))
  · exact (heq_of_eq ((mapModules Φ hA hA').map_comp _ _)).trans (LinearTwoCat.heq_comp
      (eX r) (eX s) (eY s) (mapModules_edge Φ hA hA' φ X)
        (LinearTwoCat.heq_obj (eX s) (eY s) (mapModules_act Φ hA hA' s X Y) p))
  · refine (ModuleHom.cell_mapMap Φ (actSwap hA φ p).hom g).trans (Eq.trans ?_
      (cell_actSwap hA' (((Φ.fn 0 0).map r s).obj φ) (ModuleHom.map Φ p) g).symm)
    exact (congrArg (mapFun _) (cell_actSwap hA φ p g)).trans ((Cells.mapFun_cross Φ _ _).trans
      (cross_of_arr_left (ModuleHom.arr_map_app Φ p g).symm _))

end

variable {ι κ : Type} {G : ι → Type u} {A : ∀ i, Algebroid D (G i)} (hA : ∀ i, (A i).IsCoherent)
  (f : κ → ι) (hA' : ∀ i, ((A (f i)).map Φ).IsCoherent)

/-- The image of free left modules, with the action on the right. -/
def mapFamily : ActedFamily.Map (moduleFamily hA) (moduleFamily hA') f
    ⟨Φ.obj 0 0, fun u => ((Φ.fn 0 0).map _ _).obj u⟩ where
  obj {i} := mapModule Φ (hA (f i)) (hA' i)
  fn i := mapModules Φ (hA (f i)) (hA' i)
  obj_act {i} := mapModule_actObj Φ (hA (f i)) (hA' i)
  fn_act {i} := mapModules_act Φ (hA (f i)) (hA' i)
  fn_edge {i} _ _ := mapModules_edge Φ (hA (f i)) (hA' i)
  fn_swap {i} _ _ φ _ _ := mapModules_swap Φ (hA (f i)) (hA' i) φ

end FurtherProofs.MultifusionClassification.Algebroid
