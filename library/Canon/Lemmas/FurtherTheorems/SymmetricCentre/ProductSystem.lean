/-
Symmetric monoidal categories from presentations of the products of their objects.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Symmetric monoidal categories from presentations of products

In some categories the product of two objects is described by presentations, none of which is
preferred: an object `E` can be presented as a product of `X` and `Y` in many ways, and the product
of two morphisms depends on presentations of the products of their sources and targets. This file
derives a symmetric monoidal structure in the sense of Mathlib from such a description. Each
constraint is a product of identities with respect to two different presentations.

* `FurtherTheorems.ProductSystem K`: presentations of products in the category `K`.
* `FurtherTheorems.ProductSystem.monoidalCategory`, `FurtherTheorems.ProductSystem.symmetricCategory`:
  the symmetric monoidal structure.
* `FurtherTheorems.ProductSystem.Hom.braided`: a functor that preserves presentations and products of
  morphisms is symmetric monoidal.
-/

namespace FurtherTheorems

open CategoryTheory

universe w w' v v' u u'

/-- Presentations of products in a category. For a presentation `S` of `E` as a product of `X` and
`Y`, a presentation `T` of `E'` as a product of `X'` and `Y'` and morphisms `f : X ⟶ X'`,
`g : Y ⟶ Y'`, the product of `f` and `g` is a morphism `E ⟶ E'`. -/
structure ProductSystem (K : Type u) [Category.{v} K] where
  /-- The presentations of `E` as a product of `X` and `Y`. -/
  Pres (X Y E : K) : Type w
  /-- The product of two morphisms, for a presentation at the source and one at the target. -/
  map {X Y E X' Y' E' : K} (S : Pres X Y E) (T : Pres X' Y' E') (f : X ⟶ X') (g : Y ⟶ Y') :
    E ⟶ E'
  map_id {X Y E : K} (S : Pres X Y E) : map S S (𝟙 X) (𝟙 Y) = 𝟙 E
  map_comp {X Y E X' Y' E' X'' Y'' E'' : K} (S : Pres X Y E) (T : Pres X' Y' E')
    (U : Pres X'' Y'' E'') (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
      map S T f g ≫ map T U f' g' = map S U (f ≫ f') (g ≫ g')
  /-- The presentation with the two factors exchanged. -/
  swap {X Y E : K} (S : Pres X Y E) : Pres Y X E
  map_swap {X Y E X' Y' E' : K} (S : Pres X Y E) (T : Pres X' Y' E') (f : X ⟶ X') (g : Y ⟶ Y') :
    map (swap S) (swap T) g f = map S T f g
  map_swap_swap {X Y E : K} (S : Pres X Y E) : map S (swap (swap S)) (𝟙 X) (𝟙 Y) = 𝟙 E
  /-- The presentations of an object as `X × (Y × Z)` and as `(X × Y) × Z` agree. -/
  IsAssociated {X Y Z F G E : K} (S : Pres X Y F) (T : Pres Y Z G) (U : Pres X G E)
    (V : Pres F Z E) : Prop
  exists_isAssociated {X Y Z F G E : K} (S : Pres X Y F) (T : Pres Y Z G) (V : Pres F Z E) :
    ∃ U : Pres X G E, IsAssociated S T U V
  map_map {X Y Z F G E X' Y' Z' F' G' E' : K} {S : Pres X Y F} {T : Pres Y Z G} {U : Pres X G E}
    {V : Pres F Z E} {S' : Pres X' Y' F'} {T' : Pres Y' Z' G'} {U' : Pres X' G' E'}
    {V' : Pres F' Z' E'} (h : IsAssociated S T U V) (h' : IsAssociated S' T' U' V')
    (f : X ⟶ X') (g : Y ⟶ Y') (k : Z ⟶ Z') :
      map V V' (map S S' f g) k = map U U' f (map T T' g k)
  /-- Of the five ways to present an object as a product of four, if four consecutive ones agree
  with their neighbours, then so do the first and the last. -/
  isAssociated_of_pentagon {A B C D AB BC CD ABC BCD W : K} {ab : Pres A B AB} {bc : Pres B C BC}
    {cd : Pres C D CD} {a_bc : Pres A BC ABC} {ab_c : Pres AB C ABC} {b_cd : Pres B CD BCD}
    {bc_d : Pres BC D BCD} {a_bcd : Pres A BCD W} {abc_d : Pres ABC D W} {ab_cd : Pres AB CD W}
    (h₁ : IsAssociated ab bc a_bc ab_c) (h₂ : IsAssociated a_bc bc_d a_bcd abc_d)
    (h₃ : IsAssociated bc cd b_cd bc_d) (h₄ : IsAssociated ab_c cd ab_cd abc_d) :
      IsAssociated ab b_cd a_bcd ab_cd
  /-- Presentations that agree after exchanges of factors. -/
  isAssociated_of_hexagon {X Y Z XY YZ XZ W : K} {xy : Pres X Y XY} {yz : Pres Y Z YZ}
    {xz : Pres X Z XZ} {x_yz : Pres X YZ W} {xy_z : Pres XY Z W} {y_xz : Pres Y XZ W}
    (h₁ : IsAssociated xy yz x_yz xy_z) (h₂ : IsAssociated (swap xy) xz y_xz xy_z) :
      IsAssociated yz (swap xz) y_xz (swap x_yz)
  /-- The unit object. -/
  unit : K
  /-- The presentation of `X` as a product of the unit object and `X` is the canonical one. -/
  IsUnital {X : K} (S : Pres unit X X) : Prop
  exists_isUnital (X : K) : ∃ S : Pres unit X X, IsUnital S
  map_unital {X Y : K} {S : Pres unit X X} {T : Pres unit Y Y} (hS : IsUnital S) (hT : IsUnital T)
    (f : X ⟶ Y) : map S T (𝟙 unit) f = f
  isAssociated_unital {X Y E : K} {S : Pres unit X X} {T : Pres unit Y Y} (hS : IsUnital S)
    (hT : IsUnital T) (U : Pres X Y E) : IsAssociated (swap S) T U U
  /-- A product of two objects. -/
  obj (X Y : K) : K
  /-- Its presentation. -/
  pres (X Y : K) : Pres X Y (obj X Y)

namespace ProductSystem

variable {K : Type u} [Category.{v} K] (P : ProductSystem.{w} K)

/-- The comparison of two objects that are presented as products of the same objects. -/
def comparison {X Y E E' : K} (S : P.Pres X Y E) (T : P.Pres X Y E') : E ≅ E' where
  hom := P.map S T (𝟙 X) (𝟙 Y)
  inv := P.map T S (𝟙 X) (𝟙 Y)
  hom_inv_id := by rw [P.map_comp, Category.comp_id, Category.comp_id, P.map_id]
  inv_hom_id := by rw [P.map_comp, Category.comp_id, Category.comp_id, P.map_id]

/-- The presentation of `(X × Y) × Z` as `X × (Y × Z)`. -/
noncomputable def assocPres (X Y Z : K) : P.Pres X (P.obj Y Z) (P.obj (P.obj X Y) Z) :=
  (P.exists_isAssociated (P.pres X Y) (P.pres Y Z) (P.pres (P.obj X Y) Z)).choose

theorem isAssociated_assocPres (X Y Z : K) :
    P.IsAssociated (P.pres X Y) (P.pres Y Z) (P.assocPres X Y Z) (P.pres (P.obj X Y) Z) :=
  (P.exists_isAssociated (P.pres X Y) (P.pres Y Z) (P.pres (P.obj X Y) Z)).choose_spec

/-- The canonical presentation of `X` as a product of the unit object and `X`. -/
noncomputable def unitPres (X : K) : P.Pres P.unit X X := (P.exists_isUnital X).choose

theorem isUnital_unitPres (X : K) : P.IsUnital (P.unitPres X) := (P.exists_isUnital X).choose_spec

section Products

variable {P}

theorem comparison_self {X Y E : K} (S : P.Pres X Y E) : (P.comparison S S).hom = 𝟙 E :=
  P.map_id S

theorem map_comparison {X Y E X' Y' E' E'' : K} (S : P.Pres X Y E) (T : P.Pres X' Y' E')
    (U : P.Pres X' Y' E'') (f : X ⟶ X') (g : Y ⟶ Y') :
      P.map S T f g ≫ (P.comparison T U).hom = P.map S U f g := by
  rw [comparison, P.map_comp, Category.comp_id, Category.comp_id]

theorem comparison_map {X Y E E' X' Y' E'' : K} (S : P.Pres X Y E) (T : P.Pres X Y E')
    (U : P.Pres X' Y' E'') (f : X ⟶ X') (g : Y ⟶ Y') :
      (P.comparison S T).hom ≫ P.map T U f g = P.map S U f g := by
  rw [comparison, P.map_comp, Category.id_comp, Category.id_comp]

theorem comparison_comparison {X Y E E' E'' : K} (S : P.Pres X Y E) (T : P.Pres X Y E')
    (U : P.Pres X Y E'') :
      (P.comparison S T).hom ≫ (P.comparison T U).hom = (P.comparison S U).hom :=
  map_comparison S T U (𝟙 X) (𝟙 Y)

theorem map_comparison_left {X Y Z F G E F' E' : K} {S : P.Pres X Y F} {T : P.Pres Y Z G}
    {U : P.Pres X G E} {V : P.Pres F Z E} {S' : P.Pres X Y F'} {U' : P.Pres X G E'}
    {V' : P.Pres F' Z E'} (h : P.IsAssociated S T U V) (h' : P.IsAssociated S' T U' V') :
      P.map V V' (P.comparison S S').hom (𝟙 Z) = (P.comparison U U').hom := by
  rw [comparison, P.map_map h h', P.map_id, comparison]

theorem map_comparison_right {X Y Z F G E G' E' : K} {S : P.Pres X Y F} {T : P.Pres Y Z G}
    {U : P.Pres X G E} {V : P.Pres F Z E} {T' : P.Pres Y Z G'} {U' : P.Pres X G' E'}
    {V' : P.Pres F Z E'} (h : P.IsAssociated S T U V) (h' : P.IsAssociated S T' U' V') :
      P.map U U' (𝟙 X) (P.comparison T T').hom = (P.comparison V V').hom := by
  rw [comparison, ← P.map_map h h', P.map_id, comparison]

theorem comparison_swap {X Y E E' : K} (S : P.Pres X Y E) (T : P.Pres X Y E') :
    (P.comparison (P.swap S) (P.swap T)).hom = (P.comparison S T).hom :=
  P.map_swap S T (𝟙 X) (𝟙 Y)

theorem comparison_swap_swap {X Y E : K} (S : P.Pres X Y E) :
    (P.comparison S (P.swap (P.swap S))).hom = 𝟙 E :=
  P.map_swap_swap S

theorem map_swap_left {X Y E X' Y' E' : K} (S : P.Pres X Y E) (T : P.Pres Y' X' E') (f : X ⟶ X')
    (g : Y ⟶ Y') : P.map (P.swap S) T g f = P.map S (P.swap T) f g := by
  rw [← P.map_swap S (P.swap T), ← map_comparison _ T (P.swap (P.swap T)), comparison_swap_swap,
    Category.comp_id]

theorem comparison_swap_left {X Y E E' : K} (S : P.Pres X Y E) (T : P.Pres Y X E') :
    (P.comparison (P.swap S) T).hom = (P.comparison S (P.swap T)).hom :=
  map_swap_left S T (𝟙 X) (𝟙 Y)

end Products

section Constraints

/-- The associativity constraint. -/
noncomputable def associator (X Y Z : K) :
    P.obj (P.obj X Y) Z ≅ P.obj X (P.obj Y Z) :=
  P.comparison (P.assocPres X Y Z) (P.pres X (P.obj Y Z))

/-- The left unit constraint. -/
noncomputable def leftUnitor (X : K) : P.obj P.unit X ≅ X :=
  P.comparison (P.pres P.unit X) (P.unitPres X)

/-- The right unit constraint. -/
noncomputable def rightUnitor (X : K) : P.obj X P.unit ≅ X :=
  P.comparison (P.pres X P.unit) (P.swap (P.unitPres X))

/-- The symmetry. -/
def braiding (X Y : K) : P.obj X Y ≅ P.obj Y X :=
  P.comparison (P.pres X Y) (P.swap (P.pres Y X))

/-- The product of two morphisms between the chosen products. -/
def mapObj {X Y X' Y' : K} (f : X ⟶ X') (g : Y ⟶ Y') : P.obj X Y ⟶ P.obj X' Y' :=
  P.map (P.pres X Y) (P.pres X' Y') f g

variable {P}

theorem associator_naturality {X Y Z X' Y' Z' : K} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    P.mapObj (P.mapObj f g) h ≫ (P.associator X' Y' Z').hom =
      (P.associator X Y Z).hom ≫ P.mapObj f (P.mapObj g h) := by
  rw [mapObj, mapObj, P.map_map (P.isAssociated_assocPres X Y Z) (P.isAssociated_assocPres _ _ _),
    associator, associator, map_comparison, mapObj, comparison_map, mapObj]

theorem leftUnitor_naturality {X Y : K} (f : X ⟶ Y) :
    P.mapObj (𝟙 P.unit) f ≫ (P.leftUnitor Y).hom = (P.leftUnitor X).hom ≫ f := by
  rw [mapObj, leftUnitor, map_comparison, leftUnitor]
  conv_rhs => rw [← P.map_unital (P.isUnital_unitPres X) (P.isUnital_unitPres Y) f]
  rw [comparison_map]

theorem rightUnitor_naturality {X Y : K} (f : X ⟶ Y) :
    P.mapObj f (𝟙 P.unit) ≫ (P.rightUnitor Y).hom = (P.rightUnitor X).hom ≫ f := by
  rw [mapObj, rightUnitor, map_comparison, rightUnitor]
  conv_rhs => rw [← P.map_unital (P.isUnital_unitPres X) (P.isUnital_unitPres Y) f,
    ← P.map_swap, comparison_map]

theorem braiding_naturality {X Y X' Y' : K} (f : X ⟶ X') (g : Y ⟶ Y') :
    P.mapObj f g ≫ (P.braiding X' Y').hom = (P.braiding X Y).hom ≫ P.mapObj g f := by
  rw [mapObj, braiding, map_comparison, braiding, mapObj, ← P.map_swap (P.pres Y X),
    comparison_map]

theorem symmetry (X Y : K) : (P.braiding X Y).hom ≫ (P.braiding Y X).hom = 𝟙 _ := by
  rw [braiding, braiding, ← comparison_swap_left (P.pres X Y), comparison_comparison,
    comparison_self]

theorem pentagon (A B C D : K) :
    P.mapObj (P.associator A B C).hom (𝟙 D) ≫ (P.associator A (P.obj B C) D).hom ≫
        P.mapObj (𝟙 A) (P.associator B C D).hom =
      (P.associator (P.obj A B) C D).hom ≫ (P.associator A B (P.obj C D)).hom := by
  obtain ⟨T, hT⟩ := P.exists_isAssociated (P.assocPres A B C) (P.pres (P.obj B C) D)
    (P.pres (P.obj (P.obj A B) C) D)
  rw [mapObj, mapObj, associator, associator, associator, associator, associator,
    map_comparison_left hT (P.isAssociated_assocPres A (P.obj B C) D), ← Category.assoc,
    comparison_comparison, comparison_map,
    ← cancel_mono (P.comparison (P.pres A _) (P.assocPres A B (P.obj C D))).hom, map_comparison,
    Category.assoc, comparison_comparison, comparison_self, Category.comp_id]
  exact map_comparison_right (P.isAssociated_of_pentagon (P.isAssociated_assocPres A B C) hT
    (P.isAssociated_assocPres B C D) (P.isAssociated_assocPres (P.obj A B) C D))
    (P.isAssociated_assocPres A B (P.obj C D))

theorem triangle (X Y : K) :
    (P.associator X P.unit Y).hom ≫ P.mapObj (𝟙 X) (P.leftUnitor Y).hom =
      P.mapObj (P.rightUnitor X).hom (𝟙 Y) := by
  rw [associator, mapObj, comparison_map, leftUnitor, mapObj, rightUnitor]
  have h := P.isAssociated_unital (P.isUnital_unitPres X) (P.isUnital_unitPres Y) (P.pres X Y)
  rw [comparison, ← P.map_map (P.isAssociated_assocPres X P.unit Y) h, comparison]

theorem hexagon (X Y Z : K) :
    (P.associator X Y Z).hom ≫ (P.braiding X (P.obj Y Z)).hom ≫ (P.associator Y Z X).hom =
      P.mapObj (P.braiding X Y).hom (𝟙 Z) ≫ (P.associator Y X Z).hom ≫
        P.mapObj (𝟙 Y) (P.braiding X Z).hom := by
  obtain ⟨T, hT⟩ := P.exists_isAssociated (P.swap (P.pres X Y)) (P.pres X Z)
    (P.pres (P.obj X Y) Z)
  rw [associator, braiding, associator, ← Category.assoc, comparison_comparison, mapObj, braiding,
    ← comparison_swap_left (P.pres X Y), map_comparison_left hT (P.isAssociated_assocPres Y X Z),
    associator, ← Category.assoc (P.comparison T _).hom, comparison_comparison, mapObj,
    comparison_map, ← cancel_mono (P.comparison (P.pres Y _) (P.assocPres Y Z X)).hom,
    map_comparison, Category.assoc, comparison_comparison, comparison_self, Category.comp_id,
    braiding, ← comparison_swap_left (P.pres X Z), ← comparison_swap_left (P.assocPres X Y Z)]
  exact (map_comparison_right (P.isAssociated_of_hexagon (P.isAssociated_assocPres X Y Z) hT)
    (P.isAssociated_assocPres Y Z X)).symm

theorem hexagon_reverse (X Y Z : K) :
    (P.associator X Y Z).inv ≫ (P.braiding (P.obj X Y) Z).hom ≫ (P.associator Z X Y).inv =
      P.mapObj (𝟙 X) (P.braiding Y Z).hom ≫ (P.associator X Z Y).inv ≫
        P.mapObj (P.braiding X Z).hom (𝟙 Y) := by
  have h₁ : P.mapObj (𝟙 X) (P.braiding Y Z).hom ≫ P.mapObj (𝟙 X) (P.braiding Z Y).hom = 𝟙 _ := by
    rw [mapObj, mapObj, P.map_comp, symmetry, Category.comp_id, P.map_id]
  have h₂ : P.mapObj (P.braiding X Z).hom (𝟙 Y) ≫ P.mapObj (P.braiding Z X).hom (𝟙 Y) = 𝟙 _ := by
    rw [mapObj, mapObj, P.map_comp, symmetry, Category.comp_id, P.map_id]
  rw [← cancel_mono (P.associator Z X Y).hom, ← cancel_mono (P.braiding Z (P.obj X Y)).hom,
    ← cancel_mono (P.associator X Y Z).hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% symmetry, Iso.inv_hom_id, hexagon Z X Y, reassoc_of% h₂, Iso.inv_hom_id_assoc,
    h₁]

end Constraints

section Instances

/-- The data of the monoidal structure that is given by presentations of products. -/
@[instance_reducible]
noncomputable def monoidalCategoryStruct : MonoidalCategoryStruct K where
  tensorObj := P.obj
  tensorHom := P.mapObj
  whiskerLeft X _ _ g := P.mapObj (𝟙 X) g
  whiskerRight f Y := P.mapObj f (𝟙 Y)
  tensorUnit := P.unit
  associator := P.associator
  leftUnitor := P.leftUnitor
  rightUnitor := P.rightUnitor

/-- The monoidal structure that is given by presentations of products. -/
@[instance_reducible]
noncomputable def monoidalCategory : MonoidalCategory K :=
  letI := P.monoidalCategoryStruct
  .ofTensorHom (id_tensorHom_id := fun X Y => P.map_id (P.pres X Y))
    (id_tensorHom := fun _ _ _ _ => rfl) (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f g f' g' => P.map_comp _ _ _ f g f' g')
    (associator_naturality := associator_naturality)
    (leftUnitor_naturality := leftUnitor_naturality)
    (rightUnitor_naturality := rightUnitor_naturality)
    (pentagon := pentagon) (triangle := triangle)

/-- The symmetry of the monoidal structure that is given by presentations of products. -/
@[instance_reducible]
noncomputable def symmetricCategory :
    letI := P.monoidalCategory
    SymmetricCategory K :=
  letI := P.monoidalCategory
  { braiding := P.braiding
    braiding_naturality_right := fun X _ _ f => braiding_naturality (𝟙 X) f
    braiding_naturality_left := fun f Z => braiding_naturality f (𝟙 Z)
    hexagon_forward := hexagon
    hexagon_reverse := hexagon_reverse
    symmetry := symmetry }

end Instances

section Functor

variable {L : Type u'} [Category.{v'} L] (Q : ProductSystem.{w'} L)

/-- A functor that preserves presentations of products, products of morphisms and the unit
object. -/
structure Hom (F : K ⥤ L) where
  /-- The image of a presentation. -/
  pres {X Y E : K} (S : P.Pres X Y E) : Q.Pres (F.obj X) (F.obj Y) (F.obj E)
  map_map {X Y E X' Y' E' : K} (S : P.Pres X Y E) (T : P.Pres X' Y' E') (f : X ⟶ X') (g : Y ⟶ Y') :
    F.map (P.map S T f g) = Q.map (pres S) (pres T) (F.map f) (F.map g)
  comparison_swap {X Y E : K} (S : P.Pres X Y E) :
    (Q.comparison (pres (P.swap S)) (Q.swap (pres S))).hom = 𝟙 (F.obj E)
  isAssociated {X Y Z F G E : K} {S : P.Pres X Y F} {T : P.Pres Y Z G} {U : P.Pres X G E}
    {V : P.Pres F Z E} (h : P.IsAssociated S T U V) :
      Q.IsAssociated (pres S) (pres T) (pres U) (pres V)
  /-- The image of the unit object. -/
  unitIso : Q.unit ≅ F.obj P.unit
  map_unital {X : K} {S : P.Pres P.unit X X} (hS : P.IsUnital S)
    {T : Q.Pres Q.unit (F.obj X) (F.obj X)} (hT : Q.IsUnital T) :
      Q.map T (pres S) unitIso.hom (𝟙 (F.obj X)) = 𝟙 (F.obj X)

variable {P Q}

namespace Hom

variable {F : K ⥤ L} (H : Hom P Q F)

theorem map_comparison {X Y E E' : K} (S : P.Pres X Y E) (T : P.Pres X Y E') :
    F.map (P.comparison S T).hom = (Q.comparison (H.pres S) (H.pres T)).hom := by
  rw [comparison, H.map_map, F.map_id, F.map_id, comparison]

/-- The isomorphism between the product of the images and the image of the product. -/
def tensorIso (X Y : K) : Q.obj (F.obj X) (F.obj Y) ≅ F.obj (P.obj X Y) :=
  Q.comparison (Q.pres (F.obj X) (F.obj Y)) (H.pres (P.pres X Y))

theorem tensorIso_naturality {X Y X' Y' : K} (f : X ⟶ X') (g : Y ⟶ Y') :
    Q.mapObj (F.map f) (F.map g) ≫ (H.tensorIso X' Y').hom =
      (H.tensorIso X Y).hom ≫ F.map (P.mapObj f g) := by
  rw [mapObj, tensorIso, ProductSystem.map_comparison, tensorIso, mapObj, H.map_map,
    comparison_map]

theorem tensorIso_associativity (X Y Z : K) :
    Q.mapObj (H.tensorIso X Y).hom (𝟙 (F.obj Z)) ≫ (H.tensorIso (P.obj X Y) Z).hom ≫
        F.map (P.associator X Y Z).hom =
      (Q.associator (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
        Q.mapObj (𝟙 (F.obj X)) (H.tensorIso Y Z).hom ≫ (H.tensorIso X (P.obj Y Z)).hom := by
  have h : Q.map _ _ (Q.comparison _ _).hom (𝟙 (F.obj Z)) =
      Q.map _ _ (𝟙 (F.obj X)) (Q.comparison _ _).hom :=
    Q.map_map (Q.isAssociated_assocPres (F.obj X) (F.obj Y) (F.obj Z))
      (H.isAssociated (P.isAssociated_assocPres X Y Z)) (𝟙 (F.obj X)) (𝟙 (F.obj Y)) (𝟙 (F.obj Z))
  rw [associator, H.map_comparison, mapObj, tensorIso, tensorIso, ← Category.assoc,
    ProductSystem.map_comparison, h, ProductSystem.map_comparison, associator, mapObj, tensorIso,
    tensorIso, ProductSystem.map_comparison, comparison_map]

theorem tensorIso_left_unitality (X : K) :
    (Q.leftUnitor (F.obj X)).hom =
      Q.mapObj H.unitIso.hom (𝟙 (F.obj X)) ≫ (H.tensorIso P.unit X).hom ≫
        F.map (P.leftUnitor X).hom := by
  have h : (Q.comparison (Q.pres Q.unit (F.obj X)) (Q.unitPres (F.obj X))).hom ≫
      Q.map (Q.unitPres (F.obj X)) (H.pres (P.unitPres X)) H.unitIso.hom (𝟙 (F.obj X)) =
        (Q.comparison (Q.pres Q.unit (F.obj X)) (Q.unitPres (F.obj X))).hom := by
    rw [H.map_unital (P.isUnital_unitPres X) (Q.isUnital_unitPres (F.obj X)), Category.comp_id]
  rw [leftUnitor, leftUnitor, H.map_comparison, mapObj, tensorIso, comparison_comparison,
    ProductSystem.map_comparison, ← h, comparison_map]

theorem tensorIso_symmetric (X Y : K) :
    (H.tensorIso X Y).hom ≫ F.map (P.braiding X Y).hom =
      (Q.braiding (F.obj X) (F.obj Y)).hom ≫ (H.tensorIso Y X).hom := by
  have h := comparison_comparison (Q.pres (F.obj X) (F.obj Y)) (H.pres (P.swap (P.pres Y X)))
    (Q.swap (H.pres (P.pres Y X)))
  rw [H.comparison_swap, Category.comp_id] at h
  rw [braiding, H.map_comparison, tensorIso, comparison_comparison, h, braiding, tensorIso,
    ← ProductSystem.comparison_swap (Q.pres (F.obj Y) (F.obj X)), comparison_comparison]

theorem tensorIso_right_unitality (X : K) :
    (Q.rightUnitor (F.obj X)).hom =
      Q.mapObj (𝟙 (F.obj X)) H.unitIso.hom ≫ (H.tensorIso X P.unit).hom ≫
        F.map (P.rightUnitor X).hom := by
  have h : (Q.comparison (Q.pres (F.obj X) Q.unit) (Q.swap (Q.unitPres (F.obj X)))).hom ≫
      Q.map (Q.swap (Q.unitPres (F.obj X))) (Q.swap (H.pres (P.unitPres X))) (𝟙 (F.obj X))
        H.unitIso.hom =
          (Q.comparison (Q.pres (F.obj X) Q.unit) (Q.swap (Q.unitPres (F.obj X)))).hom := by
    rw [Q.map_swap, H.map_unital (P.isUnital_unitPres X) (Q.isUnital_unitPres (F.obj X)),
      Category.comp_id]
  rw [rightUnitor, rightUnitor, H.map_comparison, mapObj, tensorIso, comparison_comparison,
    ProductSystem.map_comparison, ← h, comparison_map,
    ← ProductSystem.map_comparison _ (H.pres (P.swap (P.unitPres X)))
      (Q.swap (H.pres (P.unitPres X))), H.comparison_swap, Category.comp_id]

/-- The functor is symmetric monoidal. -/
@[instance_reducible]
noncomputable def braided :
    letI := P.monoidalCategory
    letI := Q.monoidalCategory
    letI := P.symmetricCategory
    letI := Q.symmetricCategory
    F.Braided :=
  letI := P.monoidalCategory
  letI := Q.monoidalCategory
  letI := P.symmetricCategory
  letI := Q.symmetricCategory
  letI := Functor.CoreMonoidal.toMonoidal (F := F)
    { εIso := H.unitIso
      μIso := H.tensorIso
      μIso_hom_natural_left := fun f Z => by
        have h := H.tensorIso_naturality f (𝟙 Z)
        rwa [F.map_id] at h
      μIso_hom_natural_right := fun Z f => by
        have h := H.tensorIso_naturality (𝟙 Z) f
        rwa [F.map_id] at h
      associativity := H.tensorIso_associativity
      left_unitality := H.tensorIso_left_unitality
      right_unitality := H.tensorIso_right_unitality }
  { braided := H.tensorIso_symmetric }

end Hom

end Functor

end ProductSystem

end FurtherTheorems
