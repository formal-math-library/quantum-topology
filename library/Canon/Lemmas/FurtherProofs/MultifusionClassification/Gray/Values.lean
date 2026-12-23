/-
Products of objects and 1-morphisms of a linear Gray category in words.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Words

/-!
# Products of objects and 1-morphisms in words

The products of objects and 1-morphisms of a linear Gray category are associative and unital up to
the names of the ends.  So whiskering by them is associative and unital, and so are the words of
1-morphisms.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayWords

open Cells
open UniversalMonoid (word)

variable {k : Type w} [Field k]

section Names

variable {B : Type*} [Bicategory B] {a a' b b' c : B}

/-- The exchange law, for 2-morphisms whose common end has two names. -/
theorem exchange_of_eq (h : b = b') {f f' : a ⟶ b} {g g' : b' ⟶ c} (η : f ⟶ f') (θ : g ⟶ g') :
    left f (cell θ) * right g' (cell η) = right g (cell η) * left f' (cell θ) := by
  subst h
  exact exchange η θ

variable [Bicategory.Strict B]

/-- Whiskering on the left by an identification of objects changes nothing. -/
theorem left_eqToHom_of_eq (e : b = b') (h : a = b) {f g : b' ⟶ c} (η : f ⟶ g) :
    left (eqToHom h) (cell η) = cell η := by
  subst e
  exact left_eqToHom_cell h η

/-- Whiskering on the right by an identification of objects changes nothing. -/
theorem right_eqToHom_of_eq (e : b' = b) (h : b = c) {f g : a ⟶ b'} (η : f ⟶ g) :
    right (eqToHom h) (cell η) = cell η := by
  subst e
  exact right_eqToHom_cell h η

/-- An isomorphism of 1-morphisms, for other names of its ends. -/
def renameIso (ha : a = a') (hb : b = b') {f g : a ⟶ b} {f' g' : a' ⟶ b'} (e : f ≅ g)
    (hf : word f = word f') (hg : word g = word g') : f' ≅ g' := by
  subst ha hb
  exact eqToIso (UniversalMonoid.word_injective hf.symm) ≪≫ e ≪≫
    eqToIso (UniversalMonoid.word_injective hg)

/-- Renaming the ends does not change the element of an isomorphism. -/
theorem cell_renameIso (ha : a = a') (hb : b = b') {f g : a ⟶ b} {f' g' : a' ⟶ b'} (e : f ≅ g)
    (hf : word f = word f') (hg : word g = word g') :
    cell (renameIso ha hb e hf hg).hom = cell e.hom := by
  subst ha hb
  refine (cell_comp _ _).trans ?_
  rw [Iso.trans_hom, cell_comp, eqToIso.hom, cell_eqToHom, eqToIso.hom, cell_eqToHom, one_mul,
    mul_one]

end Names

section TwoFun

variable {B C : LinearTwoCat.{w, u} k} {F : B → C} (Φ : LinearTwoFun B C F) {a b b' c : B}

/-- A strict 2-functor preserves identifications of objects. -/
theorem obj_eqToHom (h : a = b) : (Φ.map a b).obj (eqToHom h) = eqToHom (congrArg F h) := by
  subst h
  exact Φ.map_id a

/-- A strict 2-functor preserves whiskering on the left. -/
theorem cell_map_whiskerLeft (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    cell ((Φ.map a c).map (f ◁ η)) = cell ((Φ.map a b).obj f ◁ (Φ.map b c).map η) := by
  rw [← left_cell, ← mapFun_left, left_cell, mapFun_cell]

/-- A strict 2-functor preserves whiskering on the right. -/
theorem cell_map_whiskerRight {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    cell ((Φ.map a c).map (η ▷ g)) = cell ((Φ.map a b).map η ▷ (Φ.map b c).obj g) := by
  rw [← right_cell, ← mapFun_right, right_cell, mapFun_cell]

/-- A strict 2-functor preserves whiskering on the left, when the common end has two names. -/
theorem mapFun_left_of_eq (h : b' = b) (f : a ⟶ b) {g g' : b' ⟶ c} (η : g ⟶ g') :
    mapFun Φ (left f (cell η)) = left ((Φ.map a b).obj f) (cell ((Φ.map b' c).map η)) := by
  subst h
  exact mapFun_left Φ f η

/-- A strict 2-functor preserves whiskering on the right, when the common end has two names. -/
theorem mapFun_right_of_eq (h : b' = b) (f : b ⟶ c) {g g' : a ⟶ b'} (η : g ⟶ g') :
    mapFun Φ (right f (cell η)) = right ((Φ.map b c).obj f) (cell ((Φ.map a b').map η)) := by
  subst h
  exact mapFun_right Φ f η

end TwoFun

section Functor

variable {B : LinearTwoCat.{w, u} k} {A : Type*} [Category A] {x y x' y' : B} {P : A ⥤ (x ⟶ y)}
  {Q : A ⥤ (x' ⟶ y')} (hx : x = x') (hy : y = y') (h : P ≍ Q)

include hx hy h

/-- Equal functors to 1-morphisms have equal whiskerings on the left. -/
theorem left_of_heq (a : A) : left (P.obj a) = left (Q.obj a) := by
  subst hx hy
  rw [eq_of_heq h]

/-- Equal functors to 1-morphisms have equal whiskerings on the right. -/
theorem right_of_heq (a : A) : right (P.obj a) = right (Q.obj a) := by
  subst hx hy
  rw [eq_of_heq h]

/-- Equal functors to 1-morphisms have equal values, up to the names of their ends. -/
theorem word_of_heq (a : A) : word (P.obj a) = word (Q.obj a) := by
  subst hx hy
  rw [eq_of_heq h]

end Functor

variable {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j l m : ι}

section

variable (a : D.hom i j) (b : D.hom j l) {x y : D.hom l m} (f : x ⟶ y)

/-- Whiskering on the left by a 1-morphism tensored with two objects on its left. -/
theorem left_tensor_left : left (((D.left a).map _ _).obj (((D.left b).map _ _).obj f)) =
    left (((D.left (D.tensor a b)).map _ _).obj f) :=
  left_of_heq (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm (D.left_tensor a b x y) f

/-- Whiskering on the right by a 1-morphism tensored with two objects on its left. -/
theorem right_tensor_left : right (((D.left a).map _ _).obj (((D.left b).map _ _).obj f)) =
    right (((D.left (D.tensor a b)).map _ _).obj f) :=
  right_of_heq (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm (D.left_tensor a b x y) f

/-- A 1-morphism tensored with two objects on its left. -/
theorem word_tensor_left : word (((D.left a).map _ _).obj (((D.left b).map _ _).obj f)) =
    word (((D.left (D.tensor a b)).map _ _).obj f) :=
  word_of_heq (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm (D.left_tensor a b x y) f

end

section

variable (a : D.hom j l) (b : D.hom l m) {x y : D.hom i j} (f : x ⟶ y)

/-- Whiskering on the left by a 1-morphism tensored with two objects on its right. -/
theorem left_tensor_right : left (((D.right b).map _ _).obj (((D.right a).map _ _).obj f)) =
    left (((D.right (D.tensor a b)).map _ _).obj f) :=
  left_of_heq (D.tensor_assoc _ _ _) (D.tensor_assoc _ _ _) (D.right_tensor a b x y) f

/-- Whiskering on the right by a 1-morphism tensored with two objects on its right. -/
theorem right_tensor_right : right (((D.right b).map _ _).obj (((D.right a).map _ _).obj f)) =
    right (((D.right (D.tensor a b)).map _ _).obj f) :=
  right_of_heq (D.tensor_assoc _ _ _) (D.tensor_assoc _ _ _) (D.right_tensor a b x y) f

/-- A 1-morphism tensored with two objects on its right. -/
theorem word_tensor_right : word (((D.right b).map _ _).obj (((D.right a).map _ _).obj f)) =
    word (((D.right (D.tensor a b)).map _ _).obj f) :=
  word_of_heq (D.tensor_assoc _ _ _) (D.tensor_assoc _ _ _) (D.right_tensor a b x y) f

end

section

variable (a : D.hom i j) (b : D.hom l m) {x y : D.hom j l} (f : x ⟶ y)

/-- A 2-morphism tensored with an object on each side. -/
theorem cell_left_right {g : x ⟶ y} (η : f ⟶ g) :
    cell (((D.left a).map _ _).map (((D.right b).map _ _).map η)) =
      cell (((D.right b).map _ _).map (((D.left a).map _ _).map η)) :=
  tensorLeft_tensorRight D a b (cell η)

/-- Whiskering on the left by a 1-morphism tensored with an object on each side. -/
theorem left_left_right : left (((D.left a).map _ _).obj (((D.right b).map _ _).obj f)) =
    left (((D.right b).map _ _).obj (((D.left a).map _ _).obj f)) :=
  left_of_heq (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm (D.left_right a b x y) f

/-- Whiskering on the right by a 1-morphism tensored with an object on each side. -/
theorem right_left_right : right (((D.left a).map _ _).obj (((D.right b).map _ _).obj f)) =
    right (((D.right b).map _ _).obj (((D.left a).map _ _).obj f)) :=
  right_of_heq (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm (D.left_right a b x y) f

/-- A 1-morphism tensored with an object on each side. -/
theorem word_left_right : word (((D.left a).map _ _).obj (((D.right b).map _ _).obj f)) =
    word (((D.right b).map _ _).obj (((D.left a).map _ _).obj f)) :=
  word_of_heq (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm (D.left_right a b x y) f

end

section Unit

variable {x y : D.hom i j} (f : x ⟶ y)

/-- Whiskering on the left by a 1-morphism tensored with a unit on its left. -/
theorem left_unit_left : left (((D.left (D.unit i)).map _ _).obj f) = left f :=
  left_of_heq (D.unit_tensor _) (D.unit_tensor _) (D.left_unit x y) f

/-- Whiskering on the right by a 1-morphism tensored with a unit on its right. -/
theorem right_unit_right : right (((D.right (D.unit j)).map _ _).obj f) = right f :=
  right_of_heq (D.tensor_unit _) (D.tensor_unit _) (D.right_unit x y) f

/-- A 1-morphism tensored with a unit on its left. -/
theorem word_unit_left : word (((D.left (D.unit i)).map _ _).obj f) = word f :=
  word_of_heq (D.unit_tensor _) (D.unit_tensor _) (D.left_unit x y) f

/-- A 1-morphism tensored with a unit on its right. -/
theorem word_unit_right : word (((D.right (D.unit j)).map _ _).obj f) = word f :=
  word_of_heq (D.tensor_unit _) (D.tensor_unit _) (D.right_unit x y) f

end Unit

section Interchange

variable {a a' a'' : D.hom i j} {b b' b'' : D.hom j l}

/-- An interchange does not see identifications before its second 1-morphism. -/
theorem cross_eqToHom_comp_right (f : a ⟶ a') (h : b = b') (g : b' ⟶ b'') :
    cross D f (eqToHom h ≫ g) = cross D f g := by
  subst h
  rw [eqToHom_refl, Bicategory.Strict.id_comp]

/-- An interchange does not see identifications after its second 1-morphism. -/
theorem cross_comp_eqToHom_right (f : a ⟶ a') (g : b ⟶ b') (h : b' = b'') :
    cross D f (g ≫ eqToHom h) = cross D f g := by
  subst h
  rw [eqToHom_refl, Bicategory.Strict.comp_id]

/-- An inverse interchange does not see identifications before its first 1-morphism. -/
theorem crossInv_eqToHom_comp (h : a = a') (f : a' ⟶ a'') (g : b ⟶ b') :
    crossInv D (eqToHom h ≫ f) g = crossInv D f g := by
  subst h
  rw [eqToHom_refl, Bicategory.Strict.id_comp]

/-- An inverse interchange does not see identifications after its first 1-morphism. -/
theorem crossInv_comp_eqToHom (f : a ⟶ a') (h : a' = a'') (g : b ⟶ b') :
    crossInv D (f ≫ eqToHom h) g = crossInv D f g := by
  subst h
  rw [eqToHom_refl, Bicategory.Strict.comp_id]

/-- The interchange with an identification is trivial. -/
theorem cross_eqToHom (f : a ⟶ a') (h : b = b') : cross D f (eqToHom h) = 1 := by
  subst h
  exact cross_id_right D f b

/-- The inverse interchange with an identification is trivial. -/
theorem crossInv_eqToHom (h : a = a') (g : b ⟶ b') : crossInv D (eqToHom h) g = 1 := by
  subst h
  exact crossInv_id_left D a g

end Interchange

end FurtherProofs.GrayWords
