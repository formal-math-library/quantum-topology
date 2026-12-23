/-
The linear Gray category of squares between points.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.StrictFunctors
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Path.Tensor

/-!
# The linear Gray category of squares between points

## Main definitions

* `pathGray D p`: the linear Gray category of squares.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells GrayWords
open GrayCategories (mkTwoFun heq_functor cell_eq_iff)

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {t : ι}
  {p : ∀ i, D.hom i t} {i j l m : ι}

variable (D p i j) in
/-- The 2-category of squares. -/
abbrev squares : LinearTwoCat.{w, u} k := (pathHom D p i j).toTwoCat

namespace PathObj

/-- The 2-morphisms of squares that have equal ends are equal if they are equal in `D`. -/
theorem cell_ext {x y x' y' : squares D p i j} {f g : x ⟶ y} {f' g' : x' ⟶ y'}
    {θ : f ⟶ g} {θ' : f' ⟶ g'} (hx : x = x') (hy : y = y') (hf : f ≍ f') (hg : g ≍ g')
    (h : cell (B := D.hom i j) (f := Hom.fst f) (g := Hom.fst g) θ =
      cell (B := D.hom i j) (f := Hom.fst f') (g := Hom.fst g') θ') : θ ≍ θ' := by
  subst hx hy
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  exact heq_of_eq (cell_injective (B := D.hom i j) h)

/-- The product of squares. -/
def mul (a : squares D p i j) (b : squares D p j l) : squares D p i l := tensor a b

/-- The product with a square on the left. -/
def leftFun (a : squares D p i j) : LinearTwoFun (squares D p j l) (squares D p i l) (mul a) :=
  mkTwoFun _ (fun x y =>
      { obj := Hom.left a
        map := fun η => ((D.left a.fst).map x.fst y.fst).map η
        map_id := fun f => ((D.left a.fst).map x.fst y.fst).map_id f.fst
        map_comp := fun η θ => ((D.left a.fst).map x.fst y.fst).map_comp η θ })
    (fun x y => by
      obtain ⟨h, h'⟩ := (D.left (l := l) a.fst).linear x.fst y.fst
      exact ⟨⟨h.map_add⟩, ⟨h'.map_smul⟩⟩)
    (fun x => Hom.left_id a x) (fun f g => Hom.left_comp a f g)
    (fun f g g' θ => cell_ext rfl rfl (heq_of_eq (Hom.left_comp a f g))
      (heq_of_eq (Hom.left_comp a f g')) (cell_map_whiskerLeft (D.left a.fst) f.fst θ))
    (fun {x y z f f'} η g => cell_ext rfl rfl (heq_of_eq (Hom.left_comp a f g))
      (heq_of_eq (Hom.left_comp a f' g)) (cell_map_whiskerRight (D.left a.fst) η g.fst))

/-- The product with a square on the right. -/
def rightFun (b : squares D p j l) :
    LinearTwoFun (squares D p i j) (squares D p i l) (fun x => mul x b) :=
  mkTwoFun _ (fun x y =>
      { obj := fun f => Hom.right f b
        map := fun η => ((D.right b.fst).map x.fst y.fst).map η
        map_id := fun f => ((D.right b.fst).map x.fst y.fst).map_id f.fst
        map_comp := fun η θ => ((D.right b.fst).map x.fst y.fst).map_comp η θ })
    (fun x y => by
      obtain ⟨h, h'⟩ := (D.right (i := i) b.fst).linear x.fst y.fst
      exact ⟨⟨h.map_add⟩, ⟨h'.map_smul⟩⟩)
    (fun x => Hom.right_id x b) (fun f g => Hom.right_comp f g b)
    (fun f g g' θ => cell_ext rfl rfl (heq_of_eq (Hom.right_comp f g b))
      (heq_of_eq (Hom.right_comp f g' b)) (cell_map_whiskerLeft (D.right b.fst) f.fst θ))
    (fun {x y z f f'} η g => cell_ext rfl rfl (heq_of_eq (Hom.right_comp f g b))
      (heq_of_eq (Hom.right_comp f' g b)) (cell_map_whiskerRight (D.right b.fst) η g.fst))

/-- The first sides of squares, as a strict 2-functor. -/
def fstFun : LinearTwoFun (squares D p i j) (D.hom i j) PathObj.fst :=
  mkTwoFun _ (fun _ _ =>
      { obj := Hom.fst
        map := fun η => η
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl })
    (fun _ _ => ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => HEq.rfl)
    (fun _ _ => HEq.rfl)

/-- Functors to 1-morphisms of squares are equal if they are so on objects and after forgetting
squares. -/
theorem functor_heq {A : Type*} [Category A] {x y x' y' : squares D p i j} {P : A ⥤ (x ⟶ y)}
    {Q : A ⥤ (x' ⟶ y')} (hx : x = x') (hy : y = y') (ho : ∀ a, P.obj a ≍ Q.obj a)
    (hm : ∀ {a b : A} (α : a ⟶ b), mapFun fstFun (cell (P.map α)) =
      mapFun fstFun (cell (Q.map α))) : P ≍ Q :=
  heq_functor hx hy fun α => cell_eq_iff.2 ⟨hx, hy, ho _, ho _, cell_ext hx hy (ho _) (ho _) (hm α)⟩

/-- A 2-morphism of squares is determined by that of the first sides. -/
theorem fst_injective {x y : squares D p i j} {f g : x ⟶ y} {θ θ' : f ⟶ g}
    (h : mapFun fstFun (cell θ) = mapFun fstFun (cell θ')) : θ = θ' :=
  cell_injective (B := D.hom i j) h

/-- The interchange of 1-morphisms of squares. -/
def interchange {a a' : squares D p i j} {b b' : squares D p j l} (f : a ⟶ a') (g : b ⟶ b') :
    ((rightFun b).map a a').obj f ≫ ((leftFun a').map b b').obj g ≅
      ((leftFun a).map b b').obj g ≫ ((rightFun b').map a a').obj f where
  hom := (D.interchange (Hom.fst f) (Hom.fst g)).hom
  inv := (D.interchange (Hom.fst f) (Hom.fst g)).inv
  hom_inv_id := (D.interchange (Hom.fst f) (Hom.fst g)).hom_inv_id
  inv_hom_id := (D.interchange (Hom.fst f) (Hom.fst g)).inv_hom_id

end PathObj

open PathObj

variable (D p) in
/-- The linear Gray category of squares. -/
def pathGray : LinearGrayCat.{w, u} k ι where
  hom := squares D p
  unit := unit D p
  tensor := mul
  tensor_assoc := tensor_assoc
  unit_tensor := unit_tensor
  tensor_unit := tensor_unit
  left := leftFun
  right := rightFun
  left_unit x y := functor_heq (unit_tensor x) (unit_tensor y) (fun f => Hom.unit_left f)
    fun α => tensorLeft_unit D (cell α)
  right_unit x y := functor_heq (tensor_unit x) (tensor_unit y) (fun f => Hom.right_unit f)
    fun α => tensorRight_unit D (cell α)
  left_tensor a b x y := functor_heq (tensor_assoc a b x).symm (tensor_assoc a b y).symm
    (fun f => Hom.left_left a b f) fun α => (tensorLeft_tensor D a.fst b.fst (cell α)).symm
  right_tensor a b x y := functor_heq (tensor_assoc x a b) (tensor_assoc y a b)
    (fun f => Hom.right_right f a b) fun α => (tensorRight_tensor D a.fst b.fst (cell α)).symm
  left_right a b x y := functor_heq (tensor_assoc a x b).symm (tensor_assoc a y b).symm
    (fun f => Hom.left_right a f b) fun α => tensorLeft_tensorRight D a.fst b.fst (cell α)
  interchange := PathObj.interchange
  interchange_natural_left η g := D.interchange_natural_left η g.fst
  interchange_natural_right f _ _ θ := D.interchange_natural_right f.fst θ
  interchange_comp_left f f' g := fst_injective (by
    simp only [cell_comp, cell_eqToHom, cell_associator_hom, cell_associator_inv, one_mul, mul_one,
      map_mul]
    exact (cross_comp_left D f.fst f'.fst g.fst).trans (congrArg₂ (· * ·) (left_cell _ _)
      (right_cell _ _)))
  interchange_comp_right f g g' := fst_injective (by
    simp only [cell_comp, cell_eqToHom, cell_associator_hom, cell_associator_inv, one_mul, mul_one,
      map_mul]
    exact (cross_comp_right D f.fst g.fst g'.fst).trans (congrArg₂ (· * ·) (right_cell _ _)
      (left_cell _ _)))
  left_interchange c a a' b b' f g :=
    cell_ext (tensor_assoc c a b).symm (tensor_assoc c a' b').symm
      ((heq_of_eq ((leftFun c).map_comp _ _)).trans (heq_comp (tensor_assoc c a b).symm
        (tensor_assoc c a' b).symm (tensor_assoc c a' b').symm (Hom.left_right c f b)
        (Hom.left_left c a' g)))
      ((heq_of_eq ((leftFun c).map_comp _ _)).trans (heq_comp (tensor_assoc c a b).symm
        (tensor_assoc c a b').symm (tensor_assoc c a' b').symm (Hom.left_left c a g)
        (Hom.left_right c f b')))
      (tensorLeft_cross D c.fst f.fst g.fst)
  right_interchange c a a' b b' f g :=
    cell_ext (tensor_assoc a b c) (tensor_assoc a' b' c)
      ((heq_of_eq ((rightFun c).map_comp _ _)).trans (heq_comp (tensor_assoc a b c)
        (tensor_assoc a' b c) (tensor_assoc a' b' c) (Hom.right_right f b c)
        (Hom.left_right a' g c).symm))
      ((heq_of_eq ((rightFun c).map_comp _ _)).trans (heq_comp (tensor_assoc a b c)
        (tensor_assoc a b' c) (tensor_assoc a' b' c) (Hom.left_right a g c).symm
        (Hom.right_right f b' c)))
      (tensorRight_cross D c.fst f.fst g.fst)
  middle_interchange c a a' b b' f g :=
    cell_ext (tensor_assoc a c b) (tensor_assoc a' c b')
      (heq_comp (tensor_assoc a c b) (tensor_assoc a' c b) (tensor_assoc a' c b')
        (Hom.right_right f c b) (Hom.left_left a' c g).symm)
      (heq_comp (tensor_assoc a c b) (tensor_assoc a c b') (tensor_assoc a' c b')
        (Hom.left_left a c g).symm (Hom.right_right f c b'))
      (cross_middle D c.fst f.fst g.fst)

end FurtherProofs.MultifusionClassification
