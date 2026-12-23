import Canon.Lemmas.HigherFusion.FusionTwo.LinearisationMonoidal
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Two points with a sign

`SignedPoints.Signed` is the category of two points, each with the two signs as automorphisms,
under addition.  It carries two symmetries, without signs and with the sign on two copies of the
second point; `SignedPoints.braidedSigned` is the braided monoidal linearisation of either over
the field of two elements.
-/

open CategoryTheory Bicategory

namespace HigherFusion.SignedPoints

/-- Two points, each with the automorphisms of a sign. -/
@[ext] structure Signed : Type where
  /-- The point. -/
  deg : ZMod 2

instance : Category Signed where
  Hom a b := {_u : ZMod 2 // a = b}
  id _ := ⟨0, rfl⟩
  comp f g := ⟨f.1 + g.1, f.2.trans g.2⟩
  id_comp f := Subtype.ext (zero_add _)
  comp_id f := Subtype.ext (add_zero _)
  assoc f g h := Subtype.ext (add_assoc _ _ _)

@[ext] theorem Signed.hom_ext {a b : Signed} {f g : a ⟶ b} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

@[simp] theorem Signed.id_val (a : Signed) : (𝟙 a : a ⟶ a).1 = 0 := rfl

@[simp] theorem Signed.comp_val {a b c : Signed} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).1 = f.1 + g.1 := rfl

/-- The isomorphism with a given sign between equal points. -/
def Signed.iso {a b : Signed} (h : a = b) (u : ZMod 2) : a ≅ b where
  hom := ⟨u, h⟩
  inv := ⟨-u, h.symm⟩
  hom_inv_id := Signed.hom_ext (add_neg_cancel u)
  inv_hom_id := Signed.hom_ext (neg_add_cancel u)

@[simp] theorem Signed.iso_hom_val {a b : Signed} (h : a = b) (u : ZMod 2) :
    (Signed.iso h u).hom.1 = u := rfl

@[simp] theorem Signed.iso_inv_val {a b : Signed} (h : a = b) (u : ZMod 2) :
    (Signed.iso h u).inv.1 = -u := rfl

instance : MonoidalCategoryStruct Signed where
  tensorObj a b := ⟨a.deg + b.deg⟩
  whiskerLeft a _ _ f := ⟨f.1, by rw [f.2]⟩
  whiskerRight f b := ⟨f.1, by rw [f.2]⟩
  tensorHom f g := ⟨f.1 + g.1, by rw [f.2, g.2]⟩
  tensorUnit := ⟨0⟩
  associator a b c := Signed.iso (Signed.ext (add_assoc a.deg b.deg c.deg)) 0
  leftUnitor a := Signed.iso (Signed.ext (zero_add a.deg)) 0
  rightUnitor a := Signed.iso (Signed.ext (add_zero a.deg)) 0

open MonoidalCategory in
@[simp] theorem Signed.whiskerLeft_val (a : Signed) {b c : Signed} (f : b ⟶ c) :
    (a ◁ f).1 = f.1 := rfl

open MonoidalCategory in
@[simp] theorem Signed.whiskerRight_val {a b : Signed} (f : a ⟶ b) (c : Signed) :
    (f ▷ c).1 = f.1 := rfl

open MonoidalCategory in
@[simp] theorem Signed.tensorHom_val {a b c d : Signed} (f : a ⟶ b) (g : c ⟶ d) :
    (f ⊗ₘ g).1 = f.1 + g.1 := rfl

open MonoidalCategory in
@[simp] theorem Signed.associator_val (a b c : Signed) : (α_ a b c).hom.1 = 0 := rfl

open MonoidalCategory in
@[simp] theorem Signed.leftUnitor_val (a : Signed) : (λ_ a).hom.1 = 0 := rfl

open MonoidalCategory in
@[simp] theorem Signed.rightUnitor_val (a : Signed) : (ρ_ a).hom.1 = 0 := rfl

instance : MonoidalCategory Signed where
  tensorHom_def f g := by ext; simp
  id_tensorHom_id _ _ := by ext; simp
  tensorHom_comp_tensorHom f g h i := by ext; simp; abel
  whiskerLeft_id _ _ := by ext; simp
  id_whiskerRight _ _ := by ext; simp
  associator_naturality f g h := by ext; simp; abel
  leftUnitor_naturality f := by ext; simp
  rightUnitor_naturality f := by ext; simp
  pentagon _ _ _ _ := by ext; simp
  triangle _ _ := by ext; simp

open MonoidalCategory in
@[simp] theorem Signed.associator_inv_val (a b c : Signed) : (α_ a b c).inv.1 = 0 :=
  neg_zero

/-- The symmetry of `Signed` whose value on two copies of the second point is the sign `e`. -/
@[instance_reducible]
def Signed.symmetry (e : ZMod 2) : SymmetricCategory Signed where
  braiding a b := Signed.iso (Signed.ext (add_comm a.deg b.deg)) (e * a.deg * b.deg)
  braiding_naturality_right a b c f := by
    obtain ⟨u, rfl⟩ := f
    ext; simp; abel
  braiding_naturality_left f c := by
    obtain ⟨u, rfl⟩ := f
    ext; simp; abel
  hexagon_forward a b c := by
    ext
    show _ = _
    simp only [Signed.comp_val, Signed.associator_val, Signed.iso_hom_val,
      Signed.whiskerLeft_val, Signed.whiskerRight_val]
    show 0 + (e * a.deg * (b.deg + c.deg) + 0) = e * a.deg * b.deg + (0 + e * a.deg * c.deg)
    ring
  hexagon_reverse a b c := by
    ext
    simp only [Signed.comp_val, Signed.associator_inv_val, Signed.iso_hom_val,
      Signed.whiskerLeft_val, Signed.whiskerRight_val]
    show 0 + (e * (a.deg + b.deg) * c.deg + 0) = e * b.deg * c.deg + (0 + e * a.deg * c.deg)
    ring
  symmetry a b := by
    ext
    show e * a.deg * b.deg + e * b.deg * a.deg = 0
    rw [show e * b.deg * a.deg = e * a.deg * b.deg by ring]
    exact CharTwo.add_self_eq_zero _

/-- The braided linearisation over two elements of the symmetry with sign `e`. -/
abbrev braidedSigned (e : ZMod 2) :=
  (@Linearisation.symmetricMonoidalBicategory (ZMod 2) _ Signed _ _ (Signed.symmetry e))
    |>.toBraidedMonoidalBicategory

end HigherFusion.SignedPoints
