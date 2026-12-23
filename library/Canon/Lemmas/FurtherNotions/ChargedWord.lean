/-
Words of charges as a symmetric monoidal category, with framings and a twisted identity functor.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.Ring

/-!
# Charged words

The objects are words of integers, the charges of points on a line; an isomorphism of two words of
one total charge is a phase, an integer.  Words are written one after the other, phases are added.
The identity functor has a second symmetric monoidal structure, with the phase `a b` for words of
total charges `a` and `b`.  A framed word has a reference phase; forgetting it is a symmetric
monoidal functor along which isomorphisms lift.

## Main definitions

* `FurtherNotions.ChargedWord`, `FurtherNotions.ChargedWord.twisted`: the category and the second structure.
* `FurtherNotions.FramedWord`, `FurtherNotions.FramedWord.toWord`: framed words.
-/

open CategoryTheory MonoidalCategory

namespace FurtherNotions

/-- A word of integer charges. -/
structure ChargedWord where
  /-- The charges, from left to right. -/
  letters : List ℤ

namespace ChargedWord

/-- The total charge of a word. -/
def charge (a : ChargedWord) : ℤ := a.letters.sum

/-- Words of equal total charge are related by the phases, integers that are added. -/
instance : Category ChargedWord where
  Hom a b := {_p : ℤ // a.charge = b.charge}
  id _ := ⟨0, rfl⟩
  comp f g := ⟨f.1 + g.1, f.2.trans g.2⟩
  id_comp f := Subtype.ext (zero_add f.1)
  comp_id f := Subtype.ext (add_zero f.1)
  assoc f g h := Subtype.ext (add_assoc f.1 g.1 h.1)

/-- The isomorphism with phase `p` of two words of equal total charge. -/
def isoMk {a b : ChargedWord} (p : ℤ) (h : a.charge = b.charge) : a ≅ b where
  hom := ⟨p, h⟩
  inv := ⟨-p, h.symm⟩
  hom_inv_id := Subtype.ext (add_neg_cancel p)
  inv_hom_id := Subtype.ext (neg_add_cancel p)

/-- An equality of words has phase zero. -/
theorem eqToHom_val {a b : ChargedWord} (h : a = b) : (eqToHom h).1 = 0 := by
  subst h
  rfl

/-- The total charge of two words written one after the other. -/
theorem sum_append (a b : ChargedWord) : (a.letters ++ b.letters).sum = a.charge + b.charge :=
  List.sum_append

/-- Words are written one after the other and phases are added; the associator and the unitors have
phase zero. -/
instance : MonoidalCategory ChargedWord where
  tensorObj a b := ⟨a.letters ++ b.letters⟩
  tensorHom f g := ⟨f.1 + g.1, by
    rw [charge, charge, sum_append, sum_append, f.2, g.2]⟩
  whiskerLeft a _ _ f := ⟨f.1, by rw [charge, charge, sum_append, sum_append, f.2]⟩
  whiskerRight f c := ⟨f.1, by rw [charge, charge, sum_append, sum_append, f.2]⟩
  tensorUnit := ⟨[]⟩
  associator a b c := isoMk 0 (congrArg List.sum (List.append_assoc _ _ _))
  leftUnitor a := isoMk 0 rfl
  rightUnitor a := isoMk 0 (congrArg List.sum (List.append_nil _))
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := Subtype.ext (add_add_add_comm f₁.1 f₂.1 g₁.1 g₂.1)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := Subtype.ext (by
    change f₁.1 + f₂.1 + f₃.1 + 0 = 0 + (f₁.1 + (f₂.1 + f₃.1))
    ring)
  leftUnitor_naturality f := Subtype.ext ((add_zero f.1).trans (zero_add f.1).symm)
  rightUnitor_naturality f := Subtype.ext ((add_zero f.1).trans (zero_add f.1).symm)
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- The total charge of a product. -/
theorem charge_tensor (a b : ChargedWord) : (a ⊗ b).charge = a.charge + b.charge :=
  List.sum_append

/-- Exchanging two words has phase zero. -/
instance : SymmetricCategory ChargedWord where
  braiding a b := isoMk 0 (by rw [charge_tensor, charge_tensor, add_comm])
  braiding_naturality_right _ _ _ f := Subtype.ext ((add_zero f.1).trans (zero_add f.1).symm)
  braiding_naturality_left f _ := Subtype.ext ((add_zero f.1).trans (zero_add f.1).symm)
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl
  symmetry _ _ := rfl

/-- The symmetric monoidal structure of the identity functor with the phase `a b` for words of total
charges `a` and `b`. -/
@[instance_reducible]
def twisted : (𝟭 ChargedWord).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := isoMk 0 rfl
      μIso a b := isoMk (a.charge * b.charge) rfl
      μIso_hom_natural_left f b := Subtype.ext
        ((add_comm _ _).trans (congrArg (fun t : ℤ => t * b.charge + f.1) f.2.symm))
      μIso_hom_natural_right a f := Subtype.ext
        ((add_comm _ _).trans (congrArg (fun t : ℤ => a.charge * t + f.1) f.2.symm))
      associativity a b c := Subtype.ext (by
        change a.charge * b.charge + ((a ⊗ b).charge * c.charge + 0) =
          0 + (b.charge * c.charge + a.charge * (b ⊗ c).charge)
        rw [charge_tensor, charge_tensor]
        ring)
      left_unitality a := Subtype.ext (by
        change 0 = 0 + (0 * a.charge + 0)
        ring)
      right_unitality a := Subtype.ext (by
        change 0 = 0 + (a.charge * 0 + 0)
        ring) }
  braided a b := Subtype.ext (by
    change a.charge * b.charge + 0 = 0 + b.charge * a.charge
    ring)

/-- The constant functor at the empty word is symmetric monoidal. -/
@[instance_reducible]
def constEmpty : ((Functor.const ChargedWord).obj (𝟙_ ChargedWord)).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := isoMk 0 rfl
      μIso _ _ := isoMk 0 rfl
      μIso_hom_natural_left _ _ := rfl
      μIso_hom_natural_right _ _ := rfl
      associativity _ _ _ := rfl
      left_unitality _ := rfl
      right_unitality _ := rfl }
  braided _ _ := rfl

end ChargedWord

/-- A word of charges with a reference phase. -/
structure FramedWord where
  /-- The charges, from left to right. -/
  letters : List ℤ
  /-- The reference phase. -/
  frame : ℤ

namespace FramedWord

/-- The total charge of a framed word. -/
def charge (a : FramedWord) : ℤ := a.letters.sum

/-- Framed words of equal total charge are related by one isomorphism, which keeps the reference
phases. -/
instance : Category FramedWord where
  Hom a b := PLift (a.charge = b.charge)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.1.trans g.1⟩

instance (a b : FramedWord) : Subsingleton (a ⟶ b) := inferInstanceAs (Subsingleton (PLift _))

/-- The isomorphism of two framed words of equal total charge. -/
def isoMk {a b : FramedWord} (h : a.charge = b.charge) : a ≅ b := ⟨⟨h⟩, ⟨h.symm⟩, rfl, rfl⟩

/-- The total charge of two framed words written one after the other. -/
theorem sum_append (a b : FramedWord) : (a.letters ++ b.letters).sum = a.charge + b.charge :=
  List.sum_append

/-- Framed words are written one after the other and the reference phases are added. -/
instance : MonoidalCategory FramedWord where
  tensorObj a b := ⟨a.letters ++ b.letters, a.frame + b.frame⟩
  tensorHom f g := ⟨by rw [charge, charge, sum_append, sum_append, f.1, g.1]⟩
  whiskerLeft a _ _ f := ⟨by rw [charge, charge, sum_append, sum_append, f.1]⟩
  whiskerRight f c := ⟨by rw [charge, charge, sum_append, sum_append, f.1]⟩
  tensorUnit := ⟨[], 0⟩
  associator a b c := isoMk (congrArg List.sum (List.append_assoc _ _ _))
  leftUnitor a := isoMk rfl
  rightUnitor a := isoMk (congrArg List.sum (List.append_nil _))

/-- The total charge of a product. -/
theorem charge_tensor (a b : FramedWord) : (a ⊗ b).charge = a.charge + b.charge :=
  List.sum_append

/-- Framed words are exchanged by their only isomorphism. -/
instance : SymmetricCategory FramedWord where
  braiding a b := isoMk (by rw [charge_tensor, charge_tensor, add_comm])

/-- The word under a framed word: the isomorphism of two framed words has the difference of the
reference phases as phase. -/
@[simps]
def toWord : FramedWord ⥤ ChargedWord where
  obj a := ⟨a.letters⟩
  map {a b} f := ⟨b.frame - a.frame, f.1⟩
  map_id a := Subtype.ext (sub_self a.frame)
  map_comp {a b c} f g := Subtype.ext (by
    change c.frame - a.frame = b.frame - a.frame + (c.frame - b.frame)
    ring)

/-- Forgetting the reference phase keeps products and the unit. -/
instance : toWord.Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := ChargedWord.isoMk 0 rfl
      μIso a b := ChargedWord.isoMk 0 rfl
      μIso_hom_natural_left {a a'} f b := Subtype.ext (by
        change a'.frame - a.frame + 0 = 0 + (a'.frame + b.frame - (a.frame + b.frame))
        ring)
      μIso_hom_natural_right {b b'} a f := Subtype.ext (by
        change b'.frame - b.frame + 0 = 0 + (a.frame + b'.frame - (a.frame + b.frame))
        ring)
      associativity a b c := Subtype.ext (by
        change 0 + (0 + (a.frame + (b.frame + c.frame) - (a.frame + b.frame + c.frame))) =
          0 + (0 + 0)
        ring)
      left_unitality a := Subtype.ext (by
        change 0 = 0 + (0 + (a.frame - (0 + a.frame)))
        ring)
      right_unitality a := Subtype.ext (by
        change 0 = 0 + (0 + (a.frame - (a.frame + 0)))
        ring) }
  braided a b := Subtype.ext (by
    change 0 + (b.frame + a.frame - (a.frame + b.frame)) = 0 + 0
    ring)

end FramedWord

end FurtherNotions
