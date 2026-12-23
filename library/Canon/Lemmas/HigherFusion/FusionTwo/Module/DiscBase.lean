import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.Lemmas.Bicategory.DiscDeloop
import Mathlib.Data.ZMod.Basic

/-!
# Monoidal structures on `DiscDeloop G A` with trivial unit cells

For a normalised 4-cocycle `f` on the monoid `G` with values in the abelian group `A`, the
monoidal structure on `DiscDeloop G A` with pentagonator `f` and trivial 2-unitors, with the
values of its cells; it is used by the tests of module 2-categories.

## Main definitions

* `HigherFusion.DiscBase.base`: the monoidal structure with pentagonator `f`.
* `HigherFusion.DiscBase.cup`: its case `f = abcd` over `ℤ/2`.
-/

namespace HigherFusion.DiscBase

open CategoryTheory Bicategory DiscDeloop
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

variable {G A : Type} [AddMonoid G] [AddCommGroup A]

/-- The monoidal structure on `DiscDeloop G A` with a given cocycle and zero 2-unitors. -/
def base (f : G → G → G → G → A)
    (hf : ∀ a b c d e : G, f b c d e + f a (b + c) d e + f a b c (d + e) =
      f a b c d + f a b (c + d) e + f (a + b) c d e)
    (h₂ : ∀ a c d : G, f a 0 c d = 0) (h₃ : ∀ a b d : G, f a b 0 d = 0) :
    MonoidalBicategory (DiscDeloop G A) where
  toTensorAssociator := tensorAssociator G A
  pentagonator := DiscDeloop.pentagonator A f
  associahedron := (associahedron_iff f).mpr hf
  tensorUnit := tensorUnit G A
  twoUnitors := twoUnitors A (fun _ _ => 0) (fun _ _ => 0) fun _ _ => 0
  unitPrism₂ := fun a c d => val_injective (by simp [bicategoricalComp, h₂ a.pt c.pt d.pt])
  unitPrism₃ := fun a b d => val_injective (by simp [bicategoricalComp, h₃ a.pt b.pt d.pt])

variable {f : G → G → G → G → A}
  {hf : ∀ a b c d e : G, f b c d e + f a (b + c) d e + f a b c (d + e) =
      f a b c d + f a b (c + d) e + f (a + b) c d e}
  {h₂ : ∀ a c d : G, f a 0 c d = 0} {h₃ : ∀ a b d : G, f a b 0 d = 0}

/-- The pentagonator of `base f` is `f`. -/
@[simp] theorem val_base_pentagonator (a b c d : DiscDeloop G A) :
    val A ((base f hf h₂ h₃).pentagonator.app a b c d).hom = f a.pt b.pt c.pt d.pt := rfl

/-- The unit comparison of the tensor of `base f` is `0`. -/
@[simp] theorem val_base_tensorIdIso (x y : DiscDeloop G A) :
    val A ((base f hf h₂ h₃).tensorIdIso x y).hom = 0 := rfl

/-- The 2-unitors of `base f` are `0`. -/
@[simp] theorem val_base_middle (x y : DiscDeloop G A) :
    val A ((base f hf h₂ h₃).twoUnitors.middleApp x y).hom = 0 := by
  simp [base]

/-- The right 2-unitor of `base f` is `0`. -/
@[simp] theorem val_base_right (x y : DiscDeloop G A) :
    val A ((base f hf h₂ h₃).twoUnitors.rightApp x y).hom = 0 := by
  simp [base]

/-- The tensor product of `base f` is the sum. -/
theorem base_tensorObj (x y : DiscDeloop G A) :
    (base f hf h₂ h₃).tensorObj x y = ⟨x.pt + y.pt⟩ := rfl

/-- The unit of `base f` is `0`. -/
theorem base_unit : (base f hf h₂ h₃).tensorUnit.unit = ⟨0⟩ := rfl

/-- The cup product of four copies of the identity of `ℤ/2` as a monoidal structure. -/
def cup : MonoidalBicategory (DiscDeloop (ZMod 2) (ZMod 2)) :=
  base (fun a b c d => a * b * c * d) (by decide) (by decide) (by decide)

end HigherFusion.DiscBase
