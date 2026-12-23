/-
Interchanges with the actions of the endomorphisms of units, as words.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Central

/-!
# Interchanges with actions

The endomorphisms of the units of a linear Gray category act on all objects.  The interchanges of a
1-morphism with an action are tensor products of interchanges with an endomorphism of a unit.
-/

universe w u

open CategoryTheory HigherFusion LinearTwoCat

namespace FurtherProofs.Cells

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j l : ι}
  {x y : D.hom i j} (f : x ⟶ y)

/-- The inverse interchange with a left action. -/
theorem crossInv_actLeft (y' : D.hom j l) (z : D.EndUnit l) :
    crossInv D f ((D.actLeft y').obj z) = crossInv D (((D.right y').map x y).obj f) z := by
  rw [crossInv_middle]
  have (a : D.hom j l) (h : a = y') (p : a ⟶ a) : crossInv D f ((castEnd h).obj p) =
      crossInv D f p := by
    subst h; rfl
  exact this _ _ _

/-- The inverse interchange with a right action. -/
theorem crossInv_actRight (y' : D.hom j l) (z : D.EndUnit j) :
    crossInv D f ((D.actRight y').obj z) = tensorRight D y' (crossInv D f z) := by
  rw [tensorRight_crossInv]
  have (a : D.hom j l) (h : a = y') (p : a ⟶ a) : crossInv D f ((castEnd h).obj p) =
      crossInv D f p := by
    subst h; rfl
  exact this _ _ _

/-- The interchange of a left action. -/
theorem cross_actLeft (x' : D.hom l i) (z : D.EndUnit i) :
    cross D ((D.actLeft x').obj z) f = tensorLeft D x' (cross D z f) := by
  rw [tensorLeft_cross]
  have (a : D.hom l i) (h : a = x') (p : a ⟶ a) : cross D ((castEnd h).obj p) f = cross D p f := by
    subst h; rfl
  exact this _ _ _

/-- The interchange of a right action. -/
theorem cross_actRight (x' : D.hom l i) (z : D.EndUnit l) :
    cross D ((D.actRight x').obj z) f = cross D z (((D.left x').map x y).obj f) := by
  rw [← cross_middle]
  have (a : D.hom l i) (h : a = x') (p : a ⟶ a) : cross D ((castEnd h).obj p) f = cross D p f := by
    subst h; rfl
  exact this _ _ _

/-- The interchange with a right action. -/
theorem cross_actRight_right (y' : D.hom j l) (z : D.EndUnit j) :
    cross D f ((D.actRight y').obj z) = tensorRight D y' (cross D f z) := by
  rw [← mul_one (cross D f _), ← map_one (tensorRight D y'), ← crossInv_mul_cross D f z, map_mul,
    ← crossInv_actRight, ← mul_assoc, cross_mul_crossInv, one_mul]

/-- The inverse interchange of a right action. -/
theorem crossInv_actRight_left (x' : D.hom l i) (z : D.EndUnit l) :
    crossInv D ((D.actRight x').obj z) f = crossInv D z (((D.left x').map x y).obj f) := by
  rw [← mul_one (crossInv D _ f), ← cross_mul_crossInv D z (((D.left x').map x y).obj f),
    ← cross_actRight, ← mul_assoc, crossInv_mul_cross, one_mul]

end FurtherProofs.Cells
