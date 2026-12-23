/-
Families of bounded intervals among the disks of the line.
-/
import Canon.Lemmas.FactorizationHomology.BoxOperad.Algebras
import Canon.Lemmas.FurtherNotions.LineAlgebras.Components

/-!
# Boxes of the line

A box of the line is a bounded open interval, so the families of boxes, which the little cubes of
dimension one and the disks of the line are both compared with, are families of intervals.

## Main definitions

* `FurtherNotions.LineAlgebras.boxIntervals`: the families of boxes among the families of intervals.
* `FurtherNotions.LineAlgebras.boxOrders`: the functor that remembers the order of the boxes.
* `FurtherNotions.LineAlgebras.boxes`: the families of boxes among the families of disks.
-/

universe u

open CategoryTheory SSet Simplicial Set InfinityCat
open FactorizationHomology FactorizationHomology.IntervalOp

noncomputable section

namespace FurtherNotions.LineAlgebras

/-- The interval of a box of the line. -/
abbrev interval (a : RnBox 1) : Set ℝ :=
  Ioo (a.lo 0) (a.hi 0)

/-- It is a disk of the line. -/
theorem isBasic_interval (a : RnBox 1) : IsBasic univ (interval a) :=
  isBasic_univ_iff.2 ⟨nonempty_Ioo.2 (a.lo_lt_hi 0), ordConnected_Ioo, isOpen_Ioo⟩

/-- A point of the line lies in a box when it lies in its interval. -/
theorem mem_set_iff {a : RnBox 1} {x : ℝ} : (fun _ => x) ∈ a.set ↔ x ∈ interval a :=
  RnBox.mem_set.trans ⟨fun h => h 0, fun h i => by obtain rfl := Subsingleton.elim i 0; exact h⟩

/-- Disjoint boxes have disjoint intervals. -/
theorem disjoint_interval {a b : RnBox 1} (h : Disjoint a.set b.set) :
    Disjoint (interval a) (interval b) :=
  Set.disjoint_left.2 fun _ hx hx' => Set.disjoint_left.1 h (mem_set_iff.2 hx) (mem_set_iff.2 hx')

/-- A smaller box has the smaller interval. -/
theorem interval_mono {a b : RnBox 1} (h : a ≤ b) : interval a ⊆ interval b :=
  Ioo_subset_Ioo (h 0).1 (h 0).2

/-- A family of boxes of the line, as a family of intervals. -/
def boxIntervals : BoxTuple 1 ⥤ IntervalFam where
  obj U := ⟨U.card, fun i => ⟨interval (U.box i), isBasic_interval _⟩⟩
  map f := ⟨f.1, fun i i' j h h' hne => disjoint_interval (f.2.2 i i' j h h' hne),
    fun i j h => interval_mono (f.2.1 i j h)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor that remembers, of a family of boxes of the line, the order in which the boxes lie
in those of another family. -/
def boxOrders : BoxTuple 1 ⥤ Assoc :=
  boxIntervals ⋙ orders

/-- A family of boxes of the line, as a family of disks. -/
def boxFamily : BoxTuple 1 ⥤ Fam.{u} (univ : Set ℝ) :=
  boxIntervals ⋙ inclusion

/-- The families of boxes of the line among the families of disks. -/
def boxes : boxTuples.{u + 1} 1 ⟶ (IntervalOp.{u} (univ : Set ℝ)).1 where
  app _ := ↾fun x => (x.down ⋙ boxFamily :)
  naturality _ _ _ := rfl

/-- It lies over pointed finite sets. -/
theorem boxes_proj : boxes.{u} ≫ (IntervalOp.{u} (univ : Set ℝ)).2 = boxTuplesProj 1 :=
  rfl

end FurtherNotions.LineAlgebras

end
