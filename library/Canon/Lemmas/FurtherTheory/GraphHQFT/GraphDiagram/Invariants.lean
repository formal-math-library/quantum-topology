import Canon.FurtherTheory.GraphHQFT.GraphDiagram
import Mathlib.CategoryTheory.Monoidal.Free.Coherence

/-!
# Invariants of isotopy of coloured `G`-graphs

* `FurtherTheory.GraphHQFT.GraphDiagram.numCoupons`: the number of coupons.
* `FurtherTheory.GraphHQFT.GraphDiagram.objects`: the objects that colour the arcs.
* `FurtherTheory.GraphHQFT.GraphDiagram.rowDegree_eq_of_numCoupons`: a graph without coupons joins
  rows of the same degree.
-/

open CategoryTheory MonoidalCategory TensorCat
open RibbonDiagramB (dualRow)

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}

/-- Rows with the same colours and another bracketing have the same degree. -/
theorem rowDegree_eq_of_hom {X Y : Row S} (s : X ⟶ Y) : rowDegree X = rowDegree Y := by
  induction s using FreeMonoidalCategory.Hom.inductionOn with
  | id X => rfl
  | α_hom X Y Z => exact mul_assoc _ _ _
  | α_inv X Y Z => exact (mul_assoc _ _ _).symm
  | l_hom X => exact one_mul _
  | l_inv X => exact (one_mul _).symm
  | ρ_hom X => exact mul_one _
  | ρ_inv X => exact (mul_one _).symm
  | comp s t hs ht => exact hs.trans ht
  | whiskerLeft X s hs => exact congrArg (rowDegree X * ·) hs
  | whiskerRight s Z hs => exact congrArg (· * rowDegree Z) hs

/-- The degree of the dual row is the inverse. -/
theorem rowDegree_dualRow : ∀ X : Row S, rowDegree (dualRow X) = (rowDegree X)⁻¹
  | .of (_, true) => rfl
  | .of (V, false) => (inv_inv V.degree).symm
  | .unit => inv_one.symm
  | .tensor X Y => by
    change rowDegree (dualRow Y) * rowDegree (dualRow X) = (rowDegree X * rowDegree Y)⁻¹
    rw [rowDegree_dualRow X, rowDegree_dualRow Y, mul_inv_rev]

/-- The objects that colour a row, along the chosen tracks. -/
def rowObjects : Row S → Set C
  | .of (V, _) => {V.2.2.obj}
  | .unit => ∅
  | .tensor X Y => rowObjects X ∪ rowObjects Y

/-- The objects of two rows side by side. -/
theorem rowObjects_tensorObj (X Y : Row S) : rowObjects (X ⊗ Y) = rowObjects X ∪ rowObjects Y :=
  rfl

/-- The empty row has no objects. -/
theorem rowObjects_tensorUnit : rowObjects (𝟙_ (Row S)) = ∅ :=
  rfl

/-- A further detour keeps the objects along the chosen tracks. -/
theorem rowObjects_moveRow (g : G) : ∀ X : Row S,
    rowObjects ((moveRow S g).obj X) = rowObjects X
  | .of _ => rfl
  | .unit => rfl
  | .tensor X Y => congrArg₂ (· ∪ ·) (rowObjects_moveRow g X) (rowObjects_moveRow g Y)

/-- The dual row has the same objects. -/
theorem rowObjects_dualRow : ∀ X : Row S, rowObjects (dualRow X) = rowObjects X
  | .of (_, true) => rfl
  | .of (_, false) => rfl
  | .unit => rfl
  | .tensor X Y => (congrArg₂ (· ∪ ·) (rowObjects_dualRow Y) (rowObjects_dualRow X)).trans
      (Set.union_comm _ _)

/-- Rows with the same colours and another bracketing have the same objects. -/
theorem rowObjects_eq_of_hom {X Y : Row S} (s : X ⟶ Y) : rowObjects X = rowObjects Y := by
  induction s using FreeMonoidalCategory.Hom.inductionOn with
  | id X => rfl
  | α_hom X Y Z => exact Set.union_assoc _ _ _
  | α_inv X Y Z => exact (Set.union_assoc _ _ _).symm
  | l_hom X => exact Set.empty_union _
  | l_inv X => exact (Set.empty_union _).symm
  | ρ_hom X => exact Set.union_empty _
  | ρ_inv X => exact (Set.union_empty _).symm
  | comp s t hs ht => exact hs.trans ht
  | whiskerLeft X s hs => exact congrArg (rowObjects X ∪ ·) hs
  | whiskerRight s Z hs => exact congrArg (· ∪ rowObjects Z) hs

variable [RightRigidCategory C]

namespace GraphDiagram

/-- The number of coupons of a graph. -/
def numCoupons : ∀ {X Y : Row S}, GraphDiagram S X Y → ℕ
  | _, _, .comp f g => numCoupons f + numCoupons g
  | _, _, .tensor f g => numCoupons f + numCoupons g
  | _, _, .coupon _ _ _ => 1
  | _, _, _ => 0

/-- A conjugate has as many coupons. -/
theorem numCoupons_conj (g : G) : ∀ {X Y : Row S} (f : GraphDiagram S X Y),
    (f.conj g).numCoupons = f.numCoupons
  | _, _, .strands _ => rfl
  | _, _, .comp f f' => congrArg₂ (· + ·) (numCoupons_conj g f) (numCoupons_conj g f')
  | _, _, .tensor f f' => congrArg₂ (· + ·) (numCoupons_conj g f) (numCoupons_conj g f')
  | _, _, .crossing _ _ _ _ => rfl
  | _, _, .crossingInv _ _ _ _ => rfl
  | _, _, .cup _ _ _ => rfl
  | _, _, .cap _ _ _ => rfl
  | _, _, .coupon _ _ _ => rfl

/-- **Isotopic graphs have the same number of coupons.** -/
theorem Isotopic.numCoupons_eq {X Y : Row S} {f g : GraphDiagram S X Y} (h : f.Isotopic g) :
    f.numCoupons = g.numCoupons := by
  induction h with
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | crossing_naturality_right X f => simp [numCoupons, numCoupons_conj]
  | _ => simp_all [numCoupons, curl, turnedCurl, add_assoc, add_left_comm, add_comm]

/-- A graph without coupons joins rows of the same degree. -/
theorem rowDegree_eq_of_numCoupons : ∀ {X Y : Row S} (f : GraphDiagram S X Y),
    f.numCoupons = 0 → rowDegree X = rowDegree Y
  | _, _, .strands s, _ => rowDegree_eq_of_hom s
  | _, _, .comp f g, h => (rowDegree_eq_of_numCoupons f (Nat.eq_zero_of_add_eq_zero_right h)).trans
      (rowDegree_eq_of_numCoupons g (Nat.eq_zero_of_add_eq_zero_left h))
  | _, _, .tensor f g, h => congrArg₂ (· * ·)
      (rowDegree_eq_of_numCoupons f (Nat.eq_zero_of_add_eq_zero_right h))
      (rowDegree_eq_of_numCoupons g (Nat.eq_zero_of_add_eq_zero_left h))
  | _, _, .crossing X Y _ rfl, _ => by
    change rowDegree X * rowDegree Y = rowDegree ((moveRow S (rowDegree X)).obj Y) * rowDegree X
    rw [rowDegree_moveRow, inv_mul_cancel_right]
  | _, _, .crossingInv X Y _ rfl, _ => by
    change rowDegree ((moveRow S (rowDegree X)).obj Y) * rowDegree X = rowDegree X * rowDegree Y
    rw [rowDegree_moveRow, inv_mul_cancel_right]
  | _, _, .cup X _ rfl, _ => by
    change 1 = rowDegree X * rowDegree (dualRow X)
    rw [rowDegree_dualRow, mul_inv_cancel]
  | _, _, .cap X _ rfl, _ => by
    change rowDegree (dualRow X) * rowDegree X = 1
    rw [rowDegree_dualRow, inv_mul_cancel]

/-- The objects that colour the arcs of a graph, along the chosen tracks. -/
def objects : ∀ {X Y : Row S}, GraphDiagram S X Y → Set C
  | _, _, .comp f g => objects f ∪ objects g
  | _, _, .tensor f g => objects f ∪ objects g
  | X, Y, _ => rowObjects X ∪ rowObjects Y

/-- The ends of a graph have their objects among those of the arcs. -/
theorem rowObjects_subset : ∀ {X Y : Row S} (f : GraphDiagram S X Y),
    rowObjects X ⊆ objects f ∧ rowObjects Y ⊆ objects f
  | _, _, .comp f g => ⟨(rowObjects_subset f).1.trans Set.subset_union_left,
      (rowObjects_subset g).2.trans Set.subset_union_right⟩
  | _, _, .tensor f g => ⟨Set.union_subset_union (rowObjects_subset f).1 (rowObjects_subset g).1,
      Set.union_subset_union (rowObjects_subset f).2 (rowObjects_subset g).2⟩
  | _, _, .strands _ => ⟨Set.subset_union_left, Set.subset_union_right⟩
  | _, _, .crossing _ _ _ _ => ⟨Set.subset_union_left, Set.subset_union_right⟩
  | _, _, .crossingInv _ _ _ _ => ⟨Set.subset_union_left, Set.subset_union_right⟩
  | _, _, .cup _ _ _ => ⟨Set.subset_union_left, Set.subset_union_right⟩
  | _, _, .cap _ _ _ => ⟨Set.subset_union_left, Set.subset_union_right⟩
  | _, _, .coupon _ _ _ => ⟨Set.subset_union_left, Set.subset_union_right⟩

/-- A conjugate has the same objects along the chosen tracks. -/
theorem objects_conj (g : G) : ∀ {X Y : Row S} (f : GraphDiagram S X Y),
    objects (f.conj g) = objects f
  | _, _, .comp f f' => congrArg₂ (· ∪ ·) (objects_conj g f) (objects_conj g f')
  | _, _, .tensor f f' => congrArg₂ (· ∪ ·) (objects_conj g f) (objects_conj g f')
  | _, _, .strands _ => congrArg₂ (· ∪ ·) (rowObjects_moveRow g _) (rowObjects_moveRow g _)
  | _, _, .crossing X Y Y' _ => congrArg₂ (· ∪ ·) (rowObjects_moveRow g (X.tensor Y))
      (rowObjects_moveRow g (Y'.tensor X))
  | _, _, .crossingInv X Y Y' _ => congrArg₂ (· ∪ ·) (rowObjects_moveRow g (Y'.tensor X))
      (rowObjects_moveRow g (X.tensor Y))
  | _, _, .cup X X' _ => congrArg (∅ ∪ ·) (rowObjects_moveRow g (X.tensor X'))
  | _, _, .cap X X' _ => congrArg (· ∪ ∅) (rowObjects_moveRow g (X'.tensor X))
  | _, _, .coupon X Y _ => congrArg₂ (· ∪ ·) (rowObjects_moveRow g X) (rowObjects_moveRow g Y)

/-- **Isotopic graphs have the same objects on their arcs.** -/
theorem Isotopic.objects_eq {X Y : Row S} {f g : GraphDiagram S X Y} (h : f.Isotopic g) :
    objects f = objects g := by
  induction h with
  | refl f => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp _ _ ih ih' => exact congrArg₂ (· ∪ ·) ih ih'
  | tensor _ _ ih ih' => exact congrArg₂ (· ∪ ·) ih ih'
  | id_comp f =>
    have h := (rowObjects_subset f).1
    simpa [objects] using h
  | comp_id f =>
    have h := (rowObjects_subset f).2
    simpa [objects] using h
  | assoc f g h => exact Set.union_assoc _ _ _
  | tensor_comp f g f' g' => exact Set.union_union_union_comm _ _ _ _
  | strands_comp s t =>
    have h := rowObjects_eq_of_hom s
    have h' := rowObjects_eq_of_hom t
    simp [objects, h, h']
  | strands_tensor s t => exact Set.union_union_union_comm _ _ _ _
  | associator f g h =>
    have hf := rowObjects_subset f
    have hg := rowObjects_subset g
    have hh := rowObjects_subset h
    ext c
    have := @hf.1 c; have := @hf.2 c; have := @hg.1 c; have := @hg.2 c; have := @hh.1 c
    have := @hh.2 c
    simp only [objects, rowObjects, rowObjects_tensorObj, Set.mem_union]
    grind
  | leftUnitor f =>
    have hf := rowObjects_subset f
    ext c
    have := @hf.1 c; have := @hf.2 c
    simp only [objects, rowObjects, Set.mem_union, Set.mem_empty_iff_false]
    grind
  | rightUnitor f =>
    have hf := rowObjects_subset f
    ext c
    have := @hf.1 c; have := @hf.2 c
    simp only [objects, rowObjects, Set.mem_union, Set.mem_empty_iff_false]
    grind
  | coupon_strands s f t =>
    have hs := rowObjects_eq_of_hom s
    have ht := rowObjects_eq_of_hom t
    ext c
    simp only [objects, hs, ht, Set.mem_union]
    grind
  | crossing_inv X Y Y' h =>
    have h' := (congrArg rowObjects h.symm).trans (rowObjects_moveRow (rowDegree X) Y)
    ext c
    simp only [objects, rowObjects, h', Set.mem_union]
    grind
  | inv_crossing X Y Y' h =>
    have h' := (congrArg rowObjects h.symm).trans (rowObjects_moveRow (rowDegree X) Y)
    ext c
    simp only [objects, rowObjects, h', Set.mem_union]
    grind
  | crossing_tensor X Y Y' Z Z' h h' =>
    have e := (congrArg rowObjects h.symm).trans (rowObjects_moveRow (rowDegree X) Y)
    have e' := (congrArg rowObjects h'.symm).trans (rowObjects_moveRow (rowDegree X) Z)
    ext c
    simp only [objects, rowObjects, rowObjects_tensorObj, e, e', Set.mem_union]
    grind
  | tensor_crossing X X' Y Y' Y'' h' h h'' =>
    have e := (congrArg rowObjects h'.symm).trans (rowObjects_moveRow (rowDegree X') Y)
    have e' := (congrArg rowObjects h.symm).trans (rowObjects_moveRow (rowDegree X) Y')
    ext c
    simp only [objects, rowObjects, rowObjects_tensorObj, e, e', Set.mem_union]
    grind
  | crossing_naturality_left f hf Y Y' h h' =>
    have hs := rowObjects_subset f
    have e := (congrArg rowObjects h.symm).trans (rowObjects_moveRow _ Y)
    ext c
    have := @hs.1 c; have := @hs.2 c
    simp only [objects, rowObjects, e, Set.mem_union]
    grind
  | crossing_naturality_right X f =>
    have hs := rowObjects_subset f
    ext c
    have := @hs.1 c; have := @hs.2 c
    simp only [objects, rowObjects, rowObjects_moveRow, objects_conj, Set.mem_union]
    grind
  | cup_cap X X' h =>
    have e := (congrArg rowObjects h.symm).trans (rowObjects_dualRow X)
    ext c
    simp only [objects, rowObjects, rowObjects_tensorObj, e, Set.mem_union, Set.mem_empty_iff_false]
    grind
  | cap_cup X X' h =>
    have e := (congrArg rowObjects h.symm).trans (rowObjects_dualRow X)
    ext c
    simp only [objects, rowObjects, rowObjects_tensorObj, e, Set.mem_union, Set.mem_empty_iff_false]
    grind
  | cup_unit => simp [objects, rowObjects]
  | cup_tensor X X' Y Y' h h' =>
    have e := (congrArg rowObjects h.symm).trans (rowObjects_dualRow X)
    have e' := (congrArg rowObjects h'.symm).trans (rowObjects_dualRow Y)
    ext c
    simp only [objects, rowObjects, rowObjects_tensorObj, rowObjects_tensorUnit, e, e',
      Set.mem_union, Set.mem_empty_iff_false]
    grind
  | cup_slide hX hX' hY hY' f f' _ ih =>
    have e := (congrArg rowObjects hX.symm).trans (rowObjects_dualRow _)
    have e' := (congrArg rowObjects hY.symm).trans (rowObjects_dualRow _)
    ext c
    have := Set.ext_iff.1 ih c
    simp only [objects, rowObjects, e, e', Set.mem_union, Set.mem_empty_iff_false] at this ⊢
    grind
  | turn_curl V W h =>
    subst h
    ext c
    simp only [curl, turnedCurl, objects, rowObjects, rowObjects_tensorObj, rowObjects_tensorUnit,
      Colour.move, Set.mem_union, Set.mem_empty_iff_false]
    grind

end GraphDiagram

end FurtherTheory.GraphHQFT

end
