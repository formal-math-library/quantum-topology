/-
Sum diagrams in a symmetric monoidal category and their objects at the elements.
-/
import Canon.Published2.GammaSpace.SumDiagram
import Mathlib.Data.Finset.Basic

/-!
# Sum diagrams and their objects at the elements

A sum diagram over `⟨m⟩` has an object for each set of elements, and so one for each of the `m`
elements.  A morphism of sum diagrams is determined by its values at the elements.

## Main definitions and results

* `Published2.SumDiagram.elements S`: the elements of `⟨m⟩` with numbers in a finite set.
* `Published2.SumDiagram.hom_ext_elements`: morphisms with the same values at the elements are
  equal.
* `Published2.SumDiagram.eq_unit_of_zero`: over `⟨0⟩` there is one sum diagram.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published2.SumDiagram

variable {m : ℕ}

namespace Index

/-- The union of two sets. -/
def union (S T : Index m) : Index m := ⟨S.1 ∪ T.1, fun h => h.elim S.2 T.2⟩

/-- A set is its own union with the empty set. -/
theorem isSum_empty (S : Index m) : S.IsSum .empty S :=
  ⟨Set.disjoint_empty S.1, Set.union_empty S.1⟩

variable {S T U ST TU V : Index m}

/-- The union of two disjoint sets. -/
theorem isSum_union (h : Disjoint S.1 T.1) : S.IsSum T (S.union T) :=
  ⟨h, rfl⟩

/-- The union of disjoint sets in the other order. -/
theorem IsSum.symm (h : S.IsSum T U) : T.IsSum S U :=
  ⟨h.1.symm, (Set.union_comm _ _).trans h.2⟩

/-- The union of two disjoint sets is determined by them. -/
theorem IsSum.union_eq (h : S.IsSum T U) : S.union T = U :=
  Subtype.ext h.2

end Index

/-- The set of the elements of `⟨m⟩` with numbers in a finite set. -/
def elements (S : Finset (Fin m)) : Index m :=
  ⟨(Fin.succ '' (S : Set (Fin m)) : Set (Fin (m + 1))), fun ⟨i, _, h⟩ => Fin.succ_ne_zero i h⟩

/-- Every set of elements of `⟨m⟩` without the base point is given by their numbers. -/
theorem elements_surjective : Function.Surjective (elements (m := m)) := fun S => by
  classical
  let S' : Set (Fin (m + 1)) := S.1
  refine ⟨Finset.univ.filter fun i : Fin m => i.succ ∈ S', Subtype.ext ?_⟩
  change Fin.succ '' _ = S'
  ext j
  induction j using Fin.cases with
  | zero => exact iff_of_false (fun ⟨i, _, h⟩ => Fin.succ_ne_zero i h) S.2
  | succ i => simp

/-- A set of elements determines the set of their numbers. -/
theorem elements_injective : Function.Injective (elements (m := m)) := fun _ _ h =>
  Finset.coe_injective ((Fin.succ_injective m).image_injective (congrArg Subtype.val h))

/-- No numbers give no elements. -/
theorem elements_empty : elements (∅ : Finset (Fin m)) = .empty :=
  Subtype.ext (by
    change Fin.succ '' ((∅ : Finset (Fin m)) : Set (Fin m)) = ∅
    simp)

/-- One number gives one element. -/
theorem elements_singleton_val (i : Fin m) : (elements {i}).1 = {i.succ} := by
  change Fin.succ '' (({i} : Finset (Fin m)) : Set (Fin m)) = _
  simp

/-- One number gives the set with one element. -/
theorem elements_singleton {i : Fin m} {S : Index m} (h : S.1 = {i.succ}) : elements {i} = S :=
  Subtype.ext ((elements_singleton_val i).trans h.symm)

/-- A union of sets of numbers gives the union of the sets of elements. -/
theorem elements_union (S T : Finset (Fin m)) :
    elements (S ∪ T) = (elements S).union (elements T) :=
  Subtype.ext (by
    change Fin.succ '' ((S ∪ T : Finset (Fin m)) : Set (Fin m)) = Fin.succ '' _ ∪ Fin.succ '' _
    rw [Finset.coe_union, Set.image_union])

/-- Sets of elements are disjoint exactly when the sets of their numbers are. -/
theorem disjoint_elements {S T : Finset (Fin m)} :
    Disjoint (elements S).1 (elements T).1 ↔ Disjoint S T :=
  (Set.disjoint_image_iff (Fin.succ_injective m)).trans Finset.disjoint_coe

/-- A set of elements of `⟨m⟩` is obtained from the empty set by adding single elements. -/
theorem induction_elements {p : Index m → Prop} (h₀ : p .empty)
    (h₁ : ∀ i {S T : Index m}, (elements {i}).IsSum S T → p S → p T) (S : Index m) : p S := by
  obtain ⟨S, rfl⟩ := elements_surjective S
  induction S using Finset.induction_on with
  | empty => exact elements_empty ▸ h₀
  | insert i S hi ih =>
    have hd : Disjoint (elements {i}).1 (elements S).1 :=
      disjoint_elements.2 (Finset.disjoint_singleton_left.2 hi)
    rw [Finset.insert_eq, elements_union]
    exact h₁ i (Index.isSum_union hd) ih

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {X Y : SumDiagram C m}

/-- A morphism of sum diagrams is determined by its values at the sets with one element. -/
theorem hom_ext_elements {f g : X ⟶ Y} (h : ∀ i, f.1 (elements {i}) = g.1 (elements {i})) :
    f = g :=
  Subtype.ext <| funext <| induction_elements (f.2.1.trans g.2.1.symm) fun i S T hT ih => by
    rw [← cancel_epi (X.sum hT).hom, f.2.2, g.2.2, h, ih]

/-- The sum diagram with the unit at every set. -/
def unit (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (m : ℕ) :
    SumDiagram C m where
  obj _ := 𝟙_ C
  sum _ := λ_ (𝟙_ C)
  obj_empty := rfl
  sum_empty _ := by simp [unitors_equal]
  sum_comm _ _ := by rw [braiding_leftUnitor, unitors_equal]
  sum_assoc _ _ _ _ := by rw [← Category.assoc, triangle, unitors_equal]

/-- Over the pointed set with the base point alone there is one sum diagram. -/
theorem eq_unit_of_zero (X : SumDiagram C 0) : X = unit C 0 := by
  have hI (S : Index 0) : S = .empty := Subtype.ext (Set.ext fun j => by
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact iff_of_false S.2 id)
  obtain ⟨X, ρ, h, h', -, -⟩ := X
  obtain rfl : X = fun _ => 𝟙_ C := funext fun S => (congrArg X (hI S)).trans h
  have e {S T U : Index 0} (hS : S.IsSum T U) : ρ hS = λ_ (𝟙_ C) := Iso.ext <| by
    obtain rfl : S = U := (hI S).trans (hI U).symm
    obtain rfl := hI T
    rw [h', unitors_equal]
    simp
  congr 1
  funext S T U hS
  exact e hS

end Published2.SumDiagram
