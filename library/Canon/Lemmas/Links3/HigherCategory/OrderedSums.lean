import Canon.Lemmas.Links3.HigherCategory.SumDiagram
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Sum diagrams in preordered commutative monoids

A preordered commutative monoid `M` is a symmetric monoidal category: there is one arrow from `x` to
`y` if `x ≤ y` and none otherwise, and the tensor product is the addition.  A family of elements of
`M` gives a sum diagram in `M`, with the sums of its entries over all sets.

## Main definitions

* `Published3.OrderedSums.monoidal M`, `Published3.OrderedSums.symmetric M`: the structure of a
  symmetric monoidal category.
* `Published3.OrderedSums.sums x`: the sum diagram of a family `x` of elements.
-/

universe u

open CategoryTheory MonoidalCategory

namespace Published3.OrderedSums

section Structure

variable (M : Type u) [AddCommMonoid M] [Preorder M] [IsOrderedAddMonoid M]

/-- A preordered commutative monoid as a monoidal category: the tensor product is the addition. -/
@[implicit_reducible]
def monoidal : MonoidalCategory M where
  tensorObj x y := x + y
  whiskerLeft x _ _ f := homOfLE (add_le_add_right (leOfHom f) x)
  whiskerRight f y := homOfLE (add_le_add_left (leOfHom f) y)
  tensorUnit := 0
  associator x y z := eqToIso (add_assoc x y z)
  leftUnitor x := eqToIso (zero_add x)
  rightUnitor x := eqToIso (add_zero x)

attribute [local instance] monoidal in
/-- The addition of a preordered commutative monoid is symmetric. -/
@[implicit_reducible]
def symmetric : SymmetricCategory M where
  braiding x y := eqToIso (add_comm x y)

end Structure

variable {A : FinitePointed}

/-- Sum diagrams in a partial order are equal when their values at the one-element sets are. -/
theorem ext_single {M : Type u} [PartialOrder M] [MonoidalCategory M] [SymmetricCategory M]
    {X Y : SumDiagram M A}
    (h : ∀ a ha, X.obj (SumDiagrams.single a ha) = Y.obj (SumDiagrams.single a ha)) : X = Y := by
  obtain ⟨f, -⟩ := SumDiagrams.exists_hom fun a ha => eqToHom (h a ha)
  obtain ⟨g, -⟩ := SumDiagrams.exists_hom fun a ha => eqToHom (h a ha).symm
  have h' : X.obj = Y.obj := funext fun S => le_antisymm (leOfHom (f.app S)) (leOfHom (g.app S))
  obtain ⟨X, σ, _, _, _, _⟩ := X
  obtain ⟨Y, τ, _, _, _, _⟩ := Y
  obtain rfl : X = Y := h'
  have h'' : @σ = @τ := by
    funext S T R h hR
    exact Iso.ext (Subsingleton.elim _ _)
  subst h''
  rfl

variable {M : Type u} [Preorder M] [MonoidalCategory M] [SymmetricCategory M]

/-- There is at most one map between two sum diagrams in a preorder. -/
instance subsingleton_hom (X Y : SumDiagram M A) : Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ => SumDiagram.Hom.ext (funext fun _ => Subsingleton.elim _ _)⟩

/-- In a preorder there is a map of sum diagrams when the values at the one-element sets are
related. -/
theorem nonempty_hom_iff {X Y : SumDiagram M A} : Nonempty (X ⟶ Y) ↔
    ∀ a ha, X.obj (SumDiagrams.single a ha) ≤ Y.obj (SumDiagrams.single a ha) :=
  ⟨fun ⟨f⟩ _ _ => leOfHom (f.app _),
    fun h => ⟨(SumDiagrams.exists_hom fun a ha => homOfLE (h a ha)).choose⟩⟩

variable [AddCommMonoid M] (h₀ : 𝟙_ M = 0) (h₁ : ∀ x y : M, x ⊗ y = x + y)

/-- The sum diagram of a family of elements of a preordered commutative monoid: the value at a set
is the sum of the entries at its elements. -/
noncomputable def sums (x : A.obj.X → M) : SumDiagram M A where
  obj S := ∑ᶠ a ∈ S.1, x a
  sum h hR :=
    have : Finite A.obj.X := A.property
    eqToIso ((h₁ _ _).trans ((finsum_mem_union h (Set.toFinite _) (Set.toFinite _)).symm.trans
      (congrArg (fun S => ∑ᶠ a ∈ S, x a) hR)))
  obj_empty h := (congrArg (fun S => ∑ᶠ a ∈ S, x a) h).trans (finsum_mem_empty.trans h₀.symm)
  sum_empty _ _ _ := Subsingleton.elim _ _
  sum_comm _ _ _ := Subsingleton.elim _ _
  sum_assoc _ _ _ _ _ _ _ _ := Subsingleton.elim _ _

/-- The value of the sum diagram of a family at a one-element set is the entry there. -/
theorem sums_single (x : A.obj.X → M) (a ha) :
    (sums h₀ h₁ x).obj (SumDiagrams.single a ha) = x a :=
  finsum_mem_singleton

end Published3.OrderedSums
