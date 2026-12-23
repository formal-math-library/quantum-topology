import Canon.Lemmas.InfinityCat.LeftTensoredHomotopy
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.LocalizationExistence

/-!
# Free arrows into families of modules

Let `r : M ⟶ A` be left tensored over `p : A ⟶ N(Δᵒᵖ)` and `v : N(Δᵒᵖ) × T ⟶ M` a family of
left modules in it.  An arrow `e` from an object `x` to the value at `[0]` of a member `y` is
*free* if the composite of `a ⊗ e` with the multiplication, an arrow from `a ⊗ x` to the
underlying object of `y`, is invertible: an object over `[1]` that projects to `x` maps to the
value at `[1]`, invertibly over `A`, so as to complete `e`, and its image at `[0]` is the tensor
product.  This is the criterion for `y` to be the free module on `x` (Lurie, *Higher algebra*,
Proposition 4.2.4.2).

## Main definitions and results

* `InfinityCat.IsFreeArrow p r v y e`: the edge `e` is free.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

open HomotopyAction
open InfinityCat.LocalizationExistence (pairEdge)

variable {A M T : SSet.{u}}

/-- The vertex `[k]` of the first factor with a vertex of the second. -/
abbrev atOrdinal (T : SSet.{u}) (k : ℕ) (y : T _⦋0⦌) : (NDelta.{u} 1 ⊗ T) _⦋0⦌ :=
  (NDelta.pt fun _ => ⦋k⦌, y)

/-- The edge of a family at the inclusion of the last vertex of `[1]`. -/
abbrev lastValue (v : NDelta.{u} 1 ⊗ T ⟶ M) (y : T _⦋0⦌) :
    Edge (v.app _ (atOrdinal T 1 y)) (v.app _ (atOrdinal T 0 y)) :=
  (pairEdge (NDelta.lastVertexEdge.{u} 1) (Edge.id y)).map v

/-- The edge of a family at the inclusion of the first vertex of `[1]`. -/
abbrev firstValue (v : NDelta.{u} 1 ⊗ T ⟶ M) (y : T _⦋0⦌) :
    Edge (v.app _ (atOrdinal T 1 y)) (v.app _ (atOrdinal T 0 y)) :=
  (pairEdge (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))) (Edge.id y)).map v

/-- An edge `e` from `x` to the value at `[0]` of `y` is free: an object over `[1]` that projects
to `x` has an edge to the value at `[1]` that is invertible over `A` and completes `e`, and
followed by the edge at the first vertex it is coCartesian. -/
def IsFreeArrow (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) (v : NDelta.{u} 1 ⊗ T ⟶ M) {x : M _⦋0⦌}
    (y : T _⦋0⦌) (e : Edge x (v.app _ (atOrdinal T 0 y))) : Prop :=
  ∃ (W : M _⦋0⦌) (ε : Edge W (v.app _ (atOrdinal T 1 y))) (π : Edge W x)
    (α : Edge W (v.app _ (atOrdinal T 0 y))),
    IsInvertibleEdge (ε.map r) ∧ IsCoCartesianEdge (r ≫ p) π.edge ∧
    (r ≫ p).app _ π.edge = (NDelta.lastVertexEdge 1).edge ∧ IsCoCartesianEdge (r ≫ p) α.edge ∧
    HomotopyCategory.homMk ε.toTruncated ≫ HomotopyCategory.homMk (lastValue v y).toTruncated =
      HomotopyCategory.homMk π.toTruncated ≫ HomotopyCategory.homMk e.toTruncated ∧
    HomotopyCategory.homMk ε.toTruncated ≫ HomotopyCategory.homMk (firstValue v y).toTruncated =
      HomotopyCategory.homMk α.toTruncated

/-- An invertible endomorphism of `[1]`, or any endomorphism of `[0]`, is the identity. -/
theorem HomotopyAction.ordinal_eq_id {k : ℕ} (f : ordinal.{u} k ⟶ ordinal k)
    (hf : k = 0 ∨ IsIso f) : f = 𝟙 _ := by
  refine Quiver.Hom.unop_inj (funext fun i => ?_)
  obtain rfl | hf := hf
  · exact @Subsingleton.elim (⦋0⦌ ⟶ ⦋0⦌) _ _ _
  · exact @SimplexCategory.eq_id_of_isIso _ _
      ⟨⟨(inv f).unop i, congrFun (congrArg Quiver.Hom.unop (IsIso.inv_hom_id f)) i,
        congrFun (congrArg Quiver.Hom.unop (IsIso.hom_inv_id f)) i⟩⟩

end InfinityCat
