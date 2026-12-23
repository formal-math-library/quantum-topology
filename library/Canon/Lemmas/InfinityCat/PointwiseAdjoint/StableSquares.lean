import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.TransportLink
import Canon.InfinityCat.UnitTransformation

/-!
# Squares along which universal arrows to the ends of sections are stable

Over a square of the base, read as an edge in the second direction from the edge on the left to
that on the right, restriction to the ends of the edges is seen through the restrictions from the
square.  The square is stable when a morphism over its top that gives a universal arrow on the
left gives one on the right.

## Main definitions

* `InfinityCat.IsUniversalAlong a c G e`: the image of `e` is a universal arrow.
* `InfinityCat.MarkedPair.IsStableSquare`: the condition.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {X Y X₀ Y₀ : SSet.{u}}

/-- The image under `c` of the arrow `e : w ⟶ R x` is a universal arrow to `G` at the image of
`x` under `a`. -/
def IsUniversalAlong {R : X ⟶ Y} (a : X ⟶ X₀) (c : Y ⟶ Y₀) (G : X₀ ⟶ Y₀) {w : Y _⦋0⦌}
    {x : X _⦋0⦌} (e : Edge w (R.app _ x)) : Prop :=
  ∃ e' : Edge (c.app _ w) (G.app _ (a.app _ x)), e'.edge = c.app _ e.edge ∧ IsUniversalArrow G e'

end InfinityCat

namespace InfinityCat.MarkedPair

variable {E S : SSet.{u}}

/-- The start of an edge. -/
abbrev edgeStart : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)

/-- The end of an edge. -/
abbrev edgeEnd : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 1)

/-- The start of the top is the end of the left side. -/
theorem edgeStart_endIncl_one :
    edgeStart ≫ endIncl 1 (Δ[1] : SSet.{u}) = edgeEnd ≫ ι₀ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    simp [edgeStart, edgeEnd, endIncl, ι₀, comp_const]

/-- The end of the top is the end of the right side. -/
theorem edgeEnd_endIncl_one :
    edgeEnd ≫ endIncl 1 (Δ[1] : SSet.{u}) = edgeEnd ≫ ι₁ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [edgeEnd, endIncl, ι₁, comp_const]

variable (q : E ⟶ S) (u : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S)

/-- The morphism over the top gives a universal arrow to the end of the left side. -/
abbrev IsUniversalLeft {a : (sectionsOver q u) _⦋0⦌}
    {b : (sectionsOver q (endIncl 1 (Δ[1] : SSet.{u}) ≫ u)) _⦋0⦌}
    (e : Edge b ((restriction q (endIncl 1 (Δ[1] : SSet.{u})) rfl).app _ a)) : Prop :=
  IsUniversalAlong (restriction q ι₀ (rfl : ι₀ ≫ u = _))
    (restriction q edgeStart
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u) edgeStart_endIncl_one).trans
        (Category.assoc _ _ _))))
    (restriction q edgeEnd (rfl : edgeEnd ≫ ι₀ ≫ u = _)) e

/-- The morphism over the top gives a universal arrow to the end of the right side. -/
abbrev IsUniversalRight {a : (sectionsOver q u) _⦋0⦌}
    {b : (sectionsOver q (endIncl 1 (Δ[1] : SSet.{u}) ≫ u)) _⦋0⦌}
    (e : Edge b ((restriction q (endIncl 1 (Δ[1] : SSet.{u})) rfl).app _ a)) : Prop :=
  IsUniversalAlong (restriction q ι₁ (rfl : ι₁ ≫ u = _))
    (restriction q edgeEnd
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u) edgeEnd_endIncl_one).trans
        (Category.assoc _ _ _))))
    (restriction q edgeEnd (rfl : edgeEnd ≫ ι₁ ≫ u = _)) e

/-- A square of the base is stable for `q` when universality on the left gives it on the right. -/
def IsStableSquare : Prop :=
  ∀ {a : (sectionsOver q u) _⦋0⦌}
    {b : (sectionsOver q (endIncl 1 (Δ[1] : SSet.{u}) ≫ u)) _⦋0⦌}
    (e : Edge b ((restriction q (endIncl 1 (Δ[1] : SSet.{u})) rfl).app _ a)),
      IsUniversalLeft q u e → IsUniversalRight q u e

end InfinityCat.MarkedPair
