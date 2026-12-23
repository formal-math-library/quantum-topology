import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.HigherCat.PathSpace
import Canon.Lemmas.HigherCat.PathSpaceRetract

/-!
# The vertices of the interval

The interval `Δ[1]` contracts onto its vertex `1`, so each of its vertices `Δ[0] ⟶ Δ[1]` is a
weak homotopy equivalence. It has no edge from the vertex `1` to the vertex `0`, so the
path-space fibre product of these two vertices, taken in this order, has no vertex.

## Main statements

* `HigherCat.isWeakEquivalence_stdSimplex_one_vertex`: every vertex of `Δ[1]` is a weak homotopy
  equivalence.
* `HigherCat.isEmpty_hoPullback_const_of_isEmpty_edge`: the path-space fibre product of two
  constant maps at vertices not joined by an edge has no vertex.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace HigherCat

/-- The map from the interval to the point is a weak homotopy equivalence. -/
theorem isWeakEquivalence_stdSimplex_one_from :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) :=
  isWeakEquivalence_of_contraction (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) _
    (homotopyOfEnds intervalMax lift_id_const_zero_intervalMax
      (lift_id_const_one_intervalMax.trans (SSet.comp_const _ _).symm))

/-- Every vertex `Δ[0] ⟶ Δ[1]` of the interval is a weak homotopy equivalence. -/
theorem isWeakEquivalence_stdSimplex_one_vertex (q : Δ[0] ⟶ (Δ[1] : SSet.{u})) :
    IsWeakEquivalence q := by
  refine IsWeakEquivalence.of_comp_right isWeakEquivalence_stdSimplex_one_from ?_
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (q ≫ _) (𝟙 _)]
  exact isWeakEquivalence_id _

/-- Let `z₀` and `z₁` be vertices of `Z` with no edge from `z₀` to `z₁`. The path-space fibre
product of the constant maps `X ⟶ Z` at `z₀` and `Y ⟶ Z` at `z₁` has no vertex. -/
theorem isEmpty_hoPullback_const_of_isEmpty_edge (X Y : SSet.{u}) {Z : SSet.{u}}
    {z₀ z₁ : Z _⦋0⦌} (h : IsEmpty (SSet.Edge z₀ z₁)) :
    IsEmpty ((hoPullback (SSet.const z₀ : X ⟶ Z) (SSet.const z₁ : Y ⟶ Z)) _⦋0⦌) := by
  refine ⟨fun v => h.false ?_⟩
  refine Classical.choice ((pathSpace.exists_hom_iff_nonempty_edge z₀ z₁).1
    ⟨SSet.yonedaEquiv.symm v ≫ hoPullback.path _ _, ?_, ?_⟩)
  · rw [Category.assoc, ← hoPullback.condition₀, SSet.comp_const, SSet.comp_const]
  · rw [Category.assoc, ← hoPullback.condition₁, SSet.comp_const, SSet.comp_const]

/-- The path-space fibre product of the vertices `1` and `0` of the interval, in this order, has
no vertex: the interval has no edge from `1` to `0`. -/
theorem isEmpty_hoPullback_stdSimplex_one_const_one_zero :
    IsEmpty ((hoPullback
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) _⦋0⦌) :=
  isEmpty_hoPullback_const_of_isEmpty_edge _ _
    (not_nonempty_iff.1 fun h => absurd ((stdSimplex_nonempty_edge_iff 1 0).1 h) (by decide))

end HigherCat
