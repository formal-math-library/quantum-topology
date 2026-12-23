import Canon.HigherCat.NUple
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.PathSpace

/-!
# Points of the levels of an n-uple simplicial space

* `HigherCat.Bridge.map_app_map_app`: images of a point along composable operators.
* `HigherCat.Bridge.exists_hoPullback_point`: points of a homotopy fibre product.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

/-- Images of a point along composable operators compose, in any universe. -/
theorem map_app_map_app {N : ℕ} (Z : NUpleSimplicialSpace.{u} N) {a b c : Fin N → SimplexCategory}
    (r : b ⟶ a) (s : c ⟶ b) (z : (Z.obj (op a)) _⦋0⦌) :
    (Z.map s.op).app (op ⦋0⦌) ((Z.map r.op).app (op ⦋0⦌) z) =
      (Z.map (s ≫ r).op).app (op ⦋0⦌) z := by
  rw [op_comp, Z.map_comp]
  rfl

/-- Two points with images in one component give a point of the homotopy fibre product. -/
theorem exists_hoPullback_point {A B C : SSet.{u}} [SSet.KanComplex C] (f : A ⟶ C) (g : B ⟶ C)
    {a : A _⦋0⦌} {b : B _⦋0⦌}
    (h : SSet.π₀.mk (f.app (op ⦋0⦌) a) = SSet.π₀.mk (g.app (op ⦋0⦌) b)) :
    ∃ z : (hoPullback f g) _⦋0⦌, (hoPullback.fst f g).app (op ⦋0⦌) z = a := by
  obtain ⟨c, h₀, h₁⟩ :=
    (pathSpace.exists_hom_iff_nonempty_edge _ _).2 (nonempty_edge_of_π₀_mk_eq C h)
  refine ⟨SSet.yonedaEquiv (hoPullback.mk (SSet.const a) (SSet.const b) c
    (by rw [SSet.const_comp, h₀]) (by rw [SSet.const_comp, h₁])), ?_⟩
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _)).trans (SSet.yonedaEquiv_const a))

end HigherCat.Bridge
