/-
The coupons of a coloured system from the labels of the points dual to the tetrahedra.
-/
import Canon.DefectTQFT.Orbifold.DualGraph
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Sums.Proofs.ColouredSystem

/-!
# The coupons of a coloured system

The lines dual to the triangles of a triangulated bordism have any colours.  The points dual to the
tetrahedra then have labels between the products of the colours of the lines there, and these are
the coupons of the coloured system of the tetrahedra.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_coupons`.
-/

open CategoryTheory DefectTQFT DefectTQFT.SpecialOrbifoldDatum FieldTheoryResults.Orbifold
open MonoidalCategory hiding tensorList
open RibbonGraphB (tensorList)

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y}

/-- **The labels of the points** of a coloured graph along the dual of a triangulation are the
coupons of a system. -/
theorem exists_coupons (t : BordismTriangulation W τ τ') (M : t.toTriangulation.Simplex 2 → V)
    (f : ∀ s, tensorList ((legFaces (t.sign s) false).map fun i => M (s.face i)) ⟶
      tensorList ((legFaces (t.sign s) true).map fun i => M (s.face i))) :
    ∃ c : Coupons t M, ∀ a, Arrow.mk (f (orbifoldTet t a)) = Arrow.mk (c a) := by
  have h : ∀ a, ∃ c : M ((orbifoldTet t a).face ((orbifoldSystem t).port a false 0).rev) ⊗
      M ((orbifoldTet t a).face ((orbifoldSystem t).port a false 1).rev) ⟶
        M ((orbifoldTet t a).face ((orbifoldSystem t).port a true 0).rev) ⊗
          M ((orbifoldTet t a).face ((orbifoldSystem t).port a true 1).rev),
      Arrow.mk (f (orbifoldTet t a)) = Arrow.mk c := fun a => by
    rw [rev_port, rev_port, rev_port, rev_port]
    generalize orbifoldTet t a = s
    generalize f s = g
    revert g
    rcases Int.units_eq_one_or (t.sign s) with h | h <;> rw [h] <;> exact fun g => ⟨g, rfl⟩
  choose c hc using h
  exact ⟨c, hc⟩

end FurtherTheorems.GeneralisedOrbifolds

end
