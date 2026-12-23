/-
Numbers of arcs and coupons of composites and disjoint unions.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing

/-!
# Counting the strata of glued graphs

## Main results

* `ColouredCobordism.Composite.arcs_eq`, `ColouredCobordism.Composite.coupons_eq`: a composite has
  the arcs and coupons of both cobordisms and one more coupon for every marked point between them.
* `ColouredCobordism.DisjointUnion.arcs_eq`, `ColouredCobordism.DisjointUnion.coupons_eq`: a disjoint
  union has the arcs and coupons of both cobordisms.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w w' v' v u

namespace FurtherTheory.GraphHQFT.ColouredCobordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N L' M' L'' M'' : ColouredSurface S φ}

namespace Composite

variable {P : ColouredCobordism L M} {R : ColouredCobordism M N} {Q : ColouredCobordism L N}
  (F : P.Composite R Q)

include F

theorem arcs_eq : Q.graph.arcs = P.graph.arcs + R.graph.arcs := by
  simpa using (Fintype.card_of_bijective F.bijective_arc).symm

theorem coupons_eq :
    Q.graph.coupons = M.marks.ncard + (P.graph.coupons + R.graph.coupons) := by
  have := M.finite_marks.to_subtype
  simpa [Nat.card_sum] using (Nat.card_congr (.ofBijective _ F.bijective_coupon)).symm

end Composite

namespace DisjointUnion

variable {D₀ : L.DisjointUnion L' L''} {D₁ : M.DisjointUnion M' M''} {P : ColouredCobordism L M}
  {P' : ColouredCobordism L' M'} {Q : ColouredCobordism L'' M''} (D : DisjointUnion D₀ D₁ P P' Q)

include D

theorem arcs_eq : Q.graph.arcs = P.graph.arcs + P'.graph.arcs := by
  simpa using (Fintype.card_of_bijective D.bijective_arc).symm

theorem coupons_eq : Q.graph.coupons = P.graph.coupons + P'.graph.coupons := by
  simpa using (Fintype.card_of_bijective D.bijective_coupon).symm

end DisjointUnion

end FurtherTheory.GraphHQFT.ColouredCobordism
