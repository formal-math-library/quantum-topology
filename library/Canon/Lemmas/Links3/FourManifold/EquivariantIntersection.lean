/-
Equivariant intersection numbers sort the common points by sheets.
-/
import Canon.Lemmas.DiscEmbedding.SheetCount
import Canon.Published3.FourManifold.EquivariantIntersection

/-!
# Equivariant intersection numbers and sheets

The coefficient of the equivariant intersection number at a deck transformation is the number of
common points on one sheet of the covering, counted with signs.

## Main results

* `Published3.Links.sheetNumber_eq_equivariantIntersectionNumber`: the two agree.
-/

open Manifold
open scoped Manifold

namespace Published3.Links

open FourManifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
  {Y G : Type*} [Group G] [MulAction G Y]

/-- The number of common points on the sheet `x` is the coefficient at `x` of the equivariant
intersection number. -/
theorem sheetNumber_eq_equivariantIntersectionNumber (oA : Orientation IA A) (oB : Orientation IB B)
    (oN : Orientation IN N) (p : Y → N) (f' : A → Y) (g' : B → Y) (x : G) :
    DiscEmbedding.sheetNumber oA oB oN (p ∘ f') (p ∘ g') f' g' x =
      equivariantIntersectionNumber oA oB oN p f' g' x := by
  classical
  rw [equivariantIntersectionNumber, finsum_mem_def]
  refine finsum_congr fun z => ?_
  rw [Set.indicator_apply]
  exact if_congr Iff.rfl rfl rfl

end Published3.Links
