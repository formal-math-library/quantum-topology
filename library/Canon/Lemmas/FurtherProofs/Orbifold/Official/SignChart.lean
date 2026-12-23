/-
The charts of a bifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Cover
import Canon.Lemmas.FurtherProofs.Orbifold.SignChart

/-!
# The charts of a bifold

The local groups of a bifold change the signs of coordinates.

## Main result

* `FurtherProofs.Orbifold.Official.hasSignChart`
-/

open scoped Manifold
open InstantonWeb
open FurtherProofs.Orbifold.OrbifoldSpace

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M]

/-- **The local groups of a bifold** change the signs of coordinates. -/
theorem hasSignChart (A : BifoldAtlas n I M S) (x : Bifold A) :
    HasSignChart n 𝓘(ℝ, Coord n) x := by
  obtain ⟨y, rfl⟩ : ∃ y : Over A, (proj y : Bifold A) = x := ⟨_, proj_lift x⟩
  have h1 {v : Coord n} (hv : v ∈ A.domain y.index) :
      (proj (Over.mk y.index v) : Bifold A) = A.chart y.index v := by
    rw [← chart_coord, Over.index_mk, Over.coord_mk hv]
  refine ⟨Over.diffeomorph A y.index, A.axes y.index, ⟨y.coord, y.coord_mem, ?_⟩,
    fun v hv w hw => ?_⟩
  · exact (h1 y.coord_mem).trans (chart_coord y)
  · refine ((congrArg₂ (· = ·) (h1 hv) (h1 hw)).to_iff.trans
      (A.chart_eq_iff _ v hv w hw)).trans (exists_congr fun s => ?_)
    exact and_assoc.trans (and_congr_right' (and_congr_right' PiLp.ext_iff))

end FurtherProofs.Orbifold.Official
