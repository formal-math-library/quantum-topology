import Canon.Lemmas.Links3.Proofs.Hyperbolic.CuspNeighbourhood
import Canon.Manifold3.GromovNorm.Proofs.CuspNeighbourhood
import Canon.Published3.Hyperbolic.Horoball

/-!
# The ends of a hyperbolic manifold and its cusps

The proof of the proportionality of the Gromov norm and the volume cuts a complete hyperbolic
3-manifold along horoballs. Its horoballs are the official ones, and the region that it removes is
the union of the official neighbourhoods of the cusps.

## Main results

* `Published3.Links.CuspRegion.highPart_eq_horoball`
* `Published3.Links.CuspRegion.exists_cuspRegion_eq`
-/

open Hyperbolic Manifold3.Straighten
open scoped MatrixGroups

namespace Published3.Links.CuspRegion

/-- **Horoballs.** -/
theorem highPart_eq_horoball (g : SL(2, ℂ)) (T : ℝ) :
    highPart g T = Published3.Hyperbolic.horoball (moebius g) T :=
  rfl

/-- **The ends.** The closed horoballs of any height `r > 1` cover neighbourhoods of the cusps. With
`r` as the unit of height, the region above the height `T` is the union of the official
neighbourhoods of the cusps of height `T / r`. -/
theorem exists_cuspRegion_eq {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
    (C : CuspSystem S k) {r : ℝ} (hr : 1 < r) :
    ∃ hg : ∀ i, S.IsCuspHoroball (C.g i * dilationMatrix r (one_pos.trans hr)),
      ∀ T, cuspRegion S C.g T = ⋃ i, Published3.Hyperbolic.cuspNeighbourhood S (hg i) (T / r) := by
  choose hg h using fun i => CuspNeighbourhood.exists_deepCusp_eq_cuspNeighbourhood
    (⟨C.linearIndependent, C.apply_m, C.apply_l, C.eq_of_meet, C.cover⟩ :
      S.IsCuspCoordinates C.m C.l C.g C.a C.b) i hr
  exact ⟨hg, fun T => Set.iUnion_congr fun i => h i T⟩

end Published3.Links.CuspRegion
