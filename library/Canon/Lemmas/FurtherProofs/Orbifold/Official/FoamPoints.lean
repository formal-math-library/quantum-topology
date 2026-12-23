/-
The tetrahedral points of the orbifold of a foam.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamAxes
import Canon.Lemmas.FurtherProofs.Orbifold.Official.StrataPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Vertices

/-!
# The tetrahedral points of a foam

At the points of the orbifold of a foam which are not tetrahedral the order of the local group
divides four, and no stratum is a point.

## Main results

* `FoamBifolds.hasOrderAt_four`: the local groups at the other points.
* `FoamBifolds.not_isClopenOnStrata`: the strata at the other points.
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.Orbifold.OrbifoldSpace

namespace FoamBifolds

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {r₀ r₁ : ℝ} {ρ : ℝ → ℝ}
  {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace (foamSharpSet F ρ)}

/-- The numbers of even sign changes of some of four axes. -/
private theorem ncard_signGroup_dvd {T : Finset (Fin 4)} (hT : T.card ≠ 4) :
    (signGroup T).ncard ∣ 4 := by
  have h1 : signGroup T = (Finset.univ.filter fun s : Fin 4 → ℤˣ =>
      (∀ k ∉ T, s k = 1) ∧ ∏ k, s k = 1 : Finset _) := by
    ext s
    simp [signGroup]
  rw [h1, ncard_coe_finset]
  clear h1
  revert T
  decide

/-- **The local groups** off the tetrahedral points. -/
theorem hasOrderAt_four (hρ : IsBallPath F r₀ r₁ ρ) {y : Over A}
    (hy : ∀ q ∈ F.tetrahedralPoints, toCylinder q ≠ proj y) :
    HasOrderAt 𝓘(ℝ, Coord 4) (X := Bifold A) 4 y :=
  (hasOrderAt y).of_dvd (ncard_signGroup_dvd fun h =>
    let ⟨q, h1, h2⟩ := exists_toCylinder_eq_of_card_eq_four hρ y.coord_mem h
    hy q h1 h2)

/-- **The strata** off the tetrahedral points are not points. -/
theorem not_isClopenOnStrata (hρ : IsBallPath F r₀ r₁ ρ) {x : Bifold A}
    (hx : ∀ q ∈ F.tetrahedralPoints, toCylinder q ≠ x) : ¬IsClopenOnStrata 𝓘(ℝ, Coord 4) {x} :=
  BifoldAtlas.not_isClopenOnStrata_singleton fun y hy h =>
    let ⟨q, h1, h2⟩ := exists_toCylinder_eq_of_card_eq_four hρ y.coord_mem h
    hx q h1 (h2.trans hy)

end FoamBifolds
