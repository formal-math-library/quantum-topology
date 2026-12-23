/-
Negligible framed discs that cut a surface to a planar domain give a slice disc with group `ℤ`.
-/
import Canon.Lemmas.Knot.AlexanderOne.CompressDisc
import Canon.Lemmas.Knot.AlexanderOne.Reduce

/-!
# Slice discs from negligible framed discs that cut the surface to a planar domain

This file puts together the two halves of compression: the shape of the compressed surface
(`TopManifold.Compression.isSliceDisc_compressed`) and the group of its complement
(`TopManifold.Compression.exists_sliceDisc_pi_one_int_of_tubes`).

## Main results

* `TopManifold.Compression.exists_sliceDisc_pi_one_int_of_planar`
-/

open Set Metric Topology

namespace TopManifold.Compression

/-- **A slice disc with infinite cyclic group.**  Let `F` be a proper surface whose complement is
path connected with infinite cyclic fundamental group, with `g` disjoint tubes such that the
meridians of the core discs are null-homotopic away from `F` and all core discs, and such that
`F` without the bands is planar with `2 g + 1` boundary circles.  Then `F ∩ ∂M` bounds a slice
disc whose complement is path connected with infinite cyclic fundamental group. -/
theorem exists_sliceDisc_pi_one_int_of_planar {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ}
    {F : Set M} (e : Fin g → OpenPartialHomeomorph Coords M) (hF : IsProperSubmanifold 4 2 F)
    (he : ∀ i, IsTube (e i) F) (hd : Pairwise fun i j => Disjoint (e i).target (e j).target)
    (hFc : IsPathConnected Fᶜ)
    (hπ : ∀ y : (Fᶜ : Set M), Nonempty (FundamentalGroup _ y ≃* Multiplicative ℤ))
    (hm : ∀ i, ∃ m : C(Circle,
        ((F ∪ ⋃ j, e j '' (closedBall 0 1 ×ˢ (({0} : Set ℝ) ×ˢ ({0} : Set ℝ))))ᶜ : Set M)),
      (∀ z : Circle, (m z : M) = e i (0, (z : ℂ).re, (z : ℂ).im)) ∧ m.Nullhomotopic)
    (hP : Surface.IsOfType ↥(F \ ⋃ i, e i '' modelBand) 0 (2 * g + 1) 0) :
    ∃ D : Set M, IsSliceDisc D (F ∩ boundary 4 M) ∧ PathConnectedSpace ↥Dᶜ ∧
      ∀ x : ↥Dᶜ, Nonempty (FundamentalGroup ↥Dᶜ x ≃* Multiplicative ℤ) :=
  exists_sliceDisc_pi_one_int_of_tubes e hF he hd hFc hπ hm
    (isSliceDisc_compressed he hd hF (by rwa [Nat.card_fin])).2

end TopManifold.Compression
