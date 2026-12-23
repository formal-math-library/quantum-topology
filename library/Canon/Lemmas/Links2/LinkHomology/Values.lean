/-
Values of the linking numbers with the components of a link on the homology of its complement.
-/
import Canon.Published2.LinkHomology

/-!
# Linking numbers of homology classes

## Main results

* `Published2.LinkHomology.linkingEquiv_meridian`: a meridian of the `i`-th component has the
  linking number `1` with it and `0` with the other components.
* `Published2.LinkHomology.eq_sum_meridian`: a class is the combination of the meridians whose
  coefficients are its linking numbers.
* `Published2.LinkHomology.exists_isMeridian`: every component has a meridian.
-/

open scoped Manifold
open Metric AlgebraicTopology

namespace Published2.LinkHomology

variable {n : ℕ} (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)

/-- The coordinates of a meridian. -/
theorem linkingEquiv_meridian {i : Fin n} {x : L.complement} {g : FundamentalGroup L.complement x}
    (hg : L.IsMeridian i g) :
    linkingEquiv L (Homology.hurewiczMap x g).toAdd = Pi.single i 1 :=
  (exists_linearEquiv_meridian L).choose_spec i x g hg

/-- Every component of a link has a meridian. -/
theorem exists_isMeridian (i : Fin n) :
    ∃ (x : L.complement) (g : FundamentalGroup L.complement x), L.IsMeridian i g := by
  obtain ⟨T, -, hT, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ
    (Set.subset_univ _)
  exact ⟨_, _, T, hT, Path.refl _, rfl⟩

/-- A class is the combination of the meridians with its linking numbers as coefficients. -/
theorem eq_sum_meridian {x : Fin n → L.complement} {g : ∀ i, FundamentalGroup L.complement (x i)}
    (hg : ∀ i, L.IsMeridian i (g i)) (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of L.complement)) :
    c = ∑ i, linkingEquiv L c i • (Homology.hurewiczMap (x i) (g i)).toAdd := by
  apply (linkingEquiv L).injective
  rw [map_sum]
  funext j
  simp [map_zsmul, linkingEquiv_meridian L (hg _), Finset.sum_apply, Pi.single_apply]

end Published2.LinkHomology
