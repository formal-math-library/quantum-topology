/-
A Hopf link with small circles beside it.
-/
import Canon.Lemmas.FurtherProofs.SplitCircles.SphereRowTrivial

/-!
# A Hopf link with small circles in split coordinates

An unlink has a meridian disk such that two angles and a height are coordinates off the Hopf link of
this disk, in which the other circles are small circles in a row.

## Main result

* `FurtherProofs.Orbifold.exists_isSplitMap_arcLink`
-/

open scoped Manifold ContDiff
open Set Metric SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold

open SplitCircles

/-- **An unlink of `n + 1` circles with a meridian disk** in split coordinates. -/
theorem exists_isSplitMap_arcLink (n : ℕ) :
    ∃ (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)) (t : ℝ)
      (v : TangentSpace (𝓡 3) (L 0 t)) (D : MeridianDisk L 0 t v)
      (ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ × ℂ) (K : Set ℝ) (r R : ℝ)
      (q : ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (Knot.unlink (n + 1)).toSphere.IsotopicB L ∧ D.arcLink.toTwistedLink.IsHopfMap ψ ∧
        IsRow K r R ∧ (K ∩ Ico 0 (2 * Real.pi)).ncard = n ∧
          IsSplitMap (Manifold.sphereOrientation 3) ψ (discs K r) q := by
  obtain ⟨g, hg⟩ := (isRow_rowCentres n).exists_isRowBump
  exact ⟨rowLink n, 0, rowNormal n, rowMeridianDisk n, rowMap g, rowCentres n, _, _, spherePoint,
    (isotopicB_rowLink n).symm, isHopfMap_rowMap hg, isRow_rowCentres n, ncard_rowCentres n,
    isSplitMap_rowMap hg⟩

end FurtherProofs.Orbifold
