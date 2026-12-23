/-
The two hooks of a knot complex next to the genus.
-/
import Canon.Lemmas.FloerApplications.Cosmetic.Proofs.OuterHooks
import Canon.Lemmas.FloerAnalysis.SURG.LevelRank
import Canon.Lemmas.KnotFloer.HatCone.OuterHook
import Canon.Lemmas.KnotFloer.SurgeryFormula.HookConstant

/-!
# The hooks next to the genus

The column of a full knot complex has on each level the hat knot homology of that level.  The last
levels with homology are those of the genus and its opposite, where the ranks agree.  Two
consecutive hooks at the end together have at least twice this rank, and the outer one is a line.

## Main results

* `FurtherTheorems.ZeroSurgery.levelRank_knotColumn`: the levels of the column.
* `FurtherTheorems.ZeroSurgery.two_mul_levelRank_le`: the ranks of the two hooks.
-/

noncomputable section

open FloerAnalysis HeegaardFloer KnotFloer KnotFloer.SurgeryFormula Module
open scoped Manifold
open Metric (sphere)

namespace FurtherTheorems.ZeroSurgery

variable {G : Type} {C : KnotComplex G}

/-- **The levels of the column** of a knot complex are the points of the line `i = 0`. -/
theorem levelRank_knotColumn (a : ℤ) :
    Grid.levelRank (knotColumn C) a =
      regionRank (infinityDifferential C.differential) C.alexander
        {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = a} :=
  have := C.finite_generator
  (Surgery.levelRank_eq_finrank _ a).trans (Surgery.finrank_levelPiece_columnComplex _ _ a)

/-- **The two hooks next to the genus** each have at least twice the rank of the top level of the
hat homology of the knot, less one. -/
theorem two_mul_levelRank_le {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hC : GridConcordance.IsHatKnotComplex K (knotColumn C)) (hcol : HasSphereColumn C)
    (hflip : HasFlipEquivalence C) {H : GridConcordance.FilteredComplex}
    (hH : GridConcordance.IsHatKnotComplex K H) :
    2 * Grid.levelRank H (Knot.genus K) ≤ finrank (ZMod 2) (differentialHomology
        (constantPart (hookDifferential ((Knot.genus K : ℤ) - 1) C))) + 1 ∧
      2 * Grid.levelRank H (Knot.genus K) ≤ finrank (ZMod 2) (differentialHomology
        (constantPart (hookDifferential (1 - (Knot.genus K : ℤ)) C))) + 1 := by
  have := C.finite_generator
  have hpt := (FarFloer.Cosmetic.regionRank_point_genus hC).1
  have hline : ∀ s : ℤ, |s| = Knot.genus K →
      regionRank (infinityDifferential C.differential) C.alexander
        {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} = 1 := fun s hs =>
    (HatCone.regionRank_hook_eq_finrank s).trans
      (HatCone.finrank_hatSpace_eq_one_of_point_eq_zero hcol hflip hpt hs.ge)
  have htop := two_mul_regionRank_top_le C.infinityDifferential_sq (infinityDifferential_le C)
    (infinityDifferential_translate C) hpt
  have hbot := two_mul_regionRank_bottom_le C.infinityDifferential_sq (infinityDifferential_le C)
    (infinityDifferential_translate C) hpt
  rw [hline (Knot.genus K) (by simp), ← levelRank_knotColumn] at htop
  rw [hline (-(Knot.genus K : ℤ)) (by simp), ← levelRank_knotColumn,
    Grid.levelRank_neg_of_isHatKnotComplex hC] at hbot
  rw [finrank_constantPart_hookDifferential, finrank_constantPart_hookDifferential,
    Grid.levelRank_eq_of_equivalent (hH.equivalent hC)]
  exact ⟨htop, hbot⟩

end FurtherTheorems.ZeroSurgery

end
