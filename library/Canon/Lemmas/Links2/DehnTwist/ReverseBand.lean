/-
Annular bands with reversed circles.
-/
import Canon.Published2.DehnTwist.Band

/-!
# Bands with reversed circles

The circles of an annular band can be run in the opposite direction.  This gives another annular
band with the same points and the same heights.

## Main definitions

* `Published2.Links.reverseBand`: the band with reversed circles.
-/

open scoped Manifold ContDiff
open Published2.DehnTwist Set

noncomputable section

namespace Published2.Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The annulus with its circles reversed. -/
def reverseAnnulus : Diffeomorph ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1))
    (Circle × Icc (0 : ℝ) 1) (Circle × Icc (0 : ℝ) 1) ∞ where
  toEquiv := (Equiv.inv Circle).prodCongr (Equiv.refl _)
  contMDiff_toFun := ((contMDiff_inv (𝓡 1) ∞).comp contMDiff_fst).prodMk contMDiff_snd
  contMDiff_invFun := ((contMDiff_inv (𝓡 1) ∞).comp contMDiff_fst).prodMk contMDiff_snd

variable [IsManifold I ∞ S] [T2Space S]

/-- The band with reversed circles. -/
def reverseBand (b : AnnularBand I S) : AnnularBand I S where
  toFun := b ∘ reverseAnnulus
  isEmbedding := b.isEmbedding.comp reverseAnnulus.toHomeomorph.isEmbedding
  contMDiff := b.contMDiff.comp reverseAnnulus.contMDiff
  bijective_mfderiv p := by
    rw [mfderiv_comp p (b.contMDiff.mdifferentiableAt (by simp))
      (reverseAnnulus.contMDiff.mdifferentiableAt (by simp))]
    exact (b.bijective_mfderiv _).comp
      (reverseAnnulus.mfderivToContinuousLinearEquiv (by simp) p).bijective

/-- The reversed band has the same points. -/
theorem range_reverseBand (b : AnnularBand I S) : range (reverseBand b) = range b :=
  reverseAnnulus.toEquiv.surjective.range_comp b

end Published2.Links
