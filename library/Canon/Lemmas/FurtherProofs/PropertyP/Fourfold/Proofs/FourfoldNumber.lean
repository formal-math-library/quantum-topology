/-
Four insertions at copies of the surface of a separating neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Fourfold.MovedLoops
import Canon.Lemmas.FurtherProofs.PropertyP.Fourfold.Proofs.FourCopies
import Canon.Lemmas.FurtherProofs.PropertyP.Fourfold.StraightNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.LetterTubes
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Proofs.CurveNeck

/-!
# The effect of four insertions

Let a neck of genus two separate a twisted space.  If the numbers of the space do not vanish for
some insertions off the neck, then they do not vanish with four more insertions at copies of its
surface.

## Main result

* `FurtherProofs.PropertyP.hasFourfold_number`
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate NNReal
open Set Function Manifold
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)
open FloerAnalysis.Diag.Hyperelliptic

noncomputable section

namespace FurtherProofs.PropertyP

/-- **The effect of four insertions** at copies of the surface of a separating neck of genus two. -/
theorem hasFourfold_number : HasFourfold number := by
  refine hasFourfold_number_of_left_eq_one fun K X k hk hK hK1 hkJ hs hX => ?_
  obtain ⟨up, low, α, n, u, u', r, o, e, f, d, d', p, q, h, hr, hα, he, hn, hu, hf, hN, hp, hpq⟩ :=
    exists_conformalNeck
  obtain ⟨oR⟩ := StableMappingClass.Moduli.exists_orientation_real (Curve 2)
  borelize (circleProductRoots α 0).Cover
  have ht : IsTwist f.toFun pairTwist := hf ▸ RootData.isTwist _ _
  obtain ⟨μ, hμ, h1⟩ := hN.exists_forall_boundedFlow_moved_eq ht
  obtain ⟨μ', hμ', h2⟩ := exists_forall_injective_sign ht
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ ∈ Ioc 0 μ, δ ∈ Ioc 0 μ' :=
    ⟨min μ μ', ⟨lt_min hμ hμ', min_le_left _ _⟩, lt_min hμ hμ', min_le_right _ _⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2
    (frameVolume f.toFun)) →L[ℝ] ↥(twistedLp (twistForm pairTwist) imaginaryForms 2
      (frameVolume f.toFun)), K₀ ∈ symmOps _ := ⟨0, zero_mem_symmOps⟩
  obtain ⟨Φ, hΦ, hΦs, h3⟩ := K.exists_isFourfold_number oR (isOfType 2) h he hn hf hN hK₀ (h2 δ hδ')
    hK
  obtain ⟨κ, hκ, T, a, hκ', hκ0, -, hT, hTκ, ha, hL⟩ := exists_turnedLetters h hα hr hn hu hf hN hp
    hpq hK₀ (h2 δ hδ') hΦ hΦs hK1 hμ
  refine h3 hT (fun σ => (hTκ σ).2.2.1) (fun σ => (hTκ σ).2.2.2) (hTκ 1).2.1 (fun s => ?_) ha hL hk
    hkJ hs hX
  obtain ⟨g, g', hg⟩ := (hTκ 1).2.1 s
  have hA := ((hTκ 1).2.2.1.isNeckSystem.isQuietSystem.isCritical s).1
  have h4 := (h1 δ hδ).2 _ (hκ 1) hκ' hκ0 _ s g g' hg hA
  rw [← (hTκ 1).1] at h4
  exact h4

end FurtherProofs.PropertyP
