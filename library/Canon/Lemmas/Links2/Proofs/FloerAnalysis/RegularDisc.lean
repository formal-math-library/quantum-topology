import Canon.Lemmas.FloerTheory.GenericPaths.SurjectiveRegular
import Canon.Lemmas.FloerAnalysis.TR.DiscIndex
import Canon.Lemmas.FloerAnalysis.TR.Proofs.GenericRegularity
import Canon.Published2.RegularDisk

/-!
# Regular holomorphic discs of a Heegaard diagram

The transversality proofs call a holomorphic disc regular when, in some chart along the disc, the
linearised equation is onto from the sections of class `W^{1,p}` to `L^p`.  The official regular
disks ask this on the sections that decay exponentially with all derivatives.  For the discs of a
pointed Heegaard diagram the two notions agree.

## Main results

* `isRegularDisc_iff_isRegular`: the two notions agree.
-/

open Set Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff ENNReal

namespace Published2.Links.RegularDisc

variable {D : PointedDiagram} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Let `J` be a path of nearly symmetric almost complex structures on the symmetric product of a
pointed Heegaard diagram, and `u` a holomorphic disc of `J` between two generators.  For every
exponent `p` between `2` and infinity the disc is regular in the sense of the proofs exactly when it
is an official regular disk, for the family over the strip that does not depend on the time. -/
theorem isRegularDisc_iff_isRegular (A : AnalyticData D) (hp : 2 < p) (hp' : p ≠ ⊤) (J : A.PathsOf)
    {x y : D.Generator} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : TR.IsDisc A J x y u) :
    TR.IsRegularDisc p J.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u ↔
      RegularDisk.IsRegular (fun s _ => J.1 s) (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u := by
  obtain ⟨hsm, hends⟩ := TR.hasSmoothDiscs A x y J u hu
  constructor
  · intro h
    obtain ⟨r, hr, hm, hl, hs⟩ := Transverse.exists_transverse_stripRep hp hp' J.2.1 hu.1 hu.2 hsm
      hends h fun h => TR.isStripCoeff_const h (EuclideanSpace ℝ (Fin 0)) J
    refine ⟨_, ⟨⟨fun s hs _ => J.2.1.1 s hs, ?_⟩, hu.1, rfl, hu.2⟩, r, hr, hm, hl, hs⟩
    exact J.2.1.2.comp (((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd).contMDiffOn) fun a ha => ⟨ha.1.1, mem_univ _⟩
  · rintro ⟨_, ⟨-, hw, rfl, -⟩, r, hr, hm, hl, hs⟩
    obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ⟩ := GLUA.hasDiscCharts A p J x y u hu
    exact FloerTheory.GenericPaths.isRegularDisc_of_surjOn hp hp' J.2.1 hu.1 hu.2 hsm hends h
      (TR.isStripCoeff_const h (EuclideanSpace ℝ (Fin 0)) J) hξ
      (TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A) J x y u hu Φ Ψ V W ρ R h ξ hξ).1
      hr hm hl hs

end Published2.Links.RegularDisc
