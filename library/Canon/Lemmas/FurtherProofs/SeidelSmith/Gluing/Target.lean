/-
The hypotheses of the compactness theory for two straight subsets.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Setting
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Setting

/-!
# Two submanifolds as a target of strips

Two transverse closed submanifolds of a manifold with a closed embedding in a vector space satisfy
the hypotheses that the compactness theory of strips makes on the target.

## Main results

* `SeidelSmith.IsStraightPair.isStripTarget`
-/

open Set Function HeegaardFloer FloerAnalysis
open FloerAnalysis.TorusChart (coordIm coordRe)
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : X → W}

/-- **The target of strips.**  The second subset lies over the line `s = 0`, the first over
`s = 1`. -/
theorem IsStraightPair.isStripTarget (h : IsStraightPair (d := d) Tα Tβ) (hα : IsClosed Tα)
    (hβ : IsClosed Tβ) (hfin : (Tα ∩ Tβ).Finite) (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ e)
    (hc : Topology.IsClosedEmbedding e)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) e x)) :
    IsStripTarget (E := Fin d → ℂ) Tβ Tα e where
  contMDiff := he
  isClosedEmbedding := hc
  injective_mfderiv := hinj
  isClosed_zero := hβ
  isClosed_one := hα
  finite_inter := inter_comm Tα Tβ ▸ hfin
  straight_zero := fun x hx => by
    obtain ⟨χ, hχ, hxχ, hx0, hT⟩ := exists_centred_chart h.flattened_snd hx
    exact ⟨χ, LinearMap.ker (coordIm d : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℝ)), hxχ, hx0, hχ, hT⟩
  straight_one := fun x hx => by
    obtain ⟨χ, hχ, hxχ, hx0, hT⟩ := exists_centred_chart h.flattened_fst hx
    exact ⟨χ, LinearMap.ker (coordIm d : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℝ)), hxχ, hx0, hχ, hT⟩
  straight_inter := fun x hx => by
    obtain ⟨χ, hχ, hxχ, hx0, hT⟩ := h.exists_chart x ⟨hx.2, hx.1⟩
    refine ⟨χ, LinearMap.ker (coordRe d : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℝ)),
      LinearMap.ker (coordIm d : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℝ)), hxχ, hx0, ?_,
      ⟨hχ, fun z hz => ?_⟩, hχ, fun z hz => ?_⟩
    · refine ⟨Submodule.disjoint_def.2 fun v hre him => funext fun k => Complex.ext
        (TorusChart.coordRe_eq_zero_iff.1 hre k) (TorusChart.coordIm_eq_zero_iff.1 him k),
        codisjoint_iff.2 (eq_top_iff.2 fun v _ => ?_)⟩
      refine Submodule.mem_sup.2 ⟨fun k => (v k).im * Complex.I,
        TorusChart.coordRe_eq_zero_iff.2 fun k => by simp, fun k => (v k).re,
        TorusChart.coordIm_eq_zero_iff.2 fun k => by simp, funext fun k => ?_⟩
      rw [Pi.add_apply, add_comm]
      exact Complex.re_add_im (v k)
    · rw [(hT z hz).2]
      refine Iff.trans ?_ TorusChart.coordRe_eq_zero_iff.symm
      simp [realVectors, Complex.mul_im]
    · exact (hT z hz).1.trans TorusChart.coordIm_eq_zero_iff.symm

end SeidelSmith
