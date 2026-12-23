/-
Paths of almost complex structures that are pulled back along diffeomorphisms of symmetric products.
-/
import Canon.Lemmas.FloerAnalysis.CONT.StructureFamily
import Canon.Lemmas.FloerAnalysis.TR.PathFamily
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.SmoothFamily

/-!
# Pulled back paths

Paths of endomorphisms on symmetric products that depend smoothly on a time, read through
diffeomorphisms, are continuous in the time for the `C^∞` topology.

## Main results

* `FurtherProofs.FloerNaturality.coefficients_pullbackPath`: the coefficients of a pulled back
  path in a chart.
* `FurtherProofs.FloerNaturality.continuousOn_pullbackPath`: the continuity.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport FloerAnalysis
  FloerAnalysis.SymFamily

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}

/-- The coefficients in a chart of a pulled back path are the endomorphisms that the map, read in
the chart, carries to the path. -/
theorem coefficients_pullbackPath
    {Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    {x₀ : SymmetricProductSpace S d} {z : Fin d → ℂ}
    (hz : z ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) {s : ℝ} {L : (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
    (hL : ∀ v : Fin d → ℂ, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (Φ ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm) z (L v) =
      J' s (Φ ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm z)) (mfderiv 𝓘(ℝ, Fin d → ℂ)
        𝓘(ℝ, Fin d → ℂ) (Φ ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm) z v)) :
    coefficients (pullbackPath Φ J') x₀ (s, z) = L := by
  have hsymm : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm z :=
    ((contMDiffOn_extChartAt_symm (n := 1) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)).mdifferentiableAt one_ne_zero
  have hcomp : ∀ v : Fin d → ℂ, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (Φ ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm) z v =
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm z)
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm z v) :=
    fun v => DFunLike.congr_fun (mfderiv_comp z (Φ.mdifferentiable (by simp) _) hsymm) v
  have hinv := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, Fin d → ℂ)) hz
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hinv
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := (hcomp (L v)).symm.trans ((hL v).trans (congrArg _ (hcomp v)))
  rw [← intertwines_pullbackPath] at h1
  have h2 := mfderiv_injective Φ _ h1
  exact (congrArg _ h2.symm).trans (DFunLike.congr_fun hinv (L v))

/-- **Paths that depend smoothly on the time**, read through diffeomorphisms, are continuous in the
time. -/
theorem continuousOn_pullbackPath {Φ : ℝ → SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ),
      𝓘(ℝ, Fin d → ℂ)⟯ SymmetricProductSpace S' d}
    {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    (hs : DependsSmoothly (E := Fin d → ℂ) (E' := fun _ => Fin d → ℂ)
      (Y := fun _ : ℝ × ℝ => SymmetricProductSpace S' d) (fun p => Φ p.1) (fun p => J p.1 p.2)
      (univ ×ˢ Icc (0 : ℝ) 1) univ) : ContinuousOn (fun t => pullbackPath (Φ t) (J t)) univ := by
  refine continuousOn_smoothFamily isOpen_univ fun x₀ => ?_
  have ht : (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target = (chartAt (Fin d → ℂ) x₀).target := by simp
  obtain ⟨K, hK, hKJ⟩ := (hs.comp (m := (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm)
    (A₁ := (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) (mapsTo_univ _ _)
    (fun z hz => Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn (chartAt (Fin d → ℂ) x₀).symm
      (contMDiffOn_chart_symm (x := x₀)) (contMDiffOn_chart (x := x₀))
      (show z ∈ (chartAt (Fin d → ℂ) x₀).target from ht ▸ hz))
    fun p _ z _ => (Φ p.1).mdifferentiable (by simp) z).exists_contDiffOn
  have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × (Fin d → ℂ)) => K (q.1, q.2.1) q.2.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) :=
    hK.comp ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd)).contDiffOn fun q hq => ⟨⟨mem_univ _, hq.2.1⟩, hq.2.2⟩
  exact h1.congr fun q hq => coefficients_pullbackPath hq.2.2
    (hKJ (q.1, q.2.1) ⟨mem_univ _, hq.2.1⟩ q.2.2 hq.2.2)

end FurtherProofs.FloerNaturality

end
