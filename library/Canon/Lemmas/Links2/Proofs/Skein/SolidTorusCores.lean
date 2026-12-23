/-
The framed parallel copies of the core of the solid torus in the two parts of the library.
-/
import Canon.Lemmas.Links2.Proofs.Skein.LensCores
import Canon.Published2.SolidTorusCores

/-!
# The framed parallel copies of the core of the solid torus

In the proofs the `k` parallel copies of the core of the solid torus `S¹ × ℂ` with framing `n` are
curves with a vector field along them, `Canon.SolidTorus.framedParallelCores n k`.  In the published
library they are unions of bands in `(S¹ × ℝ) × ℝ`, `Published2.SolidTorusCores.parallelCores n k`.
The real and the imaginary part of the complex coordinate identify the two solid tori, and carry the
former framed link to the latter, up to isotopy.

## Main results

* `Published2.Links.SolidTorusCores.linkClass_map_framedParallelCores`
-/

open Real
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SolidTorusCores

open GluingEpimorphism _root_.Skein

/-- The longitudes of the ribbon around the core of the solid torus, in real coordinates. -/
theorem tangentMap_coreRibbon (n : ℤ) (i : ℕ) (t : ℝ) :
    tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) solidTorusDiffeomorph
      (tangentMap 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Canon.SolidTorus.coreRibbon n i)
        ⟨(t, 0), ((0, 1) : ℝ × ℝ)⟩) =
      Canon.bandLongitude _ (fun p => LensCores.sweep n 1 (-(π / 2)) p) i t := by
  have hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      fun p => LensCores.sweep n 1 (-(π / 2)) p := (LensCores.isBandFamily_sweep n one_pos _).1 0
  have hs : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => (p.1, i + p.2)) (t, 0)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
    (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_add _)).hasMFDerivAt
  rw [← tangentMap_comp_at _ (solidTorusDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      ((Canon.SolidTorus.contMDiff_coreRibbon n i).mdifferentiableAt (by simp)),
    show solidTorusDiffeomorph ∘ Canon.SolidTorus.coreRibbon n i =
      (fun p => LensCores.sweep n 1 (-(π / 2)) p) ∘ fun p => (p.1, i + p.2) from
        funext fun p => LensCores.solidTorusDiffeomorph_coreRibbon n i p,
    tangentMap_comp_at _ (hb.mdifferentiableAt (by simp)) hs.mdifferentiableAt]
  simp only [tangentMap, hs.mfderiv]
  exact congrArg (fun c => Canon.bandLongitude _ (fun p => LensCores.sweep n 1 (-(π / 2)) p) c t)
    (add_zero (i : ℝ))

/-- **The framed parallel copies of the core of the solid torus.**  The `k` copies with framing `n`
of the proofs, read in the coordinates `(S¹ × ℝ) × ℝ` and thickened along their vector fields, are
isotopic to the published ones. -/
theorem linkClass_map_framedParallelCores (n : ℤ) (k : ℕ) :
    OtherBridge.linkClass ((Canon.SolidTorus.framedParallelCores n k).map
      solidTorusDiffeomorph.contMDiff solidTorusDiffeomorph.injective fun x =>
        (solidTorusDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).injective) =
      Quotient.mk (FramedLink.isotopySetoid _ _) (SolidTorusCores.parallelCores n k) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  refine (LensCores.linkClass_eq_cable_sweep (ρ := k + 2) (j := fun _ : Fin 1 => id)
    (n := fun _ => n) (δ := k + 1) (r := 1 / 2) (fun _ => contMDiff_id)
    (fun r hr u => LensCores.isBandFamily_sweep n hr.1 u) ⟨hk, by linarith⟩
    ⟨by norm_num, by linarith⟩ (-(π / 2)) 0 (fun _ => k) _
    (Equiv.uniqueSigma fun _ : Fin 1 => Fin k).symm (fun i => ((i : ℕ) : ℝ))
    (fun i i' _ hi => Fin.ext (by exact_mod_cast hi)) (fun i => ?_)
    fun i t => tangentMap_coreRibbon n i t).trans ?_
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast i.2.trans (Nat.lt_succ_self k)
  · rw [LensCores.sweep_turning]
    rfl

end Published2.Links.SolidTorusCores
