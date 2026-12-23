/-
Families of sheared almost complex structures of the plane.
-/
import Canon.FloerAnalysis.Continuation
import Canon.Lemmas.HeegaardFloer.ShearedStructure

/-!
# Families of sheared structures

The sheared almost complex structures of the plane with the amounts `f (s, t, x)`, for a smooth
function `f`, form a smooth family over the strip.
-/

open scoped Manifold ContDiff

open HeegaardFloer.ShearedStructure

namespace Published2.ShearedFamily

/-- The structures of the plane sheared by the amounts `f (s, t, x)` are a smooth family of almost
complex structures. -/
theorem isAlmostComplexFamily_shearedJ {f : (ℝ × ℝ) × (Fin 1 → ℂ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    FloerAnalysis.IsAlmostComplexFamily 𝓘(ℝ, Fin 1 → ℂ) (X := Fin 1 → ℂ)
      fun s t => shearedJ fun x => f ((s, t), x) := by
  refine ⟨fun s _ t x v => shearedJ_shearedJ _ x v, ContMDiff.contMDiffOn fun a => ?_⟩
  let L : (ℝ × ℝ) × (Fin 1 → ℂ) → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) := fun q =>
    shearedJ (fun x => f (q.1, x)) q.2
  have hL : ContDiff ℝ ∞ L := by
    unfold L shearedJ
    exact (((hf.smul contDiff_const).sub ((contDiff_const.add (hf.pow 2)).smul
      contDiff_const)).smulRight contDiff_const).add
        ((contDiff_const.sub (hf.smul contDiff_const)).smulRight contDiff_const)
  have h1 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) 𝓘(ℝ, Fin 1 → ℂ) ∞
      (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) => a.2.proj) :=
    (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin 1 → ℂ))).comp contMDiff_snd
  have h2 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) 𝓘(ℝ, Fin 1 → ℂ) ∞
      (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) => L (a.1, a.2.1) a.2.2) :=
    (hL.contMDiff.comp (contMDiff_fst.prodMk_space h1)).clm_apply
      ((contMDiff_snd_tangentBundle_modelSpace (Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)).comp contMDiff_snd)
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨h1.contMDiffAt, ?_⟩
  simp only [trivializationAt_model_space_apply]
  exact h2.contMDiffAt

end Published2.ShearedFamily
