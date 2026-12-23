/-
Immersions in the resolved conifold and its tangent spaces.
-/
import Canon.Lemmas.Geometry.Conifold.ChartForms
import Canon.Lemmas.Geometry.Conifold.Transition

/-!
# Immersions in the resolved conifold

Off its zero section the resolved conifold has dimension six, as the cotangent bundle of the
three-sphere has.

## Main results

* `ConifoldTransition.exists_fderiv_eq`: immersions of a six-dimensional space are onto the tangent
  spaces.
-/

open Filter Real Set
open scoped ContDiff Topology

noncomputable section

namespace ConifoldTransition

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Differentials of maps to the resolved conifold off its zero section factor through the
differential of the transition. -/
theorem fderiv_conifoldInverse_comp {g : Y → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} {p : Y}
    (hg : DifferentiableAt ℝ g p) (hm : ∀ᶠ q in 𝓝 p, g q ∈ resolvedConifold \ zeroSection)
    (v : Y) : fderiv ℝ (fun q => conifoldInverse (g q)) p v ∈
        cotangentSphereTangent (conifoldInverse (g p)) ∧
      fderiv ℝ conifoldMap (conifoldInverse (g p)) (fderiv ℝ (fun q => conifoldInverse (g q)) p v) =
        fderiv ℝ g p v := by
  have h0 := hm.self_of_nhds
  obtain ⟨h1, h2, h3⟩ := conifoldMap_conifoldInverse h0
  have hd : DifferentiableAt ℝ (fun q => conifoldInverse (g q)) p :=
    ((contDiffAt_conifoldInverse fun e => h0.2 ⟨h0.1, e⟩).differentiableAt (by simp)).comp p hg
  refine ⟨fderiv_mem_cotangentSphereTangent hd
    (hm.mono fun q hq => (conifoldMap_conifoldInverse hq).1) v, ?_⟩
  rw [← ContinuousLinearMap.comp_apply,
    ← fderiv_fun_comp p ((contDiffAt_conifoldMap h1 h2).differentiableAt (by simp)) hd]
  exact congrArg (fun L : Y →L[ℝ] _ => L v)
    (EventuallyEq.fderiv_eq (hm.mono fun q hq => (conifoldMap_conifoldInverse hq).2.2))

/-- An immersion of a six-dimensional space in the resolved conifold is onto its tangent spaces. -/
theorem exists_fderiv_eq {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] (hZ : Module.finrank ℝ Z = 6)
    {ψ : Z → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} {z : Z}
    (hψ : DifferentiableAt ℝ ψ z) (hψm : ∀ᶠ q in 𝓝 z, ψ q ∈ resolvedConifold \ zeroSection)
    (hψi : Function.Injective (fderiv ℝ ψ z)) {g : Y → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} {p : Y}
    (hg : DifferentiableAt ℝ g p) (hm : ∀ᶠ q in 𝓝 p, g q ∈ resolvedConifold \ zeroSection)
    (h : ψ z = g p) (v : Y) : ∃ n, fderiv ℝ ψ z n = fderiv ℝ g p v := by
  have h1 := fderiv_conifoldInverse_comp hψ hψm
  obtain ⟨h2, h3⟩ := fderiv_conifoldInverse_comp hg hm v
  rw [← h] at h2 h3
  obtain ⟨n, hn⟩ := exists_eq_of_injective hZ (conifoldMap_conifoldInverse hψm.self_of_nhds).1
    (fun a b hab => hψi (by rw [← (h1 a).2, hab, (h1 b).2])) (fun a => (h1 a).1) h2
  exact ⟨n, by rw [← (h1 n).2, hn, h3]⟩

end ConifoldTransition
