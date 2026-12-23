/-
Vacua whose ratios are determinants.
-/
import Canon.Lemmas.FurtherProofs.LaszloLoops.FuchsianQuotient
import Canon.Lemmas.FurtherProofs.LaszloTheta.Fermions.Vacuum
import Canon.Lemmas.FurtherProofs.LaszloTheta.Ratio
import Canon.Lemmas.FurtherProofs.ThetaMetric.Basic

/-!
# Vacua of theta functions

The theta functions of different covectors are given by vacua whose values at a gluing of a flat
bundle have the determinants of the changes of the equations for ratios.

## Main results

* `ThetaMetric.exists_thetaVacua`.
-/

noncomputable section

open FlatConnection LaszloLoops LaszloTheta QuantumRep.SUn UpperHalfPlane
open scoped MatrixGroups

namespace ThetaMetric

variable {g N n q r : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {xs : Fin q → ℍ}

/-- **Vacua whose ratios are the determinants** of the theta functions. -/
theorem exists_thetaVacua (hg : 2 ≤ g) (hN : 2 ≤ N) (hh : IsTeichmullerPoint h)
    (hn : IsGoodDegree (mirrorMarking h) N n) (hq : q = r * functionCount (mirrorMarking h) n)
    (hx : ∀ i, (xs i : ℂ) ∉ markedOrbit (mirrorMarking h)) :
    ∃ Ψ : (Fin q → Fin r → ℂ) → Module.Dual ℂ (vacuumModule hN r),
      (∀ lam, Ψ lam ∈ vacuaFibre hN r (mirrorMarking h)) ∧
      ∀ {lam}, IsGoodCovector (mirrorMarking h) n xs lam →
        ∀ {R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} {w : List (RootFactor N)},
          IsGluingOf (mirrorMarking h) R w →
            (sectionEquations (mirrorMarking h) R n xs lam).ker = ⊥ →
              Ψ lam (loopOrbitVector hN r w) ≠ 0 ∧
              ∀ {lam'}, IsGoodCovector (mirrorMarking h) n xs lam' →
                ∀ {B : Module.End ℂ (Fin q → Fin N → ℂ)},
                  B ∘ₗ sectionEquations (mirrorMarking h) R n xs lam =
                    sectionEquations (mirrorMarking h) R n xs lam' →
                      Ψ lam' (loopOrbitVector hN r w) =
                        LinearMap.det B * Ψ lam (loopOrbitVector hN r w) := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨X, _, _, P, _, _, _, hP⟩ := exists_isUniformisation_mirrorMarking hg hh
  have hI := hP.eventually_notMem_markedOrbit
  obtain ⟨Φ, hΦ⟩ := exists_isThetaForm hN r
  by_cases hgood : ∃ lam : Fin q → Fin r → ℂ, IsGoodCovector (mirrorMarking h) n xs lam
  swap
  · exact ⟨0, fun _ => zero_mem _, fun hlam => absurd ⟨_, hlam⟩ hgood⟩
  obtain ⟨lam₀, h₀⟩ := hgood
  obtain ⟨G, hG, hG'⟩ := exists_rightInverse_conditions N
    (hn.surjective_sectionEquations hN1 hq h₀)
  let δ (lam : Fin q → Fin r → ℂ) : ℂ :=
    LinearMap.det (conditions (mirrorMarking h) N n xs lam ∘ₗ G)
  have hδ {lam} (hlam : IsGoodCovector (mirrorMarking h) n xs lam) (lam') :
      ∃ D : Module.End ℂ (Fin q → Fin N → ℂ), (∀ o, series _ n _ o ∈ regularSeries _ 0 →
        D (conditions (mirrorMarking h) N n xs lam o) = conditions _ N n xs lam' o) ∧
          LinearMap.det D * δ lam = δ lam' := by
    obtain ⟨D, hD⟩ := exists_end_conditions N hI hx hlam
      (hn.surjective_sectionEquations hN1 hq hlam) lam'
    refine ⟨D, hD, (LinearMap.det_comp _ _).symm.trans (congrArg _ (LinearMap.ext fun y => ?_))⟩
    exact hD _ (hG' y)
  have hδ0 {lam} (hlam : IsGoodCovector (mirrorMarking h) n xs lam) : δ lam ≠ 0 := fun h0 => by
    obtain ⟨D, -, hD⟩ := hδ hlam lam₀
    rw [h0, mul_zero, show δ lam₀ = 1 from (congrArg _ hG).trans LinearMap.det_id] at hD
    exact one_ne_zero hD.symm
  have hW {lam} (hlam : IsGoodCovector (mirrorMarking h) n xs lam) :=
    hn.isCompl_conditionSpace hN1 hI hq hx hlam
  choose Ψ hΨ hΨΦ using show ∀ lam, ∃ ψ ∈ vacuaFibre hN r (mirrorMarking h),
      IsGoodCovector (mirrorMarking h) n xs lam → ψ = δ lam • Φ (conditionSpace _ n xs lam) from
    fun lam => by
      by_cases hlam : IsGoodCovector (mirrorMarking h) n xs lam
      · exact ⟨_, Submodule.smul_mem _ _ (hΦ.mem_vacuaFibre (hW hlam) fun f c hf hc v hv =>
          smul_mem_conditionSpace hf hc hv), fun _ => rfl⟩
      · exact ⟨0, zero_mem _, fun h => absurd h hlam⟩
  refine ⟨Ψ, hΨ, fun {lam} hlam R w hw hker => ?_⟩
  rw [hΨΦ lam hlam]
  refine ⟨mul_ne_zero (hδ0 hlam) (hΦ.apply_ne_zero hI hw hx (hW hlam) hker),
    fun {lam'} hlam' B hB => ?_⟩
  obtain ⟨D, hD, hDδ⟩ := hδ hlam lam'
  have h1 := hΦ.apply_mul_det hI hw hx (hW hlam) (hW hlam')
    (hn.surjective_sectionEquations hN1 hq hlam') hker hB hD
  rw [hΨΦ lam' hlam', LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  linear_combination δ lam * h1 - Φ (conditionSpace _ n xs lam') (loopOrbitVector hN r w) * hDδ

end ThetaMetric
