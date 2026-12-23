/-
Kähler forms of a manifold in holomorphic charts.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.CircleBundle
import Canon.Lemmas.FurtherTheory.Faithful.Operator.DensityForm
import Canon.Lemmas.FurtherNotions.HitchinOperator.Christoffel

/-!
# Kähler forms in holomorphic charts

The Kähler form of a manifold, read in a holomorphic chart, is a Kähler form on an open set of the
space of coordinates.

## Main results

* `FurtherNotions.HitchinOperator.isKahlerFormOn_chartForm`.
-/

open Filter FurtherTheory.Faithful Disproofs
open scoped Manifold Topology ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherNotions.HitchinOperator

/-- Alternating forms of degree two as bilinear forms. -/
theorem exists_bilinCLM (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∃ T : (V [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ, ∀ s v w, T s v w = s ![v, w] := by
  refine ⟨ContinuousLinearMap.compL ℝ V (V [⋀^Fin 1]→L[ℝ] ℝ) (V →L[ℝ] ℝ)
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ)
      (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := V) (F := ℝ)
      (n := 1)).toContinuousLinearMap, fun s v w => congrArg s ?_⟩
  ext i
  fin_cases i <;> rfl

variable {m r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] {J : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
  {Ω₀ : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
  {Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
  {c : OpenPartialHomeomorph M (Fin r → ℂ)}

/-- **A Kähler form in a holomorphic chart.** -/
theorem isKahlerFormOn_chartForm (h : IsKahlerForm (𝓡 m) J Ω₀)
    (hΩ : ∀ x v w, Ω x v w = 2 * Real.pi * Ω₀ x v w)
    (hc : IsHolomorphicChart (𝓡 m) (fun x => J x) c) :
    IsKahlerFormOn (chartForm Ω c) c.target := by
  obtain ⟨σ, hσ, hσd, hσ₀⟩ := h.exists_form
  obtain ⟨T, hT⟩ := exists_bilinCLM (Fin r → ℂ)
  let p : (Fin r → ℂ) → (Fin r → ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
    Manifold.pullback 𝓘(ℝ, Fin r → ℂ) (𝓡 m) c.symm σ
  have hp : ∀ z ∈ c.target, ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, Fin r → ℂ) (𝓡 m) ∞ c.symm y :=
    fun z hz => eventually_of_mem (c.open_target.mem_nhds hz) fun y hy =>
      hc.contMDiffOn_symm.contMDiffAt (c.open_target.mem_nhds hy)
  have hps : ∀ z ∈ c.target, ContDiffAt ℝ ∞ p z := fun z hz => contDiffAt_pullback hσ (hp z hz)
  have hBv : ∀ z v w, chartForm Ω c z v w = 2 * Real.pi * Ω₀ (c.symm z)
      (rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 m) c.symm z v) (rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 m) c.symm z w) :=
    fun z v w => hΩ _ _ _
  have hB : chartForm Ω c = ⇑((2 * Real.pi) • T) ∘ p := by
    funext z
    ext v w
    have h1 : T (p z) v w = Ω₀ (c.symm z) (rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 m) c.symm z v)
        (rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 m) c.symm z w) := by
      rw [hT, hσ₀]
      refine (Manifold.pullback_apply c.symm σ z ![v, w]).trans (congrArg (σ (c.symm z)) ?_)
      funext i
      fin_cases i <;> rfl
    rw [hBv, ← h1]
    rfl
  have hinj : ∀ z ∈ c.target, ∀ v, v ≠ 0 → rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 m) c.symm z v ≠ 0 :=
    fun z hz v hv h0 => hv <| by
      have h1 := congrArg (fun L : (Fin r → ℂ) →L[ℝ] Fin r → ℂ => L v)
        (hc.mdifferentiable.comp_symm_deriv hz)
      exact h1.symm.trans ((congrArg (rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c (c.symm z)) h0).trans
        (map_zero _))
  have hskew : ∀ x u v, Ω₀ x u v = -Ω₀ x v u := fun x u v => by
    obtain ⟨b, hb, hb'⟩ := h.exists_bilin x
    rw [hb, hb, hb']
  refine ⟨c.open_target, ?_, fun z hz v w => ?_, fun z hz v w => ?_, fun z hz v hv => ?_,
    fun z hz u v w => ?_⟩
  · rw [hB]
    exact fun z hz => (((2 * Real.pi) • T).contDiff.contDiffAt.comp z (hps z hz)).contDiffWithinAt
  · rw [hBv, hBv, hskew, mul_neg]
  · rw [hBv, hBv, hc.rawDeriv_symm_I_smul hz, hc.rawDeriv_symm_I_smul hz, h.map_J]
  · rw [hBv, hc.rawDeriv_symm_I_smul hz]
    exact mul_pos Real.two_pi_pos (h.pos _ _ (hinj z hz v hv))
  · have hd : DifferentiableAt ℝ p z := (hps z hz).differentiableAt (by simp)
    have h1 : ∀ u v w, fderiv ℝ (chartForm Ω c) z u v w =
        2 * Real.pi * fderiv ℝ p z u ![v, w] := fun u v w => by
      rw [hB, (((2 * Real.pi) • T).hasFDerivAt.comp z hd.hasFDerivAt).fderiv, ← hT]
      rfl
    have h2 : _root_.extDeriv p z = 0 := by
      rw [← Manifold.extDeriv_self]
      refine (Manifold.extDeriv_pullback_apply (hp z hz) (hσ.differentiableWithinAt _)).trans ?_
      rw [hσd]
      exact congrFun (Manifold.pullback_zero c.symm) z
    have h3 : _root_.extDeriv p z ![u, v, w] = 0 := by rw [h2]; rfl
    have h4 : (2 : Fin 3).removeNth ![u, v, w] = ![u, v] := by
      ext i
      fin_cases i <;> rfl
    have h5 : (1 : Fin 3).removeNth ![u, v, w] = ![u, w] := by
      ext i
      fin_cases i <;> rfl
    have h6 : (0 : Fin 3).removeNth ![u, v, w] = ![v, w] := by
      ext i
      fin_cases i <;> rfl
    have h7 : fderiv ℝ p z v ![u, w] = -fderiv ℝ p z v ![w, u] := by
      have h8 := (fderiv ℝ p z v).toAlternatingMap.map_swap ![w, u] (show (0 : Fin 2) ≠ 1 by simp)
      refine (congrArg (fderiv ℝ p z v) ?_).trans h8
      ext i
      fin_cases i <;> rfl
    rw [_root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      Fin.sum_univ_three, h4, h5, h6] at h3
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, h7] at h3
    rw [h1, h1, h1]
    norm_num at h3
    linear_combination (2 * Real.pi) * h3

end FurtherNotions.HitchinOperator

end
