/-
Limits of operators with conditions which are only known on the kernels.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Border
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Limits of conditions on kernels

Let the operators `D a` tend to an operator `D₀` which is onto and has a kernel of finite dimension.
Conditions on the kernels of the `D a` which tend to a condition on the kernel of `D₀` have
extensions which tend to any extension of the latter in norm.

## Main result

* `FurtherProofs.PropertyP.exists_tendsto_extension`.
-/

open Filter Topology

namespace FurtherProofs.PropertyP

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace E] [CompleteSpace F]

/-- On a space of finite dimension pointwise limits of linear maps are limits. -/
theorem tendsto_of_forall_apply {α K : Type*} {𝓕 : Filter α} [NormedAddCommGroup K]
    [NormedSpace ℝ K] [FiniteDimensional ℝ K] {T : α → K →L[ℝ] V} {T₀ : K →L[ℝ] V}
    (h : ∀ v, Tendsto (fun a => T a v) 𝓕 (𝓝 (T₀ v))) : Tendsto T 𝓕 (𝓝 T₀) := by
  let e : (K →L[ℝ] V) ≃L[ℝ] Fin (Module.finrank ℝ K) → V :=
    ((ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm).arrowCongr
      (1 : V ≃L[ℝ] V)).trans (ContinuousLinearEquiv.piRing _)
  rw [e.toHomeomorph.isInducing.tendsto_nhds_iff]
  exact tendsto_pi_nhds.2 fun i => h _

/-- **Conditions on kernels which converge** have extensions which converge in norm. -/
theorem exists_tendsto_extension {α : Type*} {𝓕 : Filter α} {D : α → E →L[ℝ] F} {D₀ : E →L[ℝ] F}
    {l : α → E →L[ℝ] V} {l₀ : E →L[ℝ] V} (hD : Tendsto D 𝓕 (𝓝 D₀))
    (hD₀ : Function.Surjective D₀) [FiniteDimensional ℝ D₀.ker]
    (h : ∀ (x : α → E) (x₀ : E), Tendsto x 𝓕 (𝓝 x₀) → (∀ᶠ a in 𝓕, D a (x a) = 0) →
      Tendsto (fun a => l a (x a)) 𝓕 (𝓝 (l₀ x₀))) :
    ∃ l' : α → E →L[ℝ] V, (∀ᶠ a in 𝓕, ∀ x, D a x = 0 → l' a x = l a x) ∧ Tendsto l' 𝓕 (𝓝 l₀) := by
  obtain ⟨f, hf⟩ := Submodule.ClosedComplemented.of_finiteDimensional (𝕜 := ℝ) D₀.ker
  have := FiniteDimensional.complete ℝ D₀.ker
  have hinv : (D₀.prod f).IsInvertible := by
    have hinj : Function.Injective (D₀.prod f) := (injective_iff_map_eq_zero _).2 fun x hx => by
      have h1 : D₀ x = 0 := congrArg Prod.fst hx
      exact congrArg Subtype.val ((hf ⟨x, h1⟩).symm.trans (congrArg Prod.snd hx))
    have hsurj : Function.Surjective (D₀.prod f) := fun y => by
      obtain ⟨x, hx⟩ := hD₀ y.1
      refine ⟨x + (y.2 - f x : D₀.ker), Prod.ext ?_ ?_⟩
      · exact (map_add D₀ _ _).trans ((congrArg₂ (· + ·) hx (y.2 - f x).2).trans (add_zero _))
      · refine (map_add f _ _).trans ?_
        rw [hf, add_sub_cancel]
    exact ⟨.ofBijective _ (LinearMap.ker_eq_bot.2 hinj) (LinearMap.range_eq_top.2 hsurj), rfl⟩
  have hlim : Tendsto (fun a => (D a).prod f) 𝓕 (𝓝 (D₀.prod f)) := by
    have h1 : Continuous fun L : E →L[ℝ] F => L.prod f := by
      have h2 : ∀ L : E →L[ℝ] F, L.prod f = .inl ℝ F D₀.ker ∘L L + .inr ℝ F D₀.ker ∘L f :=
        fun L => ContinuousLinearMap.ext fun x => by simp
      simp only [h2]
      fun_prop
    exact (h1.tendsto D₀).comp hD
  have hlim' : Tendsto (fun a => ((D a).prod f).inverse) 𝓕 (𝓝 (D₀.prod f).inverse) := by
    obtain ⟨B, hB⟩ := hinv
    rw [← hB] at hlim ⊢
    exact ((contDiffAt_map_inverse (n := 0) B).continuousAt.tendsto).comp hlim
  set R : α → D₀.ker →L[ℝ] E := fun a => ((D a).prod f).inverse ∘L .inr ℝ F D₀.ker
  have hR : ∀ v : D₀.ker, Tendsto (fun a => R a v) 𝓕 (𝓝 v) := fun v => by
    have h1 : (D₀.prod f).inverse (0, v) = v := by
      refine hinv.injective ?_
      rw [hinv.self_apply_inverse]
      exact (Prod.ext (show D₀ v = 0 from v.2) (hf v)).symm
    have h2 := ((ContinuousLinearMap.apply ℝ E ((0, v) : F × D₀.ker)).continuous.tendsto _).comp
      hlim'
    rwa [ContinuousLinearMap.apply_apply, h1] at h2
  have hevent : ∀ᶠ a in 𝓕, ((D a).prod f).IsInvertible := hlim.eventually hinv.eventually_nhds
  refine ⟨fun a => l₀ + (l a ∘L R a - l₀ ∘L R a) ∘L f, ?_, ?_⟩
  · filter_upwards [hevent] with a ha x hx
    have h1 : R a (f x) = x := ha.injective ((ha.self_apply_inverse _).trans (Prod.ext hx.symm rfl))
    simp [h1]
  · have h1 : Tendsto (fun a => l a ∘L R a - l₀ ∘L R a) 𝓕 (𝓝 0) :=
      tendsto_of_forall_apply fun v => by
        have h2 : ∀ᶠ a in 𝓕, D a (R a v) = 0 := by
          filter_upwards [hevent] with a ha
          exact congrArg Prod.fst (ha.self_apply_inverse (0, v))
        simpa using (h (fun a => R a v) v (hR v) h2).sub ((l₀.continuous.tendsto v).comp (hR v))
    have h2 : Continuous fun T : D₀.ker →L[ℝ] V => l₀ + T ∘L f := by fun_prop
    exact ((h2.tendsto 0).comp h1).trans_eq (by simp)

end FurtherProofs.PropertyP
