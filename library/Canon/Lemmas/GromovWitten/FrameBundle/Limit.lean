/-
Limits of linear maps up to a finite group.
-/
import Canon.Lemmas.GromovWitten.FrameBundle.Basic
import Mathlib.GroupTheory.CosetCover

/-!
# Limits up to a finite group

Linear maps to a representation of a finite group converge up to the group when their values at
every vector do so: a vector space is not a finite union of proper subspaces.

## Main results

* `GromovWitten.exists_tendsto_comp`.
-/

open Set Topology Filter

noncomputable section

namespace GromovWitten

variable {W Γ Z : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [Group Γ] [Finite Γ]
  (ρ : Γ →* (W ≃L[ℂ] W)) (g : Ultrafilter Z)

/-- Points converge up to a finite group when one element of the group moves them to convergent
ones. -/
theorem exists_tendsto_rho {f : Z → W} {a : W}
    (h : ∀ N ∈ 𝓝 a, ∀ᶠ z in g, ∃ γ, ρ γ (f z) ∈ N) : ∃ γ, Tendsto (fun z => ρ γ (f z)) g (𝓝 a) := by
  by_contra! h'
  have h1 : ∀ γ, ∃ N ∈ 𝓝 a, ∀ᶠ z in g, ρ γ (f z) ∉ N := fun γ => by
    obtain ⟨N, hN, hN'⟩ := not_forall₂.1 (mt tendsto_iff_forall_eventually_mem.2 (h' γ))
    exact ⟨N, hN, Ultrafilter.eventually_not.2 hN'⟩
  choose N hN hN' using h1
  obtain ⟨z, ⟨γ, hz⟩, hz'⟩ := ((h _ (iInter_mem.2 hN)).and (eventually_all.2 hN')).exists
  exact hz' γ (mem_iInter.1 hz γ)

/-- **Linear maps converge up to a finite group** when their values do so. -/
theorem exists_tendsto_comp {v : ℕ} {F : Z → (Fin v → ℂ) →L[ℂ] W} {F₀ : (Fin v → ℂ) →L[ℂ] W}
    (h : ∀ y, ∀ N ∈ 𝓝 (F₀ y), ∀ᶠ z in g, ∃ γ, ρ γ (F z y) ∈ N) :
    ∃ γ, Tendsto (fun z => (ρ γ : W →L[ℂ] W).comp (F z)) g (𝓝 F₀) := by
  let S : Γ → Submodule ℂ (Fin v → ℂ) := fun γ =>
    { carrier := {y | Tendsto (fun z => ρ γ (F z y)) g (𝓝 (F₀ y))}
      add_mem' := fun {y y'} h h' => by
        simpa using Tendsto.add h h'
      zero_mem' := by simp
      smul_mem' := fun c y h => by
        simpa using Tendsto.const_smul h c }
  obtain ⟨γ, hγ⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := S) (eq_univ_of_forall fun y =>
    mem_iUnion.2 (exists_tendsto_rho ρ g (h y)))
  refine ⟨γ, ?_⟩
  have hy : ∀ y, Tendsto (fun z => ρ γ (F z y)) g (𝓝 (F₀ y)) := fun y =>
    (hγ ▸ Submodule.mem_top : y ∈ S γ)
  let e : ((Fin v → ℂ) →L[ℂ] W) ≃L[ℂ] (Fin v → W) := ContinuousLinearEquiv.piRing (Fin v)
  have h1 : Tendsto (fun z => e ((ρ γ : W →L[ℂ] W).comp (F z))) g (𝓝 (e F₀)) :=
    tendsto_pi_nhds.2 fun i => hy (Pi.single i 1)
  simpa only [Function.comp_def, e.symm_apply_apply] using
    (e.symm.continuous.tendsto (e F₀)).comp h1

end GromovWitten
