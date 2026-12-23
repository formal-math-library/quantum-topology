/-
The index of an operator on a punctured surface as the index of a linear map.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.DomainIndex
import Canon.Lemmas.FloerApplications.Taubes.Surface.Ends

/-!
# The index on a punctured surface

The functions on a punctured surface that decay exponentially at the positive ends, and grow less
than every exponential at the negative ones, form a vector space.  The operators of Cauchy–Riemann
type are linear on it, and a framing gives the index of the linear map.

## Main definition

* `FarFloer.Taubes.surfaceSpace v σ`: the space.

## Main result

* `FarFloer.Taubes.hasSurfaceIndex_iff`: the index.
-/

universe u

open Asymptotics Complex EmbeddedContact Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}

variable (v σ) in
/-- The space of functions on which the operators act. -/
def surfaceSpace : Submodule ℝ (v.Domain → ℂ) where
  carrier := surfaceFields v σ
  zero_mem' := ⟨fun _ _ => rfl, contMDiffOn_const, fun _ _ =>
    ⟨fun _ => ⟨1, one_pos, isBigO_zero _ _⟩, fun _ _ _ => isBigO_zero _ _⟩⟩
  add_mem' := fun {f g} hf hg => by
    refine ⟨fun p hp => ?_, hf.2.1.add hg.2.1, fun p hp => ⟨fun hσ => ?_, fun hσ ε hε => ?_⟩⟩
    · rw [Pi.add_apply, hf.1 p hp, hg.1 p hp, add_zero]
    · obtain ⟨δ, hδ, h1⟩ := (hf.2.2 p hp).1 hσ
      obtain ⟨δ', hδ', h2⟩ := (hg.2.2 p hp).1 hσ
      have h3 := (tendsto_re_endCoordinate p (σ p)).eventually_ge_atTop 0
      have h4 {d : ℝ} (hd : min δ δ' ≤ d) :
          (fun z => Real.exp (-d * (endCoordinate v p (σ p) z).re)) =O[𝓝[≠] p]
            fun z => Real.exp (-min δ δ' * (endCoordinate v p (σ p) z).re) := by
        refine .of_bound 1 (h3.mono fun z hz => ?_)
        rw [hσ, Units.val_one, Int.cast_one, one_mul] at hz
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
          one_mul, Real.exp_le_exp, hσ]
        exact mul_le_mul_of_nonneg_right (neg_le_neg hd) hz
      exact ⟨_, lt_min hδ hδ', (h1.trans (h4 (min_le_left _ _))).add
        (h2.trans (h4 (min_le_right _ _)))⟩
    · exact ((hf.2.2 p hp).2 hσ ε hε).add ((hg.2.2 p hp).2 hσ ε hε)
  smul_mem' := fun c f hf => by
    refine ⟨fun p hp => ?_, (c • ContinuousLinearMap.id ℝ ℂ).contMDiff.comp_contMDiffOn hf.2.1,
      fun p hp => ⟨fun hσ => ?_, fun hσ ε hε => ?_⟩⟩
    · rw [Pi.smul_apply, hf.1 p hp, smul_zero]
    · obtain ⟨δ, hδ, h1⟩ := (hf.2.2 p hp).1 hσ
      exact ⟨δ, hδ, h1.const_smul_left c⟩
    · exact ((hf.2.2 p hp).2 hσ ε hε).const_smul_left c

/-- The operator is linear on functions that are smooth off the punctures. -/
theorem isLinearMap_surfaceOperator [T1Space v.Domain] {W : Submodule ℝ (v.Domain → ℂ)}
    (hW : ∀ f ∈ W, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior) :
    IsLinearMap ℝ fun f : W => surfaceOperator v X T f := by
  have h (f : W) (z : v.Domain) (hz : z ∈ v.interior) :=
    mdifferentiableAt_of_contMDiffOn (hW f f.2) hz
  exact ⟨fun f g => surfaceOperator_add (h f) (h g), fun c f => surfaceOperator_smul (h f) c⟩

/-- **The index on a punctured surface** is the index of a linear map. -/
theorem hasSurfaceIndex_iff [T1Space v.Domain] {n : ℤ} :
    HasSurfaceIndex v σ X T n ↔ HasIndexOn (surfaceSpace v σ) (surfaceOperator v X T) n := by
  refine exists_isFraming_iff (isLinearMap_surfaceOperator (W := surfaceSpace v σ)
    fun _ hf => hf.2.1) ?_ fun f hf h => funext fun z => ?_
  · rintro _ ⟨z, -, w, rfl⟩
    exact ⟨fun f g => map_add w (f.1 z) (g.1 z), fun c f => map_smul w c (f.1 z)⟩
  · by_cases hz : z ∈ v.punctures
    · exact hf.1 z hz
    · exact Complex.ext (h _ ⟨z, hz, reCLM, rfl⟩) (h _ ⟨z, hz, imCLM, rfl⟩)

end FarFloer.Taubes
