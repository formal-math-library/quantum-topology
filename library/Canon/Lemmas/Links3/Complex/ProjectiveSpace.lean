/-
Holomorphic families of lines and the complex manifold structure of projective space.
-/
import Canon.AlgebraicGeometry.Variety.ComplexTopology
import Canon.Lemmas.Links3.Complex.HolomorphicLine

/-!
# Holomorphic maps into projective space

## Main results

* `Published3.HolomorphicLine.isHolomorphicLine_iff`: in `ℂ ^ (N + 1)` the holomorphic families of
  lines are the holomorphic maps into the projective space of dimension `N`.
-/

open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization

noncomputable section

namespace Published3.HolomorphicLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

open Projectivization

attribute [local instance] euclideanTopology

variable {N : ℕ}

/-- The line through a vector whose `i`-th coordinate is not zero, in the `i`-th affine chart. -/
theorem affineOpenChart_symm_div {v : Fin (N + 1) → ℂ} {i : Fin (N + 1)} (hi : v i ≠ 0)
    (hv : v ≠ 0) : (affineOpenChart N i).symm (fun j => v (i.succAbove j) / v i) = mk ℂ v hv := by
  refine (mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨(v i)⁻¹, ?_⟩
  refine (Fin.insertNth_eq_iff.2 ⟨?_, funext fun j => ?_⟩).symm
  · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hi]
  · simp only [Fin.removeNth, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- **Holomorphic families of lines are holomorphic maps into projective space.** -/
theorem isHolomorphicLine_iff (L : X → ℙ ℂ (Fin (N + 1) → ℂ)) :
    IsHolomorphicLine E L ↔ ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin N → ℂ) ω L := by
  have hm : ∀ i, affineOpenChart N i ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin N → ℂ) ω
    (ℙ ℂ (Fin (N + 1) → ℂ)) := fun i => IsManifold.subset_maximalAtlas ⟨i, rfl⟩
  refine ⟨fun h x => ?_, fun h x => ?_⟩
  · obtain ⟨v, hv, h⟩ := h x
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (ComplexForm.ne_zero_of_submodule_eq h.self_of_nhds)
    have h₁ : ∀ j, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (fun y => v y j) x := fun j =>
      (contDiff_apply ℂ ℂ j).contMDiff.contMDiffAt.comp x hv
    have h₂ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Fin N → ℂ) ω
        (fun y j => v y (i.succAbove j) / v y i) x := by
      refine contMDiffAt_pi_space.2 fun j => ?_
      exact (contDiffAt_fst.div contDiffAt_snd hi : ContDiffAt ℂ ω (fun p : ℂ × ℂ => p.1 / p.2)
        (v x (i.succAbove j), v x i)).contMDiffAt.comp x ((h₁ _).prodMk_space (h₁ i))
    refine ((contMDiffOn_symm_of_mem_maximalAtlas (hm i)).contMDiffAt
      (Filter.univ_mem) |>.comp x h₂).congr_of_eventuallyEq ?_
    filter_upwards [h, (h₁ i).continuousAt.eventually_ne hi] with y hy hy'
    exact (eq_mk_of_submodule_eq hy).trans (affineOpenChart_symm_div hy' _).symm
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (L x).rep_nonzero
    have hs : (affineOpenChart N i).source ∈ nhds (L x) :=
      (affineOpenChart N i).open_source.mem_nhds hi
    have h₁ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Fin N → ℂ) ω (fun y => affineOpenChart N i (L y)) x :=
      ((contMDiffOn_of_mem_maximalAtlas (hm i)).contMDiffAt hs).comp x (h x)
    refine ⟨fun y => i.insertNth (α := fun _ => ℂ) 1 (affineOpenChart N i (L y)), ?_, ?_⟩
    · refine contMDiffAt_pi_space.2 fun a => ?_
      rcases Fin.eq_self_or_eq_succAbove i a with rfl | ⟨j, rfl⟩
      · simpa only [Fin.insertNth_apply_same] using contMDiffAt_const
      · simpa only [Fin.insertNth_apply_succAbove] using contMDiffAt_pi_space.1 h₁ j
    · filter_upwards [(h x).continuousAt.eventually_mem hs] with y hy
      conv_lhs => rw [← (affineOpenChart N i).left_inv hy]
      exact submodule_mk _ _

end Published3.HolomorphicLine

end
