/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Ray
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Pieces of closed curves

A smooth curve whose points are points of a closed curve without double points, and which runs the
same way, is a piece of the closed curve up to an increasing change of the parameter.

## Main results

* `FurtherTheorems.TangleCobordism.exists_strictMonoOn_of_image_subset`
-/

open Set Function Filter Topology
open scoped ContDiff

namespace FurtherTheorems.TangleCobordism

/-- A smooth curve with its points on a closed curve without double points, run through the same
way, is a piece of the closed curve up to an increasing change of the parameter. -/
theorem exists_strictMonoOn_of_image_subset {γ γ' : ℝ → EuclideanSpace ℝ (Fin 3)} {a b T : ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hγ' : ContDiff ℝ ∞ γ') (hT : 0 < T) (hp : Periodic γ' T)
    (hi : ∀ s t, γ' s = γ' t → ∃ k : ℤ, s - t = k * T) (hd : ∀ t, deriv γ t ≠ 0)
    (hd' : ∀ t, deriv γ' t ≠ 0) (hab : a ≤ b) (hsub : γ '' Icc a b ⊆ range γ')
    (hdir : ∀ t ∈ Ioo a b, ∀ s, γ' s = γ t → SameRay ℝ (deriv γ t) (deriv γ' s)) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ StrictMonoOn ψ (Icc a b) ∧ ∀ t ∈ Icc a b, γ' (ψ t) = γ t := by
  set G : AddCircle T → EuclideanSpace ℝ (Fin 3) := hp.lift
  have hGc : Continuous G := hγ'.continuous.quotient_liftOn' _
  have hGi : Injective G := fun u v => by
    induction u using QuotientAddGroup.induction_on with
    | H u =>
    induction v using QuotientAddGroup.induction_on with
    | H v =>
      intro h
      obtain ⟨k, hk⟩ := hi u v h
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨k, by rw [hk, zsmul_eq_mul]⟩
  have := Fact.mk hT
  have hemb := (hGc.isClosedEmbedding hGi).isEmbedding
  have hmem : ∀ t, ∃ u, G u = γ (projIcc a b hab t) := fun t => by
    obtain ⟨w, hw⟩ := hsub ⟨_, (projIcc a b hab t).2, rfl⟩
    exact ⟨(w : AddCircle T), hw⟩
  choose f hf using hmem
  have hfc : Continuous f := hemb.continuous_iff.2 (by
    rw [show G ∘ f = fun t => γ (projIcc a b hab t) from funext hf]
    exact hγ.continuous.comp (continuous_subtype_val.comp continuous_projIcc))
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (f 0)
  obtain ⟨ψ, ⟨-, hψ⟩, -⟩ := (AddCircle.isCoveringMap_coe T).existsUnique_continuousMap_lifts
    ⟨f, hfc⟩ 0 c hc
  have hu : ∀ t ∈ Icc a b, γ' (ψ t) = γ t := fun t ht => by
    have h1 := hf t
    rw [show f t = ((ψ t : ℝ) : AddCircle T) from (congrFun hψ t).symm, projIcc_of_mem hab ht] at h1
    exact h1
  refine ⟨ψ, ψ.continuous, strictMonoOn_of_deriv_pos (convex_Icc a b) ψ.continuous.continuousOn
    fun t ht => ?_, hu⟩
  rw [interior_Icc] at ht
  set v := deriv γ' (ψ t)
  have hγt : HasDerivAt γ (deriv γ t) t := (hγ.differentiable (by simp) t).hasDerivAt
  have hγψ : HasStrictDerivAt γ' v (ψ t) := hγ'.contDiffAt.hasStrictDerivAt (by simp)
  have h1 : HasStrictDerivAt (fun s => inner ℝ v (γ' s)) (inner ℝ v v) (ψ t) :=
    (innerSL ℝ v).hasStrictFDerivAt.comp_hasStrictDerivAt (ψ t) hγψ
  have hv : inner ℝ v v ≠ 0 := inner_self_ne_zero.2 (hd' _)
  have h2 : ∀ᶠ s in 𝓝 t, γ' (ψ s) = γ s := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hu s (Ioo_subset_Icc_self hs)
  have h3 : ψ =ᶠ[𝓝 t] fun s => h1.localInverse _ _ _ hv (inner ℝ v (γ s)) := by
    filter_upwards [h2, ψ.continuous.continuousAt.eventually (h1.eventually_left_inverse hv)]
      with s hs hs'
    rw [← hs, hs']
  have h4 : HasDerivAt ψ (deriv ψ t) t := by
    have h5 := h1.to_localInverse hv
    rw [h2.self_of_nhds] at h5
    exact ((h5.hasDerivAt.comp t ((innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t
      hγt)).congr_of_eventuallyEq h3).differentiableAt.hasDerivAt
  have h6 : deriv γ t = deriv ψ t • v :=
    hγt.unique ((hγψ.hasDerivAt.scomp t h4).congr_of_eventuallyEq (h2.mono fun s hs => hs.symm))
  have h7 := hdir t ht (ψ t) h2.self_of_nhds
  rw [h6, sameRay_smul_left_iff] at h7
  exact (h7.resolve_right (hd' _)).lt_of_ne fun h => hd t (by rw [h6, ← h, zero_smul])

end FurtherTheorems.TangleCobordism
