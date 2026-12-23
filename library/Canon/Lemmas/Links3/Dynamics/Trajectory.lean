/-
Trajectories of a vector field: gluing, and the rate of change of a function.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Trajectories of a vector field

Two trajectories, the second of which starts where the first ends, make up a trajectory.  A function
that the field increases takes a value once at most along a trajectory.
-/

open Filter Set
open scoped Manifold Topology

namespace Published3.Dynamics

section Glue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {v : ∀ x : M, TangentSpace I x}

/-- Two parts of a trajectory make up a trajectory. -/
theorem isMIntegralCurveOn_glue {γ₁ γ₂ : ℝ → M} {s : Set ℝ} {c : ℝ}
    (h1 : IsMIntegralCurveOn γ₁ v (s ∩ Iic c)) (h2 : IsMIntegralCurveOn γ₂ v (s ∩ Ici c))
    (h : γ₁ c = γ₂ c) : IsMIntegralCurveOn (fun t => if t ≤ c then γ₁ t else γ₂ t) v s := by
  set γ : ℝ → M := fun t => if t ≤ c then γ₁ t else γ₂ t
  have e1 : EqOn γ γ₁ (s ∩ Iic c) := fun t ht => if_pos ht.2
  have e2 : EqOn γ γ₂ (s ∩ Ici c) := fun t ht => by
    rcases (mem_Ici.1 ht.2).eq_or_lt with rfl | ht
    · simpa [γ] using h
    · exact if_neg (not_le.2 ht)
  intro t hs
  have k1 : t ≤ c → HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ (s ∩ Iic c) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t))) := fun ht => by
    have := (h1 t ⟨hs, ht⟩).congr_of_eventuallyEq (e1.eventuallyEq_of_mem self_mem_nhdsWithin)
      (e1 ⟨hs, ht⟩)
    rwa [← e1 ⟨hs, ht⟩] at this
  have k2 : c ≤ t → HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ (s ∩ Ici c) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t))) := fun ht => by
    have := (h2 t ⟨hs, ht⟩).congr_of_eventuallyEq (e2.eventuallyEq_of_mem self_mem_nhdsWithin)
      (e2 ⟨hs, ht⟩)
    rwa [← e2 ⟨hs, ht⟩] at this
  rcases lt_trichotomy t c with ht | rfl | ht
  · exact (k1 ht.le).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin s (Iic_mem_nhds ht))
  · have := (k1 le_rfl).union (k2 le_rfl)
    rwa [← inter_union_distrib_left, Iic_union_Ici, inter_univ] at this
  · exact (k2 ht.le).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin s (Ici_mem_nhds ht))

end Glue

section Rate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {v : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ} {γ : ℝ → M} {s : Set ℝ}
  {t : ℝ}

/-- The rate of change of a differentiable function along a part of a trajectory. -/
theorem hasDerivWithinAt_comp_trajectory (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (γ t))
    (hγ : IsMIntegralCurveOn γ v s) (ht : t ∈ s) : HasDerivWithinAt (fun t => f (γ t))
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (γ t) (v (γ t))) s t := by
  have h2 := hf.hasMFDerivAt.comp_hasMFDerivWithinAt t (hγ t ht)
  rw [hasMFDerivWithinAt_iff_hasFDerivWithinAt] at h2
  set d : ℝ := (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (γ t) (v (γ t))) with hd
  have h3 : HasFDerivWithinAt (f ∘ γ) ((1 : ℝ →L[ℝ] ℝ).smulRight d) s t := by
    refine h2.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
    show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (γ t) ((1 : ℝ) • v (γ t)) = (1 : ℝ) • d
    rw [one_smul, one_smul]
  exact hasDerivWithinAt_iff_hasFDerivWithinAt.2 h3

/-- The rate of change of a differentiable function along a trajectory. -/
theorem hasDerivAt_comp_trajectory (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (γ t))
    (hγ : IsMIntegralCurveAt γ v t) : HasDerivAt (fun t => f (γ t))
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (γ t) (v (γ t))) t := by
  obtain ⟨s, hs, h⟩ := isMIntegralCurveAt_iff.1 hγ
  exact (hasDerivWithinAt_comp_trajectory hf h (mem_of_mem_nhds hs)).hasDerivAt hs

/-- A function that the field increases takes different values at different times. -/
theorem eq_of_increasing {U : Set M} (hf : ∀ x ∈ U, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)
    (hv : ∀ x ∈ U, (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x (v x)) {a b : ℝ} (hab : a ≤ b)
    (hγ : IsMIntegralCurveOn γ v (Icc a b)) (hU : ∀ t ∈ Icc a b, γ t ∈ U)
    (h : f (γ a) = f (γ b)) : a = b := by
  have h1 : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => f (γ t))
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (γ t) (v (γ t))) (Icc a b) t := fun t ht =>
    hasDerivWithinAt_comp_trajectory (hf _ (hU t ht)) hγ ht
  have h2 : StrictMonoOn (fun t => f (γ t)) (Icc a b) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) (fun t ht => (h1 t ht).continuousWithinAt)
      (fun t ht => (h1 t (interior_subset ht)).mono interior_subset)
      fun t ht => hv _ (hU t (interior_subset ht))
  exact h2.injOn (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) h

end Rate

end Published3.Dynamics
