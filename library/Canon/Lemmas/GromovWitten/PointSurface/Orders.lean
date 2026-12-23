/-
Orders of meromorphic functions on a Riemann surface where they are holomorphic.
-/
import Canon.Lemmas.FurtherProofs.UnitaryBundles.RiemannRoch

/-!
# Orders and values of meromorphic functions

A meromorphic function on a compact Riemann surface has finitely many poles.  Where it is
holomorphic its order is positive exactly at its zeros.  So a power of it removes the poles of
another function at its zeros.

## Main results

* `RiemannSurface.MeromorphicOn.finite_setOf_order_neg`: the poles are finitely many.
* `RiemannSurface.MeromorphicOn.exists_forall_le_order`: the orders are bounded below.
* `RiemannSurface.MeromorphicOn.order_pos_iff`: the zeros where the function is holomorphic.
* `RiemannSurface.MeromorphicOn.exists_order_pow_mul_pos`: a power removes poles at zeros.
-/

open Filter Set StableMappingClass.Moduli
open scoped Manifold Topology

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {F G : X → ℂ} {x : X}

/-- Holomorphic functions that agree off a discrete set are equal. -/
theorem eq_of_eventuallyEq_codiscrete (h : F =ᶠ[codiscrete X] G)
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x) (hG : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G x) : F x = G x := by
  have := (tendsto_chartAt_symm_punctured x).neBot
  have h1 := mem_codiscrete.1 h x
  rw [disjoint_principal_right, compl_compl] at h1
  exact ((hF.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hG.continuousAt).1
    h1).eq_of_nhds

/-- The limit of a function in a chart at a point where it is holomorphic. -/
theorem tendsto_comp_chartAt_symm (h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x) :
    Tendsto (F ∘ (chartAt ℂ x).symm) (𝓝[≠] chartAt ℂ x x) (𝓝 (F x)) :=
  (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp (tendsto_chartAt_symm_punctured x)

variable [RiemannSurface X]

namespace MeromorphicOn

/-- A function has no pole where it is holomorphic. -/
theorem order_nonneg (hF : MeromorphicOn F univ) (h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x) :
    0 ≤ order F x :=
  (tendsto_nhds_iff_meromorphicOrderAt_nonneg (hF x trivial)).1 ⟨_, tendsto_comp_chartAt_symm h⟩

/-- The zeros of a holomorphic function are the points where its order is positive. -/
theorem order_pos_iff (hF : MeromorphicOn F univ) (h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x) :
    0 < order F x ↔ F x = 0 :=
  ⟨apply_eq_zero_of_order_pos h, fun h0 => (tendsto_zero_iff_meromorphicOrderAt_pos
    (hF x trivial)).1 (h0 ▸ tendsto_comp_chartAt_symm h)⟩

variable [CompactSpace X]

/-- The poles of a meromorphic function on a compact Riemann surface are finitely many. -/
theorem finite_setOf_order_neg (hF : MeromorphicOn F univ) : {x | order F x < 0}.Finite := by
  have h (x : X) : ∀ᶠ y in 𝓝 x, y ≠ x → 0 ≤ order F y := by
    have hne := eventually_nhdsWithin_iff.1 (hF x trivial).eventually_analyticAt
    filter_upwards [((chartAt ℂ x).continuousAt (mem_chart_source ℂ x)).eventually hne,
      (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy hys hyx
    rw [order_eq_meromorphicOrderAt F hys]
    exact (hy fun he => hyx <| (chartAt ℂ x).injOn hys (mem_chart_source ℂ x)
      he).meromorphicOrderAt_nonneg
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover _ h
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hxt, hx⟩ := mem_iUnion₂.1 (ht.ge (mem_univ y))
  by_contra hyt
  exact (hx fun h => hyt (h ▸ hxt)).not_gt hy

/-- The orders of a meromorphic function on a compact Riemann surface are bounded below. -/
theorem exists_forall_le_order (hF : MeromorphicOn F univ) :
    ∃ k : ℕ, ∀ x, ((-k : ℤ) : WithTop ℤ) ≤ order F x := by
  have hfin := hF.finite_setOf_order_neg
  refine ⟨∑ x ∈ hfin.toFinset, (-(order F x).untop₀).toNat, fun x => ?_⟩
  cases h : order F x with
  | top => exact le_top
  | coe j =>
    refine WithTop.coe_le_coe.2 ?_
    by_cases hj : j < 0
    · have h2 := Finset.single_le_sum (f := fun x => (-(order F x).untop₀).toNat)
        (fun _ _ => Nat.zero_le _) (hfin.mem_toFinset.2 (h.trans_lt (WithTop.coe_lt_coe.2 hj)))
      simp only [h, WithTop.untop₀_coe] at h2
      omega
    · omega

/-- A power of a function removes the poles of another one at its zeros. -/
theorem exists_order_pow_mul_pos (hF : MeromorphicOn F univ) (hG : MeromorphicOn G univ) :
    ∃ k : ℕ, ∀ x, 0 < order F x → 0 < order (F ^ k * G) x := by
  obtain ⟨k, hk⟩ := hG.exists_forall_le_order
  refine ⟨k + 1, fun x hx => ?_⟩
  have h1 : order (F ^ (k + 1) * G) x = (k + 1 : ℕ) * order F x + order G x :=
    (meromorphicOrderAt_mul ((hF x trivial).pow _) (hG x trivial)).trans
      (congrArg (· + _) (meromorphicOrderAt_pow (hF x trivial)))
  refine h1 ▸ lt_of_lt_of_le ?_ (add_le_add_right (hk x) _)
  cases h : order F x with
  | top => exact WithTop.coe_lt_top 0
  | coe m =>
    have hm : 0 < m := by exact_mod_cast h ▸ hx
    have : 0 < (k + 1 : ℕ) * m + (-k : ℤ) := by push_cast; nlinarith
    exact_mod_cast this

end MeromorphicOn

end RiemannSurface
