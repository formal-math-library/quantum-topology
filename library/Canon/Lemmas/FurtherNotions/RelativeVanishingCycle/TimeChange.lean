import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Changes of time

A curve that follows one flow follows another one, with the same directions, in another time.

## Main results

* `FurtherNotions.VanishingCycle.exists_timeChange`: changes of time.
* `FurtherNotions.VanishingCycle.monotoneOn_norm_sq_mul_exp`: a curve whose speed is at most a multiple
  of its distance from a point approaches the point at most exponentially.
-/

open Function Set Filter Topology
open scoped InnerProductSpace

namespace FurtherNotions.VanishingCycle

/-- **Change of time.**  A function with a positive derivative on an interval has an increasing
inverse, which is differentiable. -/
theorem exists_timeChange {T T' : ℝ → ℝ} {D D' : Set ℝ} (hD : Convex ℝ D)
    (hT : ∀ s ∈ D, HasDerivWithinAt T (T' s) D s) (hpos : ∀ s ∈ D, 0 < T' s) (hD' : T '' D = D') :
    ∃ σ : ℝ → ℝ, MonotoneOn σ D' ∧ (∀ s ∈ D, σ (T s) = s) ∧
      ∀ τ ∈ D', σ τ ∈ D ∧ T (σ τ) = τ ∧ HasDerivWithinAt σ (T' (σ τ))⁻¹ D' τ := by
  subst hD'
  have hc : ContinuousOn T D := fun s hs => (hT s hs).continuousWithinAt
  have hmono : StrictMonoOn T D := strictMonoOn_of_hasDerivWithinAt_pos hD hc
    (fun s hs => (hT s (interior_subset hs)).mono interior_subset)
    fun s hs => hpos s (interior_subset hs)
  have hinv : ∀ s ∈ D, invFunOn T D (T s) = s := hmono.injOn.leftInvOn_invFunOn
  have h1 : OrdConnected D := hD.ordConnected
  have h2 : OrdConnected (T '' D) := (hD.isPreconnected.image T hc).ordConnected
  have hcσ : ContinuousOn (invFunOn T D) (T '' D) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (hmono.orderIso T D).symm.continuous).congr fun x => ?_
    obtain ⟨y, rfl⟩ := (hmono.orderIso T D).surjective x
    rw [comp_apply, OrderIso.symm_apply_apply]
    exact (hinv y y.2).symm
  refine ⟨invFunOn T D, ?_, hinv, fun τ hτ => ⟨invFunOn_mem hτ, invFunOn_eq hτ, ?_⟩⟩
  · rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩ hrs
    rwa [hinv r hr, hinv s hs, ← hmono.le_iff_le hr hs]
  have h3 := hT _ (invFunOn_mem hτ)
  have h4 := (hpos _ (invFunOn_mem hτ)).ne'
  exact HasFDerivWithinAt.of_local_left_inverse
    (f' := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h4))
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hcσ τ hτ)
      (eventually_of_mem self_mem_nhdsWithin fun x hx => invFunOn_mem hx)) h3 hτ
    (eventually_of_mem self_mem_nhdsWithin fun x hx => invFunOn_eq hx)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A curve whose speed is at most `g'` times its distance from a point approaches the point at most
exponentially in `g`. -/
theorem monotoneOn_norm_sq_mul_exp {x V : ℝ → E} {g g' : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (k : E) (hx : ∀ s ∈ D, HasDerivWithinAt x (V s) D s)
    (hg : ∀ s ∈ D, HasDerivWithinAt g (g' s) D s) (hV : ∀ s ∈ D, ‖V s‖ ≤ g' s * ‖x s - k‖) :
    MonotoneOn (fun s => ‖x s - k‖ ^ 2 * Real.exp (2 * g s)) D := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have h1 := fun s hs => (((hx s hs).sub_const k).norm_sq).mul ((hg s hs).const_mul 2).exp
  refine monotoneOn_of_hasDerivWithinAt_nonneg hD (fun s hs => (h1 s hs).continuousWithinAt)
    (fun s hs => (h1 s (interior_subset hs)).mono interior_subset) fun s hs => ?_
  have h2 := hV s (interior_subset hs)
  have h3 : -(‖x s - k‖ * ‖V s‖) ≤ inner ℝ (x s - k) (V s) :=
    (abs_le.1 (abs_real_inner_le_norm _ _)).1
  have h4 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (x s - k))
  have h5 : 0 ≤ 2 * Real.exp (2 * g s) * (inner ℝ (x s - k) (V s) + g' s * ‖x s - k‖ ^ 2) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

end FurtherNotions.VanishingCycle
