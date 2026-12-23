/-
Boundary values of the forms made of relative positions.
-/
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.RelativePosition

/-!
# Boundary values of forms made of relative positions

The forms of `RelativePosition` near a point of the second part of the boundary satisfy the boundary
conditions of a propagator, since the maps that define them are locally zero there.

## Main results

* `FurtherProofs.vanishesOnParts_pullback`: pull-backs by a map that is locally zero at the pairs
  concerned.
* `FurtherProofs.vanishesOnParts_pullback_relativePosition`: the forms made of relative positions.
-/

open Set Filter Function BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs

variable {n : ℕ} {P : PolarisedManifold n}

/-- **Pull-backs by locally constant maps satisfy the boundary conditions.** -/
theorem vanishesOnParts_pullback {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Φ : P.M × P.M → V} {q : ℕ} (ξ : V → V [⋀^Fin (q + 1)]→L[ℝ] ℝ)
    (hA : ∀ z ∈ P.aPart, ∀ y, P.incl z ≠ y → ∀ᶠ w in 𝓝 (P.incl z, y), Φ w = 0)
    (hB : ∀ z ∈ P.bPart, ∀ x, x ≠ P.incl z → ∀ᶠ w in 𝓝 (x, P.incl z), Φ w = 0) :
    VanishesOnParts P univ
      (Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, V) Φ ξ) := by
  have h0 : ∀ w₀ : P.M × P.M, (∀ᶠ w in 𝓝 w₀, Φ w = 0) →
      Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, V) Φ ξ w₀ = 0 := by
    intro w₀ hw
    have h1 : mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, V) Φ w₀ = 0 :=
      (Filter.EventuallyEq.mfderiv_eq (f := fun _ => (0 : V)) hw).trans mfderiv_const
    refine ContinuousAlternatingMap.ext fun v => ?_
    refine (ξ (Φ w₀)).map_coord_zero 0 ?_
    show mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, V) Φ w₀ (v 0) = 0
    rw [h1]
    rfl
  refine ⟨fun z hz y hy _ => ContinuousAlternatingMap.ext fun v => ?_,
    fun z hz x hx _ => ContinuousAlternatingMap.ext fun v => ?_⟩
  · exact DFunLike.congr_fun (h0 _ (hA z hz y hy)) _
  · exact DFunLike.congr_fun (h0 _ (hB z hz x hx)) _

/-- A function supported at positive heights, of the relative position, vanishes near the pairs of
distinct points with the first on the wall. -/
theorem eventually_comp_relativePosition_eq_zero' {k : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hk : HasCompactSupport k) (hk₁ : tsupport k ⊆ {w | 0 < w 0})
    {z : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z.1 ≠ z.2) (hu : z.1 0 = 0) : ∀ᶠ w in 𝓝 z, k (relativePosition w.1 w.2) = 0 := by
  by_cases hv : z.2 0 = 0
  · exact eventually_comp_relativePosition_eq_zero hk
      (image_eq_zero_of_notMem_tsupport fun h => lt_irrefl (0 : ℝ) (hk₁ h)) hz hv
  · have h0 : relativePosition z.1 z.2 ∉ tsupport k := fun h => by
      have := hk₁ h
      simp [relativePosition, hu, horizontalLift_apply_zero] at this
    exact ((contDiffAt_relativePosition hv).continuousAt.eventually
      ((isClosed_tsupport k).isOpen_compl.mem_nhds h0)).mono fun w hw =>
        image_eq_zero_of_notMem_tsupport hw

/-- A map on pairs near a boundary point, made of functions `κ i` which vanish near the pairs of
distinct points with the second on the wall. -/
theorem vanishesOnParts_pullback_mul {s : P.N} {c R R' : ℝ}
    {a : P.M → EuclideanSpace ℝ (Fin (n + 1))} (ha : IsCentredChart P (P.incl s) c R a)
    (hR : R' < R) (hA : ∀ z ∈ P.aPart, R ≤ ‖a (P.incl z)‖) {ι : Type*} [Fintype ι]
    {f κ : ι → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ∀ i z, f i z ≠ 0 → ‖z.1‖ ≤ R' ∧ ‖z.2‖ ≤ R')
    (hκ : ∀ i z, z.1 ≠ z.2 → z.2 0 = 0 → ∀ᶠ w in 𝓝 z, κ i w = 0) {q : ℕ}
    (ξ : (ι → ℝ) → (ι → ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ) :
    VanishesOnParts P univ (Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, ι → ℝ)
      (fun x i => f i (a x.1, a x.2) * κ i (a x.1, a x.2)) ξ) := by
  have hac := ha.contMDiff.continuous
  have hfar : ∀ w₀ : P.M × P.M, ¬ (‖a w₀.1‖ < R ∧ ‖a w₀.2‖ < R) →
      ∀ᶠ w in 𝓝 w₀, (fun i => f i (a w.1, a w.2) * κ i (a w.1, a w.2)) = 0 := fun w₀ h =>
    (eventually_forall_eq_zero hac hR hf h).mono fun w hw =>
      funext fun i => mul_eq_zero_of_left (hw i) _
  refine vanishesOnParts_pullback ξ (fun z hz y _ => hfar _ fun h => (hA z hz).not_gt h.1)
    fun z _ x hx => ?_
  by_cases h : ‖a x‖ < R ∧ ‖a (P.incl z)‖ < R
  · obtain ⟨h1, e1⟩ := ha.eq_chart x h.1
    obtain ⟨h2, e2⟩ := ha.eq_chart _ h.2
    have hne : a x ≠ a (P.incl z) := fun e => by
      rw [e1, e2] at e
      exact hx ((extChartAt _ _).injOn h1 h2
        (sub_left_injective (smul_right_injective _ ha.pos.ne' e)))
    have haa : Continuous fun w : P.M × P.M => (a w.1, a w.2) :=
      (hac.comp continuous_fst).prodMk (hac.comp continuous_snd)
    have := eventually_all.2 fun i =>
      (haa.tendsto (x, P.incl z)).eventually (hκ i _ hne (ha.apply_incl_zero h.2))
    exact this.mono fun w hw => funext fun i => mul_eq_zero_of_right _ (hw i)
  · exact hfar _ h

/-- **Forms made of relative positions satisfy the boundary conditions.** -/
theorem vanishesOnParts_pullback_relativePosition {s : P.N} {c R R' : ℝ}
    {a : P.M → EuclideanSpace ℝ (Fin (n + 1))} (ha : IsCentredChart P (P.incl s) c R a)
    (hR : R' < R) (hA : ∀ z ∈ P.aPart, R ≤ ‖a (P.incl z)‖) {ι : Type*} [Fintype ι]
    {f : ι → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ∀ i z, f i z ≠ 0 → ‖z.1‖ ≤ R' ∧ ‖z.2‖ ≤ R')
    {k : ι → EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hk : ∀ i, HasCompactSupport (k i))
    (hk₁ : ∀ i, tsupport (k i) ⊆ {w | 0 < w 0}) {q : ℕ}
    (ξ : (ι → ℝ) → (ι → ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ) :
    VanishesOnParts P univ (Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, ι → ℝ)
      (fun x i => f i (a x.1, a x.2) * k i (relativePosition (a x.1) (a x.2))) ξ) ∧
    VanishesOnParts P univ (Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, ι → ℝ)
      (fun x i => f i (a x.1, a x.2) * k i (relativePosition (a x.2) (a x.1))) ξ) := by
  refine ⟨vanishesOnParts_pullback_mul ha hR hA hf
      (κ := fun i z => k i (relativePosition z.1 z.2)) (fun i z hz hv => ?_) ξ,
    vanishesOnParts_pullback_mul ha hR hA hf
      (κ := fun i z => k i (relativePosition z.2 z.1)) (fun i z hz hv => ?_) ξ⟩
  · exact eventually_comp_relativePosition_eq_zero (hk i)
      (image_eq_zero_of_notMem_tsupport fun h => lt_irrefl (0 : ℝ) (hk₁ i h)) hz hv
  · exact (continuous_swap.tendsto z).eventually
      (eventually_comp_relativePosition_eq_zero' (z := z.swap) (hk i) (hk₁ i) hz.symm hv)

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
