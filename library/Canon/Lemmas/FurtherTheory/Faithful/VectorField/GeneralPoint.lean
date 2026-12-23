/-
Most points of a closed surface are general for two differentials.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Deck

/-!
# General points

On a closed surface with two independent differentials all but countably many points are general.

## Main results

* `FurtherTheory.Faithful.linearIndependent_of_isEigenform`: differentials with different
  eigenvalues are independent.
* `FurtherTheory.Faithful.exists_wronskian_ne_zero`: the Wronskian is not zero.
* `FurtherTheory.Faithful.countable_setOf_not_isGeneral`: most points are general.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {t : SL(2, ℝ)} {η : ℂ} {ω₀ ω₁ : differentials ι}
  {f : ℂ → ℂ} {x : ℂ}

/-- The zeros of a holomorphic function on the half-plane are countable. -/
theorem countable_setOf_eq_zero (hf : AnalyticOnNhd ℂ f upperHalfPlaneSet)
    (hx : x ∈ upperHalfPlaneSet) (h : f x ≠ 0) : {z ∈ upperHalfPlaneSet | f z = 0}.Countable := by
  have h1 := hf.preimage_zero_mem_codiscreteWithin h hx
    ⟨⟨x, hx⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩
  rw [preimage_compl] at h1
  have h2 := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (isDiscrete_of_codiscreteWithin h1)
  exact h2.mono (subset_inter (fun z hz => hz.2) fun z hz => hz.1)

/-- A transformation carries countably many points to given ones. -/
theorem countable_setOf_moebius_mem {B : Set ℂ} (hB : B.Countable) (t : SL(2, ℝ)) :
    {z ∈ upperHalfPlaneSet | moebius t z ∈ B}.Countable :=
  MapsTo.countable_of_injOn (f := moebius t) (fun _ hz => hz.2)
    ((injOn_moebius t).mono fun _ hz => hz.1) hB

/-- The points in one orbit of a countable group are countable. -/
theorem countable_setOf_exists_moebius [Countable Γ] (ι : Γ →* SL(2, ℝ)) (x : ℂ) :
    {z | ∃ γ, moebius (ι γ) x = z}.Countable :=
  countable_range fun γ => moebius (ι γ) x

/-- A differential that is not zero has a value that is not zero in the half-plane. -/
theorem exists_differentials_ne_zero {ω : differentials ι} (h : ω ≠ 0) :
    ∃ z ∈ upperHalfPlaneSet, ω.1 z ≠ 0 := by
  by_contra! hn
  refine h (Subtype.ext (funext fun z => ?_))
  by_cases hz : z ∈ upperHalfPlaneSet
  exacts [hn z hz, ω.2.2.2 z hz]

/-- Differentials with different eigenvalues are independent. -/
theorem linearIndependent_of_isEigenform (h₀ : IsEigenform t 1 ω₀.1) (h₁ : IsEigenform t η ω₁.1)
    (hη : η ≠ 1) (h0 : ω₀ ≠ 0) (h1 : ω₁ ≠ 0) : LinearIndependent ℂ ![ω₀, ω₁] := by
  refine (LinearIndependent.pair_iff' h0).2 fun c hc => ?_
  obtain ⟨x, hx, hωx⟩ := exists_differentials_ne_zero h1
  have h3 : ∀ z, ω₁.1 z = c * ω₀.1 z := fun z => by rw [← hc]; rfl
  have h4 := h₁ x hx
  rw [h3 (moebius t x), mul_assoc, h₀ x hx, one_mul, ← h3 x] at h4
  exact hη (mul_right_cancel₀ hωx (by rw [← h4, one_mul]))

/-- The Wronskian of independent differentials is not zero. -/
theorem exists_wronskian_ne_zero (hω : LinearIndependent ℂ ![ω₀, ω₁]) :
    ∃ z ∈ upperHalfPlaneSet, ω₀.1 z * deriv ω₁.1 z - ω₁.1 z * deriv ω₀.1 z ≠ 0 := by
  by_contra! hW
  have hω₀ : ω₀ ≠ 0 := hω.ne_zero 0
  obtain ⟨x, hx, h0⟩ := exists_differentials_ne_zero hω₀
  have ha₀ : AnalyticOnNhd ℂ ω₀.1 upperHalfPlaneSet := fun z => analyticAt_differentials ω₀
  have ha₁ : AnalyticOnNhd ℂ ω₁.1 upperHalfPlaneSet := fun z => analyticAt_differentials ω₁
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((isOpen_upperHalfPlaneSet.eventually_mem hx).and ((ha₀ x hx).continuousAt.eventually_ne h0))
  obtain ⟨c, hc⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero
    (convex_ball x ε).isPreconnected (f := fun z => ω₁.1 z / ω₀.1 z) (fun z hz =>
      ((ha₁ z (hball z hz).1).differentiableAt.div (ha₀ z (hball z hz).1).differentiableAt
        (hball z hz).2).differentiableWithinAt) fun z hz => by
    have h2 := ((ha₁ z (hball z hz).1).differentiableAt.hasDerivAt.div
      (ha₀ z (hball z hz).1).differentiableAt.hasDerivAt (hball z hz).2).deriv
    exact h2.trans (by rw [mul_comm, hW z (hball z hz).1, zero_div]; rfl)
  have h2 : EqOn (c • ω₀ - ω₁).1 0 upperHalfPlaneSet := by
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z hz => analyticAt_differentials (c • ω₀ - ω₁) hz)
      (convex_halfSpace_im_gt 0).isPreconnected hx ?_
    filter_upwards [Metric.ball_mem_nhds x hε] with z hz
    change c * ω₀.1 z - ω₁.1 z = 0
    rw [← hc z hz, div_mul_cancel₀ _ (hball z hz).2, sub_self]
  refine (LinearIndependent.pair_iff' hω₀).1 hω c (sub_eq_zero.1 ?_)
  by_contra hn
  obtain ⟨z, hz, hz'⟩ := exists_differentials_ne_zero hn
  exact hz' (h2 hz)

/-- Most points are general for two independent differentials. -/
theorem countable_setOf_not_isGeneral (hω : LinearIndependent ℂ ![ω₀, ω₁]) (t : SL(2, ℝ)) :
    {z ∈ upperHalfPlaneSet | ¬IsGeneral t ω₀ ω₁ z}.Countable := by
  obtain ⟨x₀, hx₀, h0⟩ := exists_differentials_ne_zero (ω := ω₀) (hω.ne_zero 0)
  obtain ⟨x₁, hx₁, h1⟩ := exists_differentials_ne_zero (ω := ω₁) (hω.ne_zero 1)
  obtain ⟨x₂, hx₂, h2⟩ := exists_wronskian_ne_zero hω
  have ha₀ : AnalyticOnNhd ℂ ω₀.1 upperHalfPlaneSet := fun z => analyticAt_differentials ω₀
  have ha₁ : AnalyticOnNhd ℂ ω₁.1 upperHalfPlaneSet := fun z => analyticAt_differentials ω₁
  have hW := countable_setOf_eq_zero ((ha₀.mul ha₁.deriv).sub (ha₁.mul ha₀.deriv)) hx₂ h2
  have key : ∀ z ∈ upperHalfPlaneSet, ω₀.1 z * deriv ω₁.1 z - ω₁.1 z * deriv ω₀.1 z ≠ 0 →
      ∃ ω : differentials ι, meromorphicOrderAt ω.1 z = 1 := fun z hz hWz => by
    refine ⟨ω₀.1 z • ω₁ - ω₁.1 z • ω₀, ?_⟩
    rw [(analyticAt_differentials _ hz).meromorphicOrderAt_eq,
      (analyticAt_differentials _ hz).analyticOrderAt_eq_one_of_zero_deriv_ne_zero]
    · rfl
    · change ω₀.1 z * ω₁.1 z - ω₁.1 z * ω₀.1 z = 0
      ring
    · change deriv (fun w => ω₀.1 z * ω₁.1 w - ω₁.1 z * ω₀.1 w) z ≠ 0
      rwa [deriv_fun_sub ((ha₁ z hz).differentiableAt.const_mul _)
        ((ha₀ z hz).differentiableAt.const_mul _), deriv_const_mul_field, deriv_const_mul_field]
  refine (((countable_setOf_eq_zero ha₀ hx₀ h0).union (countable_setOf_eq_zero ha₁ hx₁ h1)).union
    (hW.union (countable_setOf_moebius_mem hW t))).mono fun z hz => ?_
  by_contra hn
  simp only [mem_union, mem_ofPred_eq, not_or, not_and] at hn
  exact hz.2 ⟨hz.1, hn.1.1 hz.1, hn.1.2 hz.1, key z hz.1 (hn.2.1 hz.1),
    key _ (moebius_mem t hz.1) (hn.2.2 hz.1 (moebius_mem t hz.1))⟩

end FurtherTheory.Faithful
