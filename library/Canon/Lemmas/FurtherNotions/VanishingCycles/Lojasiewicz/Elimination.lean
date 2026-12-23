/-
Elimination of a direction from holomorphic equations with parameters.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CommonZeros

/-!
# Elimination of a direction

The common zeros of holomorphic functions of `x ∈ E` and of parameters `b ∈ B` are considered near
the origin.  If one of the functions does not vanish identically where `b = 0`, one direction of `E`
can be eliminated: the projection of the common zeros along it is again given by holomorphic
equations, and the points over a point near the origin are near the origin.

## Main results

* `FurtherNotions.VanishingCycles.exists_elimination`
-/

open Set Filter Topology Metric FurtherTheory

noncomputable section

namespace FurtherNotions.VanishingCycles

variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]

/-- **Elimination of a direction.** If one of some holomorphic functions vanishes at the origin but
not on the whole slice where the parameters are zero, the common zeros of these functions near the
origin lie, by a projection along a line, over the common zeros of holomorphic functions on a space
of smaller dimension. -/
theorem exists_elimination {ι : Type} {F : ι → E × B → ℂ} {ρ : ℝ}
    (hF : ∀ i, DifferentiableOn ℂ (F i) (ball 0 ρ)) {i₀ : ι} (h0 : F i₀ 0 = 0) {x₁ : E}
    (hx₁ : (x₁, (0 : B)) ∈ ball (0 : E × B) ρ) (h1 : F i₀ (x₁, 0) ≠ 0) :
    ∃ (K : Submodule ℂ E) (S : E →L[ℂ] K) (W : Set (K × B)) (Φ : (ι →₀ ℂ) → K × B → ℂ),
      Module.finrank ℂ K < Module.finrank ℂ E ∧ IsOpen W ∧ 0 ∈ W ∧
      (∀ c, DifferentiableOn ℂ (Φ c) W) ∧
      (∀ᶠ p : E × B in 𝓝 0, (∀ i, F i p = 0) → ∀ c, Φ c (S p.1, p.2) = 0) ∧
      ∀ r > 0, ∀ᶠ y : K × B in 𝓝 0, (∀ c, Φ c y = 0) →
        ∃ w ∈ ball (0 : ℂ) r, ∀ i, F i (y.1 + w • x₁, y.2) = 0 := by
  have hρ : 0 < ρ := pos_of_mem_ball hx₁
  have hx₁0 : x₁ ≠ 0 := fun h => h1 (by rw [h]; exact h0)
  -- on the line through `x₁` the zero at the origin is isolated
  have hx₁n : 0 < ‖x₁‖ := norm_pos_iff.2 hx₁0
  have hline : ∀ w : ℂ, (w • x₁, (0 : B)) ∈ ball (0 : E × B) ρ ↔ w ∈ ball (0 : ℂ) (ρ / ‖x₁‖) := by
    intro w
    rw [mem_ball_zero_iff, mem_ball_zero_iff, Prod.norm_mk, norm_zero, norm_smul, lt_div_iff₀ hx₁n,
      max_eq_left (by positivity)]
  have hiso : ∀ᶠ w in 𝓝[≠] (0 : ℂ), F i₀ (w • x₁, 0) ≠ 0 := by
    by_contra hcon
    have ha : AnalyticOnNhd ℂ (fun w : ℂ => F i₀ (w • x₁, 0)) (ball 0 (ρ / ‖x₁‖)) :=
      ((hF i₀).comp (f := fun w : ℂ => (w • x₁, (0 : B))) (by fun_prop)
        fun w hw => (hline w).2 hw).analyticOnNhd isOpen_ball
    have h2 := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball _ _).isPreconnected (mem_ball_self (by positivity))
      (by simpa only [not_eventually, not_not] using hcon) ((hline 1).1 (by simpa using hx₁))
    exact h1 (by simpa using h2)
  obtain ⟨R, hR, hRw⟩ := nhds_basis_closedBall.eventually_iff.1
    ((eventually_nhdsWithin_iff.1 hiso).and (ball_mem_nhds (0 : ℂ) (div_pos hρ hx₁n)))
  -- split off the line and eliminate the coordinate along it
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℂ) hx₁0
  let K : Submodule ℂ E := l.ker
  have hK : Module.finrank ℂ K < Module.finrank ℂ E := Submodule.finrank_lt fun h => by
    have h2 : x₁ ∈ K := h ▸ Submodule.mem_top
    simp [K, hl] at h2
  let T : (K × B) × ℂ → E × B := fun p => (K.subtypeL p.1.1 + p.2 • x₁, p.1.2)
  have hT : Differentiable ℂ T := by fun_prop
  have hT0 : ∀ w ∈ closedBall (0 : ℂ) R, T (0, w) ∈ ball (0 : E × B) ρ := fun w hw => by
    simpa [T] using (hline w).2 (hRw hw).2
  have hT1 : ∀ w ∈ closedBall (0 : ℂ) R, w ≠ 0 → F i₀ (T (0, w)) ≠ 0 := fun w hw hw0 => by
    simpa [T] using (hRw hw).1 hw0
  let U : Set ((K × B) × ℂ) := T ⁻¹' ball 0 ρ ∩ {p | p.2 ∈ ball 0 R}
  have hFT : ∀ i, DifferentiableOn ℂ (F i ∘ T) U := fun i =>
    (hF i).comp hT.differentiableOn fun p hp => hp.1
  have hR2 : closedBall (0 : ℂ) (R / 2) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  obtain ⟨W, hW, h0W, d, β, hβ, hβ', -, hprod⟩ := exists_zeros_differentiableOn_prod
    ((isOpen_ball.preimage hT.continuous).inter (isOpen_ball.preimage continuous_snd)) (hFT i₀)
    (y₀ := 0) (half_pos hR) (fun w hw => ⟨hT0 w (ball_subset_closedBall (hR2 hw)), hR2 hw⟩)
    fun w hw => hT1 w (ball_subset_closedBall (hR2 (sphere_subset_closedBall hw)))
      (ne_of_mem_sphere hw (half_pos hR).ne')
  let S : E →L[ℂ] K := ((ContinuousLinearMap.id ℂ E) - l.smulRight x₁).codRestrict K fun x => by
    simp [K, hl]
  have hTS : ∀ p : E × B, T ((S p.1, p.2), l p.1) = p := fun p => by simp [T, S]
  refine ⟨K, S, W, fun c y => ∏ i, Finsupp.linearCombination ℂ (fun j => F j (T (y, β y i))) c,
    hK, hW, h0W, fun c => hprod (fun p => Finsupp.linearCombination ℂ (fun j => F j (T p)) c) ?_,
    ?_, fun r hr => ?_⟩
  · simp only [Finsupp.linearCombination_apply, Finsupp.sum]
    exact DifferentiableOn.fun_sum fun j _ => (hFT j).const_smul (c j)
  · have hS : ∀ᶠ p : E × B in 𝓝 0, (S p.1, p.2) ∈ W :=
      ((by fun_prop : Continuous fun p : E × B => (S p.1, p.2)).tendsto' 0 0
        (by simp)).eventually_mem (hW.mem_nhds h0W)
    have hl0 : ∀ᶠ p : E × B in 𝓝 0, l p.1 ∈ closedBall (0 : ℂ) (R / 2) :=
      ((l.continuous.comp continuous_fst).tendsto' (0 : E × B) 0 (by simp)).eventually_mem
        (closedBall_mem_nhds 0 (half_pos hR))
    filter_upwards [hS, hl0] with p hpW hpl hp c
    obtain ⟨i, hi⟩ := hβ' _ hpW _ hpl (by rw [Function.comp_apply, hTS, hp])
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [hi, hTS, Finsupp.linearCombination_apply]
    exact Finset.sum_eq_zero fun j _ => by simp [hp]
  · have hC : IsCompact (closedBall (0 : ℂ) R \ ball 0 r) := (isCompact_closedBall 0 R).diff
      isOpen_ball
    have hne : ∀ᶠ y : K × B in 𝓝 0, ∀ w ∈ closedBall (0 : ℂ) R \ ball 0 r, F i₀ (T (y, w)) ≠ 0 :=
      hC.eventually_forall_of_forall_eventually fun w hw => by
        have h2 : ContinuousAt (F i₀ ∘ T) (0, w) := ContinuousAt.comp
          ((hF i₀).differentiableAt (isOpen_ball.mem_nhds (hT0 w hw.1))).continuousAt
          hT.continuous.continuousAt
        exact h2.eventually_ne (hT1 w hw.1 fun h => hw.2 (h ▸ mem_ball_self hr))
    filter_upwards [hne, hW.mem_nhds h0W] with y hy hyW hc
    obtain ⟨i, hi⟩ := exists_forall_eq_zero_of_prod hc
    refine ⟨β y i, ?_, hi⟩
    by_contra hcon
    exact hy _ ⟨ball_subset_closedBall (hβ y hyW i).2.1.2, hcon⟩ (hi i₀)

end FurtherNotions.VanishingCycles
