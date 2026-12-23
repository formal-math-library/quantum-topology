/-
Balls that move by translations are carried along by a family of diffeomorphisms.
-/
import Canon.Lemmas.Manifold.GermExtension

/-!
# Motions of balls

Finitely many balls of one radius move by translations in an open set without meeting.  There is a
family of diffeomorphisms supported in the open set that carries the balls along.

## Main results

* `FurtherNotions.KirbySteps.exists_isSupportedFamily_balls`
-/

open Set Function Metric Manifold
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KirbySteps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Balls carried along by diffeomorphisms**: balls of radius `ρ` round the points `γ i s` that
stay disjoint and inside the open set `O` are carried along by a family supported in `O`. -/
theorem exists_isSupportedFamily_balls {ι : Type*} [Finite ι] {O : Set E} (hO : IsOpen O)
    {γ : ι → ℝ → E} (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) {ρ : ℝ}
    (hmem : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, closedBall (γ i s) ρ ⊆ O)
    (hsep : ∀ i j, i ≠ j → ∀ s ∈ Icc (0 : ℝ) 1, 2 * ρ < dist (γ i s) (γ j s)) :
    ∃ (Θ : ℝ → E → E) (τ : ℝ → ℝ), IsSupportedFamily O Θ ∧ ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧ τ 1 = 1 ∧
      (∀ t, τ t ∈ Icc (0 : ℝ) 1) ∧
      ∀ i, ∀ x ∈ closedBall (γ i 0) ρ, ∀ t, Θ t x = x + (γ i (τ t) - γ i 0) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- larger balls that are disjoint at the time `0`
  obtain ⟨ρ', hρ', hdisj⟩ : ∃ ρ' > ρ, ∀ i j, i ≠ j → 2 * ρ' < dist (γ i 0) (γ j 0) := by
    have h0 : ∀ᶠ r in nhdsWithin ρ (Ioi ρ), ρ < r := self_mem_nhdsWithin
    have h1 : ∀ᶠ r in nhdsWithin ρ (Ioi ρ), ∀ i j, i ≠ j → 2 * r < dist (γ i 0) (γ j 0) :=
      Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => by
        by_cases hij : i = j
        · exact Filter.Eventually.of_forall fun r hne => absurd hij hne
        · have h : ρ < dist (γ i 0) (γ j 0) / 2 := by linarith [hsep i j hij 0 h00]
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with r hr _
          rw [mem_Iio] at hr
          linarith
    exact (h0.and h1).exists
  let disp : ℝ → E → E := fun s x => ∑ i, if x ∈ ball (γ i 0) ρ' then γ i s - γ i 0 else 0
  have hdisp : ∀ i, ∀ x ∈ ball (γ i 0) ρ', ∀ s, disp s x = γ i s - γ i 0 := fun i x hx s => by
    simp only [disp]
    rw [Finset.sum_eq_single i, if_pos hx]
    · intro j _ hj
      rw [if_neg]
      intro hxj
      have h1 := hdisj j i hj
      have h2 := dist_triangle_left (γ j 0) (γ i 0) x
      rw [mem_ball] at hx hxj
      linarith
    · simp
  let W : Set E := ⋃ i, ball (γ i 0) ρ'
  let K : Set E := ⋃ i, closedBall (γ i 0) ρ
  have hKW : K ⊆ W := iUnion_mono fun i => closedBall_subset_ball hρ'
  have hKi : ∀ i, closedBall (γ i 0) ρ ⊆ ball (γ i 0) ρ' := fun i => closedBall_subset_ball hρ'
  have hf : ContDiffOn ℝ ∞ (uncurry fun s x => x + disp s x) (univ ×ˢ W) := by
    rintro ⟨s, x⟩ ⟨-, hx⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    refine ContDiffAt.contDiffWithinAt ?_
    have hg : ContDiff ℝ ∞ fun q : ℝ × E => q.2 + (γ i q.1 - γ i 0) :=
      contDiff_snd.add (((hγ i).comp contDiff_fst).sub contDiff_const)
    refine hg.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ball.preimage continuous_snd).mem_nhds hi] with q hq
    show q.2 + disp q.1 q.2 = _
    rw [hdisp i q.2 hq]
  have hmove : ∀ i s, ∀ x ∈ closedBall (γ i 0) ρ,
      x + disp s x ∈ closedBall (γ i s) ρ := fun i s x hx => by
    rw [hdisp i x (hKi i hx), mem_closedBall, dist_eq_norm, show x + (γ i s - γ i 0) - γ i s =
      x - γ i 0 by abel, ← dist_eq_norm]
    exact hx
  obtain ⟨Θ, τ, hΘ, -, hτ, hτ0, hτ1, hτm, hgerm⟩ := exists_supportedFamily_extending
    (isCompact_iUnion fun i => isCompact_closedBall (γ i 0) ρ)
    (isOpen_iUnion fun i => isOpen_ball) hKW hf
    (fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      simp [hdisp i x hi])
    hO (V := ∅) isOpen_empty (fun _ _ h => h.1.elim)
    (fun s hs x hx y hy e => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      obtain rfl | hij := eq_or_ne i j
      · simp only [hdisp i x (hKi i hi), hdisp i y (hKi i hj)] at e
        exact add_right_cancel e
      · have h1 := hmove i s x hi
        have h2 := hmove j s y hj
        have e' : x + disp s x = y + disp s y := e
        rw [e'] at h1
        have h3 := dist_triangle_left (γ i s) (γ j s) (y + disp s y)
        rw [mem_closedBall] at h1 h2
        linarith [hsep i j hij s hs])
    (fun s _ x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      have h1 : HasFDerivAt (fun x => x + disp s x) (ContinuousLinearMap.id ℝ E) x := by
        refine ((hasFDerivAt_id x).add_const (γ i s - γ i 0)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ball.mem_nhds (hKi i hi)] with y hy
        rw [hdisp i y hy]
        rfl
      rw [h1.fderiv]
      exact bijective_id)
    fun s hs x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact Or.inl (hmem i s hs (hmove i s x hi))
  refine ⟨Θ, τ, hΘ, hτ, hτ0, hτ1, hτm, fun i x hx t => ?_⟩
  rw [Filter.eventually_iff, mem_nhdsSet_iff_forall] at hgerm
  rw [mem_of_mem_nhds (hgerm x (mem_iUnion.2 ⟨i, hx⟩)) t, hdisp i x (hKi i hx)]

end FurtherNotions.KirbySteps

end
