/-
The outside arcs of curves which agree outside the cube correspond.
-/
import Canon.Lemmas.Homfly.Writhe.Picture
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Matching curves that agree outside the cube

If two systems of curves show pictures in the cube and agree outside it, an arc of the first
outside the cube is an arc of the second, run through in the same direction, and a closed curve
of the first that misses the cube is a closed curve of the second.

## Main results

* `Homfly.Writhe.exists_outside_lift`: the arcs.
* `Homfly.Writhe.exists_closed_equiv`: the closed curves.
-/

noncomputable section

namespace Homfly.Writhe

open Set Function Skein
open scoped ContDiff

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The smooth step has velocity `0` where it is `0` or `1`. -/
theorem deriv_smoothTransition_eq_zero {v : ℝ}
    (h : Real.smoothTransition v = 0 ∨ Real.smoothTransition v = 1) :
    deriv Real.smoothTransition v = 0 := by
  rcases h with h | h
  · exact IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun w => by
      rw [h]; exact Real.smoothTransition.nonneg w)
  · exact IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun w => by
      rw [h]; exact Real.smoothTransition.le_one w)

/-- Strictly inside the unit interval the smooth step is strictly between `0` and `1`. -/
theorem smoothTransition_mem_Ioo {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    Real.smoothTransition v ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.pos_of_pos hv.1, Real.smoothTransition.lt_one_of_lt_one hv.2⟩

variable {n n' : ℕ} {c N : Fin n → ℝ → R3} {c' N' : Fin n' → ℝ → R3}

/-- **An outside arc is found among curves which agree outside.** An arc of the first curves over
`[b, d]`, off the cube in between, with ends in the cube matching points of the second curves,
lifts monotonically to an arc of the second curves which is off the cube in between. -/
theorem exists_outside_lift (h : IsFramed c N) (h' : IsFramed c' N') (hag : Agree c N c' N')
    {i : Fin n} {b d : ℝ} (hbd : b < d) (hout : ∀ u ∈ Ioo b d, c i u ∉ standardBall)
    (hb : c i b ∈ standardBall) {j₀ : Fin n'} {b' : ℝ}
    (hb' : c i b = c' j₀ b' ∧ N i b = N' j₀ b')
    (hd : ∃ j t, c i d = c' j t ∧ N i d = N' j t) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ η 0 = b' ∧ η 0 < η 1 ∧ Monotone η ∧
      (∀ v, c i (b + (d - b) * Real.smoothTransition v) = c' j₀ (η v) ∧
        N i (b + (d - b) * Real.smoothTransition v) = N' j₀ (η v)) ∧
      ∀ v ∈ Ioo (0 : ℝ) 1, c' j₀ (η v) ∉ standardBall := by
  set σ := Real.smoothTransition
  set p : ℝ → ℝ := fun v => b + (d - b) * σ v with hp
  have hpc : ContDiff ℝ ∞ p :=
    contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  have hoff : ∀ v, σ v ≠ 0 → σ v ≠ 1 → c i (p v) ∉ standardBall := fun v h0 h1 =>
    hout _ ⟨by nlinarith [lt_of_le_of_ne (Real.smoothTransition.nonneg v) (Ne.symm h0)],
      by nlinarith [lt_of_le_of_ne (Real.smoothTransition.le_one v) h1]⟩
  have hpt : ∀ v, ∃ j t, c i (p v) = c' j t ∧ N i (p v) = N' j t := fun v => by
    by_cases h0 : σ v = 0
    · exact ⟨j₀, b', by simpa [hp, h0] using hb'⟩
    by_cases h1 : σ v = 1
    · simpa [hp, h1] using hd
    obtain ⟨j, t, e, -, e'⟩ := hag i _ (hoff v h0 h1)
    exact ⟨j, t, e, e'⟩
  obtain ⟨j, η₀, hη₀, hl⟩ := h'.exists_lift (γ := fun v => c i (p v))
    ((h.contDiff i).comp hpc) fun v => by
      obtain ⟨j, t, e, -⟩ := hpt v
      exact ⟨j, t, e⟩
  have hp0 : p 0 = b := by simp [hp, σ, Real.smoothTransition.zero]
  obtain ⟨hj, -, -, k, hk⟩ := h'.eq_of_eq ((hb'.1).symm.trans ((congrArg (c i) hp0.symm).trans (hl 0)))
  subst hj
  set η : ℝ → ℝ := fun v => η₀ v + k with hη
  have hl' : ∀ v, c i (p v) = c' j₀ (η v) := fun v => by
    rw [hl v, hη]
    simpa using ((h'.periodic j₀).int_mul k (η₀ v)).symm
  have hd1 : ∀ v, deriv (fun v => c i (p v)) v = deriv p v • deriv (c i) (p v) := fun v =>
    (((h.contDiff i).differentiable (by simp) _).hasDerivAt.scomp v
      (hpc.differentiable (by simp) v).hasDerivAt).deriv
  have hpd : ∀ v, deriv p v = (d - b) * deriv σ v := fun v => by
    simp only [hp, deriv_const_add', deriv_const_mul_field']
  have hηc : ContDiff ℝ ∞ η := hη₀.add contDiff_const
  have hmono : Monotone η := monotone_of_deriv_nonneg (hηc.differentiable (by simp)) fun v => by
    have h1 := h'.deriv_lift hηc hl' v
    rw [hd1, hpd] at h1
    by_cases hend : σ v = 0 ∨ σ v = 1
    · rw [deriv_smoothTransition_eq_zero hend, mul_zero, zero_smul] at h1
      rw [(smul_eq_zero.1 h1.symm).resolve_right (h'.deriv_ne _ _)]
    · push Not at hend
      obtain ⟨j, t, e, ⟨q, hq, hdq⟩, -⟩ := hag i _ (hoff v hend.1 hend.2)
      obtain ⟨hjj, hdd, -⟩ := h'.eq_of_eq (e.symm.trans (hl' v))
      subst hjj
      rw [hdd] at hdq
      rw [hdq, smul_smul] at h1
      rw [← smul_left_injective ℝ (h'.deriv_ne _ _) h1]
      have := Real.smoothTransition.monotone.deriv_nonneg (x := v)
      have : 0 ≤ d - b := by linarith
      positivity
  have hoff' : ∀ v ∈ Ioo (0 : ℝ) 1, c' j₀ (η v) ∉ standardBall := fun v hv => by
    rw [← hl' v]
    exact hoff v (smoothTransition_mem_Ioo hv).1.ne' (smoothTransition_mem_Ioo hv).2.ne
  have h01 : η 0 < η 1 := by
    refine lt_of_le_of_ne (hmono zero_le_one) fun e => ?_
    have hc : η (1 / 2) = η 0 :=
      le_antisymm (e ▸ hmono (by norm_num)) (hmono (by norm_num))
    refine hoff' (1 / 2) ⟨by norm_num, by norm_num⟩ ?_
    rw [hc, ← hl' 0, hp0]
    exact hb
  refine ⟨η, hηc, by simp only [hη]; linarith, h01, hmono, fun v => ⟨hl' v, ?_⟩, hoff'⟩
  obtain ⟨j, t, e, e'⟩ := hpt v
  rw [e']
  exact (h'.eq_of_eq (e.symm.trans (hl' v))).2.2.1

/-- A continuous function that grows by `1` over a period takes every value. -/
theorem surjective_of_period {θ : ℝ → ℝ} (hθ : Continuous θ)
    (h1 : ∀ t, θ (t + 1) = θ t + 1) : Surjective θ := by
  intro y
  have hp : Periodic (fun t => θ t - t) 1 := fun t => by simp only [h1]; ring
  have hk : ∀ k : ℤ, θ k = θ 0 + k := fun k => by
    have := hp.int_mul k 0
    simp only [zero_add, mul_one, sub_zero] at this
    linarith
  have h' := hk (⌊y - θ 0⌋ + 1)
  push_cast at h'
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show ((⌊y - θ 0⌋ : ℤ) : ℝ) ≤ ⌊y - θ 0⌋ + 1 by linarith)
    hθ.continuousOn (show y ∈ Icc _ _ from
      ⟨by rw [hk]; linarith [Int.floor_le (y - θ 0)],
        by rw [h']; linarith [Int.lt_floor_add_one (y - θ 0)]⟩)
  exact ⟨x, hx⟩

/-- **The closed curves that miss the cube correspond.** The curves agreeing outside the cube,
those missing the cube are the same up to reparametrisations of degree one, provided that every
curve meeting the cube has its outside points on curves meeting the cube. -/
theorem exists_closed_equiv (h : IsFramed c N) (h' : IsFramed c' N') (hag : Agree c N c' N')
    (hag' : Agree c' N' c N)
    (hmeet : ∀ i, (∃ u, c i u ∈ standardBall) → ∀ u, c i u ∉ standardBall →
      ∃ j t, c i u = c' j t ∧ ∃ t', c' j t' ∈ standardBall) :
    ∃ (τ : {i // ∀ u, c i u ∉ standardBall} ≃ {j // ∀ t, c' j t ∉ standardBall})
      (ζ : {i // ∀ u, c i u ∉ standardBall} → ℝ → ℝ), ∀ i, ContDiff ℝ ∞ (ζ i) ∧
      StrictMono (ζ i) ∧ (∀ t, ζ i (t + 1) = ζ i t + 1) ∧
      ∀ t, c i.1 t = c' (τ i).1 (ζ i t) ∧ N i.1 t = N' (τ i).1 (ζ i t) := by
  choose τ ζ hζ hl using fun i : {i // ∀ u, c i u ∉ standardBall} =>
    h'.exists_lift (h.contDiff i.1) fun u => by
      obtain ⟨j, t, e, -⟩ := hag i.1 u (i.2 u)
      exact ⟨j, t, e⟩
  have hpos : ∀ i u, 0 < deriv (ζ i) u ∧ N i.1 u = N' (τ i) (ζ i u) := fun i u => by
    obtain ⟨j, t, e, ⟨q, hq, hd⟩, hn⟩ := hag i.1 u (i.2 u)
    obtain ⟨hj, hdd, hnn, -⟩ := h'.eq_of_eq (e.symm.trans (hl i u))
    subst hj
    rw [hdd, h'.deriv_lift (hζ i) (hl i) u] at hd
    exact ⟨by rw [smul_left_injective ℝ (h'.deriv_ne _ _) hd]; exact hq, hn.trans hnn⟩
  have hmono : ∀ i, StrictMono (ζ i) := fun i => strictMono_of_deriv_pos fun u => (hpos i u).1
  have h1 : ∀ i t, ζ i (t + 1) = ζ i t + 1 := fun i => h'.lift_add_one (h.periodic i.1)
    (fun s t e => (h.inj i.1 i.1 s t e).2) (hζ i).continuous (hmono i) (hl i)
  have hoff : ∀ i t, c' (τ i) t ∉ standardBall := fun i t => by
    obtain ⟨u, rfl⟩ := surjective_of_period (hζ i).continuous (h1 i) t
    rw [← hl i u]
    exact i.2 u
  let τ' : {i // ∀ u, c i u ∉ standardBall} → {j // ∀ t, c' j t ∉ standardBall} := fun i =>
    ⟨τ i, hoff i⟩
  have hinj : Injective τ' := fun i i' e => by
    obtain ⟨u, hu⟩ := surjective_of_period (hζ i').continuous (h1 i') (ζ i 0)
    have e' : τ i = τ i' := congrArg Subtype.val e
    exact Subtype.ext (h.inj i.1 i'.1 0 u (by rw [hl i 0, hl i' u, hu, e'])).1
  have hsurj : Surjective τ' := fun j => by
    obtain ⟨i, u, e, -⟩ := hag' j.1 0 (j.2 0)
    have hi : ∀ u, c i u ∉ standardBall := fun u' hu' => by
      obtain ⟨j', t, e', t', ht'⟩ := hmeet i ⟨u', hu'⟩ u (by rw [← e]; exact j.2 0)
      obtain rfl : j.1 = j' := (h'.inj j.1 j' 0 t (e.trans e')).1
      exact j.2 t' ht'
    exact ⟨⟨i, hi⟩, Subtype.ext (h'.inj j.1 _ 0 _ (e.trans (hl ⟨i, hi⟩ u))).1.symm⟩
  exact ⟨Equiv.ofBijective τ' ⟨hinj, hsurj⟩, ζ, fun i =>
    ⟨hζ i, hmono i, h1 i, fun t => ⟨hl i t, (hpos i t).2⟩⟩⟩

end Homfly.Writhe
