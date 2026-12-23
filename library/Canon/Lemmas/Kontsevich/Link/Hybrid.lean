/-
The hybrid link at a birth of a pair of critical points on a component of a link.
-/
import Canon.Lemmas.Kontsevich.Link.Window
import Canon.Lemmas.Kontsevich.Invariance.Hybrid

/-!
# The hybrid link of a birth

Let `F` be a family of links with a birth or death of a pair of critical points of the height at
the time `e` on the component `i`, and fix a window of parameters of that component around the
point of the birth.  For a time `u` on the side of the pair and a time `v` on the other side,
both near `e`, the hybrid link has the hybrid of the knots of the component `i` of `F u` and
`F v` (`Kontsevich.Invariance.hybridCurve`) as its component `i`, and the other components of
`F v`.  It is joined to `F u` by one step: the component `i` runs through the hybrids of `F u`
and `F w` and the other components through those of `F w`, for the times `w` from `u` to `v`.
The hybrids stay within a quarter of the distance between the window and the other components,
so they do not meet them, and the critical levels of the window stay away from the critical
levels of the other components.

* `Kontsevich.LinkInvariance.exists_hybrid`: the hybrid link of a birth and its step.
-/

open scoped Manifold ContDiff
open Set Filter Topology

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance (hybridCurve)

variable {k : ℕ}

/-- **The hybrid link of a birth.**  Let `F` be a smooth family of links with a birth or death
at the time `e` on the component `i`, with a window, whose links at the times near `e` other
than `e` are Morse links, with pairwise different critical values off finitely many times.  Then
for a time `u` on the side of the pair of critical points and a time `v` on the other side, both
near `e`, there is a link `L₁` whose component `i` is that of `F u` on the inner half of the
window and that of `F v` outside the inner part of the window, whose other components are those
of `F v`, whose height on the component `i` has no critical point on the collar of the window,
and that is one step apart from `F u`. -/
theorem exists_hybrid {F : ℝ → Link3 k} (hF : IsSmoothFamily F) {e : ℝ} {i : Fin k}
    {s₀ r ρ₁ ν₀ ν₁ d c η : ℝ} (hbd : IsBirthDeathAt F e i s₀)
    (hW : IsFoldWindow F e i s₀ r ρ₁ ν₀ ν₁ d c η) {ρ : ℝ} (hρ : 0 < ρ)
    (hM : ∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → (F w).IsMorse) (S : Finset ℝ)
    (hS : ∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → w ∉ S → HasDistinctCriticalValues (F w)) :
    ∃ ρ₂ : ℝ, 0 < ρ₂ ∧ ρ₂ ≤ ρ₁ ∧ ρ₂ ≤ ρ ∧ ∀ u v, |u - e| < ρ₂ → |v - e| < ρ₂ →
      (u - e) * birthSign F e i s₀ < 0 → 0 < (v - e) * birthSign F e i s₀ →
      ∃ L₁ : Link3 k, MorseStep (F u) L₁ ∧ L₁.IsMorse ∧
        (HasDistinctCriticalValues (F v) → HasDistinctCriticalValues L₁) ∧
        IsWindowModif (F v) L₁ i s₀ r ν₀ ν₁ (d / 4) ((F e).height i s₀) η ∧
        (∀ s, |s - s₀| ≤ r / 2 → L₁ i s = F u i s) ∧
        ∀ s, r / 2 ≤ |s - s₀| → |s - s₀| ≤ r →
          0 < iteratedDeriv 3 ((F e).height i) s₀ * deriv (L₁.height i) s := by
  set G : ℝ → Knot3 := fun w => (F w).component i with hG
  have hGs : Invariance.IsSmoothFamily G := hF.component i
  have hWf : Invariance.IsFoldWindow G e s₀ r ρ₁ ν₀ ν₁ d c η := hW.fold
  have hbdG : Invariance.IsBirthDeathAt G e s₀ := hbd.component
  obtain ⟨χ, ρ₂, hχ, hρ₂, h₂₁, h₂ρ, hest⟩ := Invariance.exists_hybrid_estimates hGs hWf hρ
  have hr := hWf.r_pos
  have hr1 := hWf.r_lt
  refine ⟨ρ₂, hρ₂, by linarith, h₂ρ, fun u v hu hv hsu hsv => ?_⟩
  have hue : u ≠ e := fun h => by
    rw [h, sub_self, zero_mul] at hsu
    exact lt_irrefl _ hsu
  have hve : v ≠ e := fun h => by
    rw [h, sub_self, zero_mul] at hsv
    exact lt_irrefl _ hsv
  have huv : u ≠ v := fun h => by
    rw [h] at hsu
    exact lt_asymm hsu hsv
  have hu1 : |u - e| ≤ ρ₁ := by linarith
  have hIcc : ∀ w, |w - e| < ρ₂ → w ∈ Icc (e - ρ) (e + ρ) := fun w hw => by
    rw [abs_lt] at hw
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  obtain ⟨x₁, x₂, hpat⟩ := hWf.pair u hu1 hsu
  -- the hybrids of `F u` and `F w` are knots for the times `w` within `2 ρ₂` of `e`
  have hknot : ∀ w, |w - e| ≤ 2 * ρ₂ → (∀ s, deriv (hybridCurve χ (G u) (G w)) s ≠ 0) ∧
      ∀ s t, hybridCurve χ (G u) (G w) s = hybridCurve χ (G u) (G w) t →
        ∃ n : ℤ, s - t = n * (2 * Real.pi) := by
    intro w hw
    obtain ⟨hA, -, hE⟩ := hest u w hu hw
    exact ⟨Invariance.deriv_hybridCurve_ne_zero hχ hr hA,
      Invariance.hybridCurve_injective hχ hr hr1 hA (hWf.sep w (by linarith))
        fun s => (hE s).trans (by linarith [hWf.d_pos])⟩
  -- they do not meet the other components of `F w`
  have hdisj : ∀ w, |w - e| ≤ 2 * ρ₂ → ∀ s, ∀ j, j ≠ i → ∀ t,
      hybridCurve χ (G u) (G w) s ≠ F w j t := by
    intro w hw s j hj t
    obtain ⟨-, -, hE⟩ := hest u w hu hw
    by_cases hz : ∀ n : ℤ, 3 * r / 4 ≤ |s + n * (2 * Real.pi) - s₀|
    · rw [Invariance.hybridCurve_of_eq_zero _ _ (hχ.eq_zero s hz)]
      show F w i s ≠ F w j t
      exact fun h => hj ((F w).injective h).1.symm
    · obtain ⟨n, hn⟩ := not_forall.1 hz
      rw [not_le] at hn
      intro h
      have h1 := hW.sep_other w (by linarith) (s + n * (2 * Real.pi)) hn.le j hj t
      have h2 : dist (hybridCurve χ (G u) (G w) (s + n * (2 * Real.pi)))
          (F w i (s + n * (2 * Real.pi))) < d / 4 := hE (s + n * (2 * Real.pi))
      rw [(Invariance.periodic_hybridCurve hχ.periodic (G u) (G w)).int_mul n s, h,
        dist_comm] at h2
      linarith [hWf.d_pos]
  -- their critical points for the times `w` within `ρ₂` of `e`
  have hcrit : ∀ w, |w - e| < ρ₂ →
      (∀ s, deriv (fun x => hybridCurve χ (G u) (G w) x 2) s = 0 →
        deriv (deriv fun x => hybridCurve χ (G u) (G w) x 2) s ≠ 0) ∧
      (Invariance.HasDistinctCriticalValues (G w) → ∀ s s',
        deriv (fun x => hybridCurve χ (G u) (G w) x 2) s = 0 →
        deriv (fun x => hybridCurve χ (G u) (G w) x 2) s' = 0 →
        hybridCurve χ (G u) (G w) s 2 = hybridCurve χ (G u) (G w) s' 2 →
        ∃ n : ℤ, s - s' = n * (2 * Real.pi)) := by
    intro w hw
    obtain ⟨-, hB, -⟩ := hest u w hu (by linarith)
    have hw1 : |w - e| ≤ ρ₁ := by linarith
    refine ⟨Invariance.deriv_deriv_hybridCurve_ne_zero hχ hr hB
        (isMorse_component (hM u (hIcc u hu) hue) i) fun t ht h0 => ?_,
      fun hSw => Invariance.hybridCurve_distinct hχ hr hB hpat
        (fun s hs => (hWf.level_in u hu1 s hs).trans (by linarith [hWf.η_pos]))
        (hWf.level_out w hw1) hSw⟩
    by_cases hwe : w = e
    · -- at the time of the birth the only degenerate critical point is in the window
      rw [hwe] at h0 ⊢
      intro h2
      obtain ⟨n, hn⟩ := hbdG.unique t h0 (by rw [iteratedDeriv_succ, iteratedDeriv_one]; exact h2)
      have h3 := ht (-n)
      rw [show t + ((-n : ℤ) : ℝ) * (2 * Real.pi) - s₀ = 0 by push_cast; linarith,
        abs_zero] at h3
      linarith
    · exact hM w (hIcc w hw) hwe i t h0
  -- the critical points of the other components
  have hMo : ∀ w, |w - e| < ρ₂ → ∀ j, j ≠ i → ∀ s, deriv ((F w).height j) s = 0 →
      deriv (deriv ((F w).height j)) s ≠ 0 := by
    intro w hw j hj s hs
    by_cases hwe : w = e
    · rw [hwe] at hs ⊢
      intro h2
      exact hj (hbd.unique j s hs (by rw [iteratedDeriv_succ, iteratedDeriv_one]; exact h2)).1
    · exact hM w (hIcc w hw) hwe j s hs
  -- a critical value of a hybrid is not a critical value of another component
  have hcross : ∀ w, |w - e| < ρ₂ → HasDistinctCriticalValues (F w) → ∀ s,
      deriv (fun x => hybridCurve χ (G u) (G w) x 2) s = 0 → ∀ j, j ≠ i → ∀ s',
      deriv ((F w).height j) s' = 0 → hybridCurve χ (G u) (G w) s 2 ≠ (F w).height j s' := by
    intro w hw hSw s hs j hj s' hs' hss'
    obtain ⟨-, hB, -⟩ := hest u w hu (by linarith)
    rcases Invariance.hybridCurve_critical_cases hχ hB hs with ⟨n, hn⟩ | hout
    · have h1 : hybridCurve χ (G u) (G w) s 2 = (F u).height i (s + n * (2 * Real.pi)) := by
        rw [← (Invariance.periodic_hybridCurve hχ.periodic (G u) (G w)).int_mul n s,
          Invariance.hybridCurve_of_eq_one _ _ (hχ.eq_one _ hn.le)]
        rfl
      have h2 : |(F u).height i (s + n * (2 * Real.pi)) - (F e).height i s₀| < η / 2 :=
        hWf.level_in u hu1 _ (by linarith)
      have h3 := hW.level_other w (by linarith) j hj s' hs'
      rw [← hss', h1] at h3
      linarith [hWf.η_pos]
    · have hE := Invariance.hybridCurve_height_eventuallyEq_outer hχ hr (G u) (G w)
        fun n => (hout n).le
      have h1 : deriv ((F w).height i) s = 0 := by
        have := hE.deriv_eq
        rw [hs] at this
        exact this.symm
      have h2 : (F w).height i s = (F w).height j s' := by
        have := hE.self_of_nhds
        simp only at this
        rw [← hss', this]
        rfl
      exact hj (hSw i j s s' h1 hs' h2).1.symm
  -- the times of the step
  have hτ1 : ∀ τ ∈ Icc (0 : ℝ) 1, |u + τ * (v - u) - e| < ρ₂ := fun τ hτ => by
    rw [show u + τ * (v - u) - e = (1 - τ) * (u - e) + τ * (v - e) by ring]
    exact Invariance.abs_convexComb_lt hτ.1 hτ.2 hu hv
  have hτ2 : ∀ τ ∈ Icc ((0 : ℝ) - 1 / 2) (1 + 1 / 2), |u + τ * (v - u) - e| ≤ 2 * ρ₂ :=
    fun τ hτ => by
      rw [show u + τ * (v - u) - e = (1 - τ) * (u - e) + τ * (v - e) by ring]
      exact Invariance.abs_affineComb_le hu hv (by linarith [hτ.1]) (by linarith [hτ.2])
  -- the hybrid link
  obtain ⟨hd₁, hi₁⟩ := hknot v (by linarith)
  obtain ⟨hA₁, hB₁, hE₁⟩ := hest u v hu (by linarith)
  obtain ⟨L₁, hLi, hLo⟩ := exists_link_update (F v) i
    (Invariance.contDiff_hybridCurve hχ.contDiff (G u) (G v))
    (Invariance.periodic_hybridCurve hχ.periodic (G u) (G v)) hd₁ hi₁ (hdisj v (by linarith))
  have hfun : ∀ m : Fin 3, (fun x => (L₁.component i) 0 x m) =
      fun x => hybridCurve χ (G u) (G v) x m := fun m => funext fun x => by
    show L₁ i x m = _
    rw [hLi]
  have hh : L₁.height i = fun x => hybridCurve χ (G u) (G v) x 2 := hfun 2
  have hho : ∀ j, j ≠ i → L₁.height j = (F v).height j := fun j hj => funext fun x => by
    show L₁ j x 2 = F v j x 2
    rw [hLo j hj x]
  have hvM := hM v (hIcc v hv) hve
  refine ⟨L₁, ?_, fun j t ht => ?_, fun hSv j j' s s' h1 h2 h3 => ?_,
    ⟨⟨fun s hs => ?_, fun s hs => ?_, fun s => ?_, fun s hs => ?_⟩, hLo⟩,
    fun s hs => ?_, fun s hs1 hs2 => ?_⟩
  · -- the step along the hybrids
    refine MorseStep.of_component_curves hF i (σ := fun τ => u + τ * (v - u))
      (contDiff_const.add (contDiff_id.mul contDiff_const))
      (c := fun τ s => hybridCurve χ (G u) (G (u + τ * (v - u))) s) (a := 0) (b := 1)
      (δ := 1 / 2) zero_le_one (by norm_num) ?_
      (fun τ => Invariance.periodic_hybridCurve hχ.periodic _ _)
      (fun τ hτ s => (hknot _ (hτ2 τ hτ)).1 s)
      (fun τ hτ s t h => (hknot _ (hτ2 τ hτ)).2 s t h)
      (fun τ hτ s j hj t => hdisj _ (hτ2 τ hτ) s j hj t)
      (fun τ hτ s h => (hcrit _ (hτ1 τ hτ)).1 s h)
      (fun τ hτ j hj s hs => hMo _ (hτ1 τ hτ) j hj s hs)
      ((insert e S).image fun w => (w - u) / (v - u)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => G (u + p.1 * (v - u)) 0 p.2 :=
        hGs.comp ((contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd)
      have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => G u 0 p.2 := ((G u).contDiff 0).comp contDiff_snd
      exact h1.add ((hχ.contDiff.comp contDiff_snd).fun_smul (h2.sub h1))
    all_goals first
      | (intro τ hτ hτS
         have hmem : u + τ * (v - u) ∉ insert e S := fun hmem =>
           hτS (Finset.mem_image.2 ⟨_, hmem, by
             rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_ne_zero.2 huv.symm)]⟩)
         rw [Finset.mem_insert, not_or] at hmem
         have hSw := hS _ (hIcc _ (hτ1 τ hτ)) hmem.1 hmem.2
         first
           | exact fun s s' h1 h2 h3 => (hcrit _ (hτ1 τ hτ)).2 (hSw.component i) s s' h1 h2 h3
           | exact fun s hs j hj s' hs' => hcross _ (hτ1 τ hτ) hSw s hs j hj s' hs'
           | exact fun j _ j' _ s s' hs hs' h => hSw j j' s s' hs hs' h)
      | (intro s
         simp only [zero_mul, add_zero]
         rw [Invariance.hybridCurve_self]
         rfl)
      | (intro j _ s
         simp only [zero_mul, add_zero])
      | (intro s
         rw [show u + (1 : ℝ) * (v - u) = v by ring]
         exact hLi s)
      | (intro j hj s
         rw [show u + (1 : ℝ) * (v - u) = v by ring]
         exact hLo j hj s)
  · -- the hybrid link is a Morse link
    by_cases hj : j = i
    · subst hj
      rw [hh] at ht ⊢
      exact (hcrit v hv).1 t ht
    · rw [hho j hj] at ht ⊢
      exact hvM j t ht
  · -- its critical values
    by_cases hj : j = i <;> by_cases hj' : j' = i
    · subst hj
      subst hj'
      rw [hh] at h1 h2 h3
      exact ⟨rfl, (hcrit v hv).2 (hSv.component _) s s' h1 h2 h3⟩
    · subst hj
      rw [hh] at h1 h3
      rw [hho j' hj'] at h2 h3
      exact absurd h3 (hcross v hv hSv s h1 j' hj' s' h2)
    · subst hj'
      rw [hh] at h2 h3
      rw [hho j hj] at h1 h3
      exact absurd h3.symm (hcross v hv hSv s' h2 j hj s h1)
    · rw [hho j hj] at h1 h3
      rw [hho j' hj'] at h2 h3
      exact hSv j j' s s' h1 h2 h3
  · -- outside the inner part of the window
    show L₁ i s = F v i s
    rw [hLi]
    exact Invariance.hybridCurve_of_eq_zero _ _ (hχ.eq_zero s hs)
  · -- the graph
    rw [hfun 0, hfun 1]
    exact hA₁ s hs
  · -- the distance
    show dist (L₁ i s) (F v i s) < d / 4
    rw [hLi]
    exact hE₁ s
  · -- the heights of the window
    have h := Invariance.abs_convexComb_lt (hχ.nonneg s) (hχ.le_one s)
      (hWf.level_in v (by linarith) s hs) (hWf.level_in u hu1 s hs)
    have e1 : hybridCurve χ (G u) (G v) s 2 - (G e).height 0 s₀ =
        (1 - χ s) * ((G v).height 0 s - (G e).height 0 s₀) +
          χ s * ((G u).height 0 s - (G e).height 0 s₀) := by
      rw [Invariance.hybridCurve_apply]
      simp only [Knot.Link.height]
      ring
    show |L₁ i s 2 - (G e).height 0 s₀| < η
    rw [hLi, e1]
    linarith [hWf.η_pos]
  · -- the inner half of the window
    rw [hLi]
    exact Invariance.hybridCurve_of_eq_one _ _ (hχ.eq_one s hs)
  · -- the collar
    rw [hh]
    exact hB₁ s hs1 hs2

end LinkInvariance

end Kontsevich

end
