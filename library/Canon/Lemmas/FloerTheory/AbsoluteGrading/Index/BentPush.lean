/-
Pushes bent near a closed curve, and the pairings of closed curves of three pushable paths.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.PushIndependence
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.SidePush
import Mathlib.Topology.UrysohnsLemma

/-!
# Bent pushes and pairings of closed curves

A push by a time that varies with the point, but differs from a given time only away from a path,
has the crossing counts of that time with the path.  So for either sign of a small time a compact
set on one closed side of a curve moves into the open side, with the counts unchanged against
paths away from the curve.

Three pushable paths that close up have averaged weights with a further path that add up to minus
the common value of their pushed counts at the two signs; with each other their weights add up to
minus that value at the sign of the side.

## Main results

* `FloerTheory.AbsoluteGrading.crossCount_bend`: the counts of a bent push.
* `FloerTheory.AbsoluteGrading.exists_bentPush`: bent pushes into the open side.
* `FloerTheory.AbsoluteGrading.pairWeight_closing`, `FloerTheory.AbsoluteGrading.pairWeight_closing_self`:
  the weights.
-/

noncomputable section

open Set Filter FloerAnalysis FloerAnalysis.IND FloerAnalysis.Increment FloerAnalysis.TransverseField
  HeegaardFloer
open scoped Manifold ContDiff Topology ComplexConjugate

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {Φ : ℝ → S → S} {V : S → ℂ}

/-- **A push bent away from a path** has the counts of the push with it. -/
theorem crossCount_bend (hΦ : IsPush Φ V) {u : ℝ} {τ : S → ℝ} (hτ : Continuous τ) {X Y : ℝ → S}
    (hX : Continuous X) (hY : Continuous Y) (h : EndsApart Y (Φ u ∘ X) 0 1 0 1)
    (hoff : ∀ x ∈ Icc (0 : ℝ) 1, τ (X x) ≠ u → ∀ t ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1,
      Y t ≠ Φ ((1 - r) * u + r * τ (X x)) (X x)) :
    crossCount (fun x => Φ (τ x) x) Y X = crossCount (Φ u) Y X := by
  have hc := crossCount_congr (Ψ := fun r x => Φ ((1 - r) * u + r * τ x) x)
    (hΦ.continuous.comp ((show Continuous fun z : ℝ × S => (1 - z.1) * u + z.1 * τ z.2 by
      fun_prop).prodMk continuous_snd)) hY hX fun r hr z hz => ?_
  · simpa using hc.symm
  · have hk := rectEdges_subset hz
    rw [uIcc_of_le zero_le_one] at hk
    by_cases e : τ (X z.2) = u
    · rw [Function.comp_apply, e, show (1 - r) * u + r * u = u by ring]
      exact h z hz
    · exact hoff z.2 hk.2 e z.1 hk.1 r hr

omit [Nonempty S] in
/-- **Bent pushes into the open side**: for either sign of a small time a compact set on the closed
side of a curve is moved off the curves and the point `z` by a push bent only away from `F`, by
times that have the sign of the side near the curve. -/
theorem exists_bentPush (hΦ : IsPush Φ V) {C K A F U : Set S} {z : S}
    (hC : IsClosed C) (hK : IsCompact K) (hA : IsCompact A) (hF : IsClosed F) (hzA : z ∉ A)
    (hAF : Disjoint A F) (hKC : K ∩ C ⊆ A) (hU : IsOpen U) {ψ : S → ℂ}
    (hψ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ψ U) {c : ℂ} {r σ : ℝ} (hσ : σ ≠ 0)
    (hout : ∀ x ∈ U, r < ‖ψ x - c‖ → x ∉ C)
    (hside : ∀ x ∈ K ∩ A, x ∈ U ∧ (∀ᶠ y in 𝓝 x, y ∈ K → r ≤ ‖ψ y - c‖) ∧ ∃ w : ℂ,
      w = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ x : ℂ →L[ℝ] ℂ) (V x) ∧
        0 < σ * (conj (ψ x - c) * w).re)
    (hapart : ∀ᶠ u in 𝓝[≠] (0 : ℝ), ∀ x ∈ K, Φ u x ≠ z) :
    ∃ L : Set S, A ⊆ interior L ∧ ∀ᶠ u in 𝓝[≠] (0 : ℝ), ∃ τ : S → ℝ, Continuous τ ∧
      (∀ x, |τ x| ≤ |u|) ∧ (∀ x ∈ L, 0 < τ x * σ) ∧ (∀ x ∈ K, Φ (τ x) x ∉ insert z C) ∧ (0 < u * σ → ∀ x, τ x = u) ∧
      ∀ x, τ x ≠ u → ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ F, y ≠ Φ ((1 - t) * u + t * τ x) x := by
  have := ChartedSpace.locallyCompactSpace ℂ S
  obtain ⟨L₂, hL₂, hA₂, hL₂F⟩ := exists_compact_between hA
    (hF.union (isClosed_singleton (x := z))).isOpen_compl fun x hx =>
      fun h => h.elim (fun h => hAF.notMem_of_mem_left hx h) fun h => hzA (h ▸ hx)
  obtain ⟨L₁, hL₁, hA₁, hL₁₂⟩ := exists_compact_between hA isOpen_interior hA₂
  obtain ⟨χ, hχ₁, hχ₀, -, hχI⟩ := exists_continuous_one_zero_of_isCompact hL₁
    (isOpen_interior (s := L₂)).isClosed_compl (disjoint_compl_right_iff_subset.2 hL₁₂)
  have hcomb : ∀ u : ℝ, ∀ x, |u + χ x * ((if 0 < u * σ then u else -u) - u)| ≤ |u| := fun u x => by
    have h0 := (hχI x).1
    have h1 := (hχI x).2
    split_ifs
    · simp
    · rw [show u + χ x * (-u - u) = (1 - 2 * χ x) * u by ring, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg u) (abs_le.2 ⟨by linarith, sub_le_self _
          (mul_nonneg zero_le_two h0)⟩)
  have hpc : Continuous fun y : ℝ × S => Φ y.1 y.2 := hΦ.continuous
  have e₁ : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ x ∈ L₂, Φ w x ∉ F ∪ {z} := by
    refine hL₂.eventually_forall_of_forall_eventually fun x hx => ?_
    exact hpc.continuousAt.eventually_mem ((hF.union isClosed_singleton).isOpen_compl.mem_nhds
      (by rw [hΦ.apply_zero]; exact hL₂F hx))
  have e₂ : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ x ∈ K \ interior L₁, Φ w x ∉ C := by
    refine (hK.diff isOpen_interior).eventually_forall_of_forall_eventually fun x hx => ?_
    exact hpc.continuousAt.eventually_mem (hC.isOpen_compl.mem_nhds
      (by rw [hΦ.apply_zero]; exact fun h => hx.2 (hA₁ (hKC ⟨hx.1, h⟩))))
  have e₃ := eventually_mapsTo_push (O := Cᶜ) hΦ hC.isOpen_compl hU hψ hout
    (σ := σ) (hK.inter_right hL₁.isClosed) fun x hx => by
      by_cases hxC : x ∈ C
      · obtain ⟨h1, h2, h3⟩ := hside x ⟨hx.1, hKC ⟨hx.1, hxC⟩⟩
        exact Or.inr ⟨h1, h2.mono fun y hy hyK => hy hyK.1, h3⟩
      · exact Or.inl hxC
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (e₁.and (e₂.and e₃))
  have small : ∀ᶠ u in 𝓝[≠] (0 : ℝ), |u| < ε :=
    nhdsWithin_le_nhds ((continuous_abs.tendsto' 0 0 abs_zero).eventually (Iio_mem_nhds hε))
  refine ⟨L₁, hA₁, ?_⟩
  filter_upwards [small, self_mem_nhdsWithin, hapart] with u hu (hu0 : u ≠ 0) hz
  set v := if 0 < u * σ then u else -u with hv
  have hvσ : 0 < v * σ := by
    rw [hv]
    split_ifs with h
    · exact h
    · rcases (mul_ne_zero hu0 hσ).lt_or_gt with h' | h'
      · linarith
      · exact absurd h' h
  have near : ∀ {w : ℝ}, |w| ≤ |u| → dist w 0 < ε := fun {w} hw => by
    rw [Real.dist_0_eq_abs]
    exact hw.trans_lt hu
  refine ⟨fun x => u + χ x * (v - u), by fun_prop, hcomb u, fun x hx => ?_, fun x hx => ?_,
    fun h x => ?_, fun x hne t ht y hy he => ?_⟩
  · simp only [show χ x = 1 from hχ₁ hx, one_mul, add_sub_cancel]
    exact hvσ
  · have hn := near (hcomb u x)
    obtain ⟨a₁, a₂, a₃⟩ := hball hn
    rintro (h | h)
    · by_cases hχ : χ x = 0
      · simp only [hχ, zero_mul, add_zero] at h
        exact hz x hx h
      · exact a₁ x (interior_subset (not_not.1 fun hn' => hχ (hχ₀ hn'))) (Or.inr h)
    · by_cases hL : x ∈ L₁
      · have hone : χ x = 1 := hχ₁ hL
        have hτ : u + χ x * (v - u) = v := by rw [hone]; ring
        exact a₃ (by rw [← hv, hτ]; exact hvσ) x ⟨hx, hL⟩ h
      · exact a₂ x ⟨hx, fun h' => hL (interior_subset h')⟩ h
  · simp only [hv, if_pos h]
    ring
  · have hχ : χ x ≠ 0 := fun h => hne (by simp [h])
    have hx : x ∈ L₂ := interior_subset (not_not.1 fun hn' => hχ (hχ₀ hn'))
    have hw : |(1 - t) * u + t * (u + χ x * (v - u))| ≤ |u| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.2 ht.2)]
      nlinarith [mul_le_mul_of_nonneg_left (hcomb u x) ht.1]
    exact (hball (near hw)).1 x hx (he ▸ Or.inl hy)

variable {u : ℝ} {W : Set S} {γ α δ Y : ℝ → S} {N : ℤ}

/-- **The weights of a closed curve with a further path**, from its pushed counts at both signs. -/
theorem pairWeight_closing (hΦ : IsPush Φ V) (hu : u ≠ 0) (hγ : IsPushablePath Φ u W γ)
    (hα : IsPushablePath Φ u W α) (hδ : IsPushablePath Φ u W δ) (hY : IsPushablePath Φ u W Y)
    (h : ∀ v, |v| = |u| →
      crossCount (Φ v) Y γ + crossCount (Φ v) Y α - crossCount (Φ v) Y δ = N) :
    pairWeight Φ u γ Y + pairWeight Φ u α Y - pairWeight Φ u δ Y = -(N : ℚ) := by
  have e₁ := h u rfl
  have e₂ := h (-u) (abs_neg u)
  have sw : ∀ {X : ℝ → S}, IsPushablePath Φ u W X → pairWeight Φ u X Y =
      -((crossCount (Φ u) Y X + crossCount (Φ (-u)) Y X : ℤ) : ℚ) / 2 := fun {X} hX => by
    rw [pairWeight, crossCount_swap hΦ hu hX hY, crossCount_swap hΦ (neg_ne_zero.2 hu) hX.neg hY.neg,
      neg_neg]
    push_cast
    ring
  rw [sw hγ, sw hα, sw hδ, ← e₁]
  have e₃ : ((crossCount (Φ u) Y γ + crossCount (Φ u) Y α - crossCount (Φ u) Y δ : ℤ) : ℚ) =
      ((crossCount (Φ (-u)) Y γ + crossCount (Φ (-u)) Y α - crossCount (Φ (-u)) Y δ : ℤ) : ℚ) := by
    rw [e₁, e₂]
  push_cast at e₃ ⊢
  linear_combination (1 / 2 : ℚ) * e₃

/-- **The weights of a closed curve with its own pieces**, from the counts of the first and the
third piece with the pushed curve at one sign, at which the middle piece crosses neither. -/
theorem pairWeight_closing_self (hΦ : IsPush Φ V) (hu : u ≠ 0) (hγ : IsPushablePath Φ u W γ)
    (hα : IsPushablePath Φ u W α) (hδ : IsPushablePath Φ u W δ)
    (hαγ : crossCount (Φ u) α γ = 0) (hαδ : crossCount (Φ u) α δ = 0)
    (hself : crossCount (Φ u) γ γ = crossCount (Φ u) δ δ)
    (h₁ : crossCount (Φ u) δ γ + crossCount (Φ u) δ α - crossCount (Φ u) δ δ = N)
    (h₂ : crossCount (Φ u) γ γ + crossCount (Φ u) γ α - crossCount (Φ u) γ δ = N) :
    pairWeight Φ u γ δ + pairWeight Φ u α δ + pairWeight Φ u α γ = -(N : ℚ) := by
  rw [pairWeight, pairWeight, pairWeight,
    crossCount_swap hΦ (neg_ne_zero.2 hu) hγ.neg hδ.neg,
    crossCount_swap hΦ (neg_ne_zero.2 hu) hα.neg hδ.neg,
    crossCount_swap hΦ (neg_ne_zero.2 hu) hα.neg hγ.neg, neg_neg, hαγ, hαδ]
  have e₁ : ((crossCount (Φ u) δ γ + crossCount (Φ u) δ α - crossCount (Φ u) δ δ : ℤ) : ℚ) = N := by
    rw [h₁]
  have e₂ : ((crossCount (Φ u) γ γ + crossCount (Φ u) γ α - crossCount (Φ u) γ δ : ℤ) : ℚ) = N := by
    rw [h₂]
  push_cast [hself] at e₁ e₂ ⊢
  linear_combination (-1 / 2 : ℚ) * e₁ - (1 / 2 : ℚ) * e₂

end FloerTheory.AbsoluteGrading

end
