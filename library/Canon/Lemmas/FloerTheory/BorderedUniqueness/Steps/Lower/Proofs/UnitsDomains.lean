/-
Lemmas only: the periodic domains of a triple with a wave in bands.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.UnitsBand
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.UnitsLifts

/-!
# Periodic domains of a triple with a wave

In bands let one family of a triple be a small wave `τ sin`, let another be the cores near the
zeros, with a slab at most one of whose cores is not in it, and let this one and the third have a
witness outside the bands and the slab.  Then the lenses give lifts of the wave, so by its zeros
at one angle a multi-periodic domain that is non-negative off a set missing these zeros vanishes.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.eq_zero_of_bands`: the vanishing.
-/

open Set Filter Topology Function HeegaardFloer Manifold3 FarFloer.Based
open FloerAnalysis.Isotopy
open scoped Manifold Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- The lens of a band between the core and a graph of a small multiple of the sine is closed. -/
theorem isClosed_lens_image {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S]
    {H : ℝ × ℝ → S} (hH : IsBand H) {τ : ℝ} (hτ : 0 < τ) :
    IsClosed (H '' {p : ℝ × ℝ | p.2 ∈ uIcc 0 (τ * Real.sin p.1)}) := by
  set L : Set (ℝ × ℝ) := {p | p.2 ∈ uIcc 0 (τ * Real.sin p.1)}
  have hL : IsClosed L := (isClosed_le (continuous_const.min
      (continuous_const.mul (Real.continuous_sin.comp continuous_fst))) continuous_snd).inter
    (isClosed_le continuous_snd (continuous_const.max
      (continuous_const.mul (Real.continuous_sin.comp continuous_fst))))
  have h : H '' L = H '' (Icc 0 (2 * π) ×ˢ Icc (-τ) τ ∩ L) := by
    refine Subset.antisymm ?_ (image_mono inter_subset_right)
    rintro _ ⟨⟨t, z⟩, hz, rfl⟩
    have hle : |τ * Real.sin t| ≤ τ := by
      rw [abs_mul, abs_of_pos hτ]
      exact mul_le_of_le_one_right hτ.le (Real.abs_sin_le_one t)
    have ht := (toIcoMod_mem_Ico Real.two_pi_pos 0 t)
    refine ⟨(toIcoMod Real.two_pi_pos 0 t, z), ⟨⟨Ico_subset_Icc_self (by simpa using ht),
      uIcc_subset_Icc ⟨by linarith, hτ.le⟩ (abs_le.1 hle) hz⟩, ?_⟩, ?_⟩
    · show z ∈ uIcc 0 (τ * Real.sin (toIcoMod Real.two_pi_pos 0 t))
      rwa [← self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 t, Real.sin_periodic.sub_zsmul_eq]
    · conv_rhs => rw [← toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 t, zsmul_eq_mul,
        hH.periodic_int]
  rw [h]
  exact (((isCompact_Icc.prod isCompact_Icc).inter_right hL).image hH.contMDiff.continuous).isClosed

variable {M : MultiDiagram 3} {i j l : Fin 3}

/-- **Vanishing in a triple with a wave.** -/
theorem eq_zero_of_bands (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {Q E : Set M.Surface}
    (hwit : IsCircleWitness (range M.w) Q (M.curve l) (M.curve i))
    (hE : IsClosed E) (hEQ : Disjoint Q E) {G : Fin M.d → ℝ × ℝ → M.Surface}
    (hG : IsBandFamily (range M.w ∪ Q) G) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1 / 2)
    (hW : ∀ k, range (M.curve j k) = range fun t => G k (t, τ * Real.sin t))
    (hC₁ : ∀ k t, G k (t, τ * Real.sin t) ∈ circleSet (M.curve l) → Real.sin t = 0)
    (hC₂ : ∀ k θ, Real.sin θ = 0 →
      ∀ᶠ p in 𝓝 (θ, (0 : ℝ)), G k p ∈ circleSet (M.curve l) ↔ p.2 = 0)
    (s : Fin M.d) {R : Fin M.d → Set M.Surface} (hRs : ∀ k, k ≠ s → R k = ∅)
    (hRQ : ∀ k, Disjoint (range M.w ∪ Q) (closure (R k)))
    (hR₁ : ∀ k, ∀ x ∉ circleSet (M.curve l), (∀ t, G k (t, 0) ≠ x) →
      ∀ᶠ y in 𝓝 x, y ∈ R k ↔ x ∈ R k)
    (hR₂ : ∀ k t, G k (t, 0) ∉ circleSet (M.curve l) → Real.sin t < 0 ∧
      ∀ᶠ p in 𝓝 (t, (0 : ℝ)), G k p ∈ R k ↔ 0 ≤ p.2)
    (hR₃ : ∀ k k' θ, Real.sin θ = 0 → ∃ above : Prop,
      ∀ᶠ p in 𝓝 (θ, (0 : ℝ)), p.2 ≠ 0 → (G k' p ∈ R k ↔ above ∧ 0 < p.2))
    {θ : ℝ} (hθ : Real.sin θ = 0) (hθE : ∀ k, G k (θ, 0) ∉ E)
    (hθR : G s (θ, 0) ∉ closure (R s))
    {φ : M.Surface → ℤ} (hφ : M.IsMultiPeriodicDomain φ)
    (hpos : ∀ x ∉ ⋃ a, circleSet (M.curve a), x ∉ E → 0 ≤ φ x) {x : M.Surface}
    (hx : x ∉ ⋃ a, circleSet (M.curve a)) : φ x = 0 := by
  classical
  set L : Set (ℝ × ℝ) := {p | p.2 ∈ uIcc 0 (τ * Real.sin p.1)}
  have hsin : ∀ t, |τ * Real.sin t| ≤ τ := fun t => by
    rw [abs_mul, abs_of_pos hτ]
    exact mul_le_of_le_one_right hτ.le (Real.abs_sin_le_one t)
  have hL : ∀ p ∈ L, |p.2| < 1 := fun p hp => by
    obtain ⟨h1, h2⟩ := uIcc_subset_Icc (a₂ := -τ) (b₂ := τ) ⟨by linarith, hτ.le⟩
      (abs_le.1 (hsin p.1)) hp
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hZQ : ∀ k, Disjoint (range M.w ∪ Q) (G k '' L ∪ closure (R k)) := fun k =>
    disjoint_union_right.2 ⟨disjoint_right.2 fun y ⟨p, hp, e⟩ => e ▸ hG.notMem k p (hL p hp),
      hRQ k⟩
  have hmem : ∀ k (p : ℝ × ℝ), |p.2| < 1 →
      (G k p ∈ circleSet (M.curve j) ↔ p.2 = τ * Real.sin p.1) := fun k p hp => by
    refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨k, (hW k).superset ⟨p.1, by simp only [← h]⟩⟩⟩
    obtain ⟨k', hk'⟩ := mem_iUnion.1 h
    obtain ⟨t, ht⟩ := (hW k').subset hk'
    have ht1 : |((t, τ * Real.sin t) : ℝ × ℝ).2| < 1 := (hsin t).trans_lt (by linarith)
    obtain rfl := hG.eq_of_apply_eq k' k _ p ht1 hp ht
    obtain ⟨h2, m, hm⟩ := (hG.isBand k').injective _ p ht1 hp ht
    simp only at h2 hm
    rw [← h2, show t = p.1 + m * (2 * π) by linarith, Real.sin_add_int_mul_two_pi]
  refine eq_zero_of_lifts hij hjl hil hwit ?_ hE hEQ
    (Z := fun k => G k '' L ∪ closure (R k))
    (fun k => (isClosed_lens_image (hG.isBand k) hτ).union isClosed_closure) hZQ ?_ s ?_
    hφ hpos hx
  · intro y hy h
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    obtain ⟨t, rfl⟩ := (hW k).subset hk
    exact hG.notMem k (t, τ * Real.sin t) ((hsin t).trans_lt (by linarith)) hy
  · intro W C hWr hCr k
    have hCu : C.union = circleSet (M.curve l) := union_eq_circleSet hCr
    have hWu : W.union = circleSet (M.curve j) :=
      union_eq_circleSet (congrArg range (funext hWr))
    have hb : range M.w ⊆ (W.union ∪ C.union)ᶜ := by
      rintro _ ⟨r, rfl⟩ h
      rw [hWu, hCu] at h
      exact h.elim (M.w_notMem r j) (M.w_notMem r l)
    obtain ⟨κ, Λ, hΛ, hΛ0⟩ := exists_lift_lens hG hτ hτ1 (W := W) (C := C)
      (fun k' => (hWr k').trans (hW k')) (fun k' t h => hC₁ k' t (hCu ▸ h))
      (fun k' θ hθ => by rw [hCu]; exact hC₂ k' θ hθ) hb k (R := R k)
      (fun y hy => ⟨fun h => disjoint_left.1 (hZQ k) (Or.inl hy) (Or.inr (subset_closure h)),
        fun h => disjoint_left.1 (hZQ k) (Or.inl hy) (Or.inl h)⟩)
      (fun x hx => hR₁ k x (hCu ▸ hx)) (fun t ht => hR₂ k t (hCu ▸ ht))
      fun k' θ hθ => hR₃ k k' θ hθ
    exact ⟨κ, Λ, hΛ, fun x hx hxZ => hΛ0 x hx (fun h => hxZ (Or.inr (subset_closure h)))
      fun h => hxZ (Or.inl h)⟩
  · intro k
    have hcont := (hG.isBand k).contMDiff.continuous
    have hlim := hcont.tendsto (θ, (0 : ℝ))
    obtain ⟨Ω, hΩ, hΩo, hθΩ⟩ := _root_.mem_nhds_iff.1
      (((continuous_snd.abs.tendsto (θ, (0 : ℝ))).eventually
        (gt_mem_nhds (show |(0 : ℝ)| < 1 by simp))).and
      ((hC₂ k θ hθ).and ((hlim.eventually (hE.isOpen_compl.mem_nhds (hθE k))).and
        (show ∀ᶠ p in 𝓝 (θ, (0 : ℝ)), k = s → G k p ∉ closure (R s) from by
          rcases eq_or_ne k s with rfl | hk
          · exact (hlim.eventually (isClosed_closure.isOpen_compl.mem_nhds hθR)).mono
              fun p hp _ => hp
          · exact Eventually.of_forall fun p h => absurd h hk))))
    have hsgn : θ ∈ closure {t | 0 < τ * Real.sin t} ∧ θ ∈ closure {t | τ * Real.sin t < 0} := by
      have hc : Real.cos θ = 1 ∨ Real.cos θ = -1 := sq_eq_one_iff.1 (by
        have := Real.sin_sq_add_cos_sq θ
        rw [hθ] at this
        linarith)
      have hlim : ∀ σ : ℝ, Tendsto (fun u : ℝ => θ + σ * u) (𝓝[>] 0) (𝓝 θ) := fun σ => by
        simpa using ((continuous_const.add (continuous_const.mul continuous_id)).tendsto
          (0 : ℝ) (f := fun u : ℝ => θ + σ * u)).mono_left nhdsWithin_le_nhds
      have hsmall : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < τ * Real.sin u :=
        (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (gt_mem_nhds Real.pi_pos))).mono
          fun u hu => mul_pos hτ (Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2)
      refine ⟨mem_closure_of_tendsto (hlim (Real.cos θ)) (hsmall.mono fun u hu => ?_),
        mem_closure_of_tendsto (hlim (-Real.cos θ)) (hsmall.mono fun u hu => ?_)⟩ <;>
      · rw [mem_ofPred_eq, Real.sin_add, hθ]
        rcases hc with hc | hc <;> simpa [hc] using hu
    refine ⟨θ, Ω, G k, fun t => τ * Real.sin t, hΩo.mem_nhds hθΩ, hcont,
      fun O hO hOΩ => (hG.isBand k).isOpen_image hO fun p hp => (hΩ (hOΩ hp)).1,
      continuous_const.mul Real.continuous_sin, by simp [hθ], hsgn.1, hsgn.2,
      fun p hp => (hΩ hp).2.1, fun p hp => hmem k p (hΩ hp).1,
      (hW k).superset ⟨θ, by simp [hθ]⟩, fun p hp => (hΩ hp).2.2.1, fun p hp ho k' hk' => ?_⟩
    obtain ⟨h1, -, -, hpR⟩ := hΩ hp
    rcases hk' with ⟨q, hq, e⟩ | hk'
    · obtain rfl := hG.eq_of_apply_eq k' k q p (hL q hq) h1 e
      obtain ⟨h2, m, hm⟩ := (hG.isBand k').injective q p (hL q hq) h1 e
      refine absurd (show p ∈ L from ?_) fun hpL => ?_
      · show p.2 ∈ uIcc 0 (τ * Real.sin p.1)
        rw [show p.1 = q.1 + (-m : ℤ) * (2 * π) by push_cast; linarith,
          Real.sin_add_int_mul_two_pi, ← h2]
        exact hq
      · rcases ho with ho | ho
        · exact ho.not_ge hpL.1
        · exact ho.not_ge hpL.2
    · by_cases hs : k' = s
      · subst hs
        exact ⟨rfl, fun h => hpR h hk'⟩
      · rw [hRs k' hs, closure_empty] at hk'
        exact hk'.elim

end FloerTheory.BorderedUniqueness.Lower

end
