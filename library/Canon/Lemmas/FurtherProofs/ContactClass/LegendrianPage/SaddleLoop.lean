/-
One more loop through a saddle.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.SaddleLegs
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.LoopTime

/-!
# One more loop through a saddle

A function on a closed surface has its peaks on loops through one point.  Two legs lead from a
saddle to this point; together they are one more loop.  The rest of the part where the function is
positive is still joined to its zeros off the loops: from the saddle one goes down on both sides.

## Main results

* `FurtherProofs.ContactClass.IsSaddleLegs.exists_loop`: the new loop.
* `FurtherProofs.ContactClass.IsPositiveSystem.exists_option`: the larger system.
-/

open Set Function Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {h ν : X → ℝ} {Γ : Set X} {c : ℝ} {χ : ℂ → X} {C : ℝ × ℝ → X} {r x₀ : ℝ} {l : Bool → ℝ → X}
  {ℓ : Bool → ℝ} {β : Bool → ℂ}

/-- A curve that agrees near a time with an immersed one is immersed there. -/
theorem immersed_congr {f f' : ℝ → X} {t : ℝ} (he : f =ᶠ[𝓝 t] f')
    (h : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ f' t ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f' t (1 : ℝ) ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ f t ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f t (1 : ℝ) ≠ 0 := by
  refine ⟨h.1.congr_of_eventuallyEq he, ?_⟩
  rw [he.mfderiv_eq]
  exact h.2

/-- An immersed curve with another time is immersed. -/
theorem immersed_time {f : ℝ → X} {φ : ℝ → ℝ} {t v : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ f (φ t) ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f (φ t) (1 : ℝ) ≠ 0)
    (hφ : ContDiffAt ℝ ∞ φ t) (hv : HasDerivAt φ v t) (h0 : v ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t => f (φ t)) t ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t => f (φ t)) t (1 : ℝ) ≠ 0 := by
  refine curve_comp_immersed hf.1 ?_ hφ hv h0
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f (φ t)
  refine (injective_iff_map_eq_zero D).2 fun a ha => ?_
  have h1 : a • D 1 = 0 := by rw [← map_smul, smul_eq_mul, mul_one, ha]
  exact (smul_eq_zero.1 h1).resolve_right hf.2

namespace IsSaddleLegs

/-- The legs go on a little beyond the centre. -/
theorem exists_beyond (hl : IsSaddleLegs ν Γ χ C r x₀ l ℓ β) (hν : Continuous ν)
    (hχ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ χ 0) (hχ0 : 0 < ν (χ 0)) (hβ : ∀ i, β i ≠ 0) :
    ∃ ε > 0, ∀ i, ∀ s ∈ Ioo 0 (ℓ i + ε), (ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (l i) s ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (l i) s (1 : ℝ) ≠ 0) ∧ 0 < ν (l i s) := by
  have hν0 : 0 < ν (C 0) := hl.pos_chart 0 (mem_ball_self (hl.pos_start.trans hl.start_lt))
  suffices key : ∀ i, ∃ ε > 0, ∀ s ∈ Ioo 0 (ℓ i + ε), (ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (l i) s ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (l i) s (1 : ℝ) ≠ 0) ∧ 0 < ν (l i s) by
    obtain ⟨ε, hε, h1⟩ := key false
    obtain ⟨ε', hε', h2⟩ := key true
    exact ⟨min ε ε', lt_min hε hε', Bool.forall_bool.2 ⟨fun s hs => h1 s
      ⟨hs.1, hs.2.trans_le (by gcongr; exact min_le_left _ _)⟩, fun s hs => h2 s
      ⟨hs.1, hs.2.trans_le (by gcongr; exact min_le_right _ _)⟩⟩⟩
  intro i
  obtain ⟨Φ, hΦ0, hχΦ⟩ := id hχ
  have hray : Tendsto (fun s : ℝ => ((s / 3 : ℝ) : ℂ) * β i) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hχν : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Φ.source ∧ 0 < ν (χ z) :=
    (Φ.open_source.eventually_mem hΦ0).and
      ((hν.continuousAt.comp hχ.contMDiffAt.continuousAt).eventually (lt_mem_nhds hχ0))
  obtain ⟨δ, hδ, hδl⟩ := Metric.eventually_nhds_iff_ball.1
    ((hl.apply_end i).eventually_nhds.and (hray.eventually hχν))
  refine ⟨δ, hδ, fun s hs => ?_⟩
  rcases lt_or_ge s (ℓ i) with h0 | h0
  · have h1 := (hl.lt i s ⟨hs.1, h0⟩).1
    exact ⟨hl.immersed i s ⟨hs.1.le, h0.le⟩, (add_nonneg hν0.le (sq_nonneg x₀)).trans_lt h1⟩
  obtain ⟨h1, h2, h3⟩ := hδl (ℓ i - s) (by
    rw [mem_ball_zero_iff, Real.norm_of_nonpos (sub_nonpos.2 h0)]
    linarith [hs.2])
  have h4 : l i =ᶠ[𝓝 s] fun t => χ (((ℓ i - t) / 3 : ℝ) * β i) := by
    have h5 : Tendsto (fun t => ℓ i - t) (𝓝 s) (𝓝 (ℓ i - s)) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    filter_upwards [h5.eventually h1] with t ht
    rwa [sub_sub_cancel] at ht
  refine ⟨immersed_congr h4 ?_, by rwa [h4.self_of_nhds]⟩
  have h5 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ χ (((ℓ i - s) / 3 : ℝ) * β i) := ⟨Φ, h2, hχΦ⟩
  refine curve_comp_immersed (γ := fun t : ℝ => (((ℓ i - t) / 3 : ℝ) : ℂ) * β i)
    (v := ((-1 / 3 : ℝ) : ℂ) * β i) h5.contMDiffAt
    (h5.mfderivToContinuousLinearEquiv (by simp)).injective
    ((Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞ fun t : ℝ => (ℓ i - t) / 3 by
      fun_prop)).mul contDiff_const).contDiffAt ?_ ?_
  · exact ((((hasDerivAt_id s).const_sub (ℓ i)).div_const 3).ofReal_comp).mul_const (β i)
  · exact mul_ne_zero (by norm_num) (hβ i)

/-- **The loop through the saddle.** -/
theorem exists_loop (hl : IsSaddleLegs ν Γ χ C r x₀ l ℓ β) (hν : Continuous ν)
    (hχ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ χ 0) (hχ0 : 0 < ν (χ 0)) (hβ : ∀ i, β i ≠ 0) :
    ∃ γ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ ∧
      (∀ u, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ u (1 : ℝ) ≠ 0) ∧ (∀ u, 0 < ν (γ u)) ∧
      (∀ᶠ u : ℝ in 𝓝 0, γ u = χ (u * β false) ∧ γ (1 - u) = χ (u * β true)) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, γ u ∉ Γ ∧ ν (C 0) ≤ ν (γ u)) ∧ InjOn γ (Ioo 0 1) ∧
      (∀ t, |t| ≤ x₀ → C (t, 0) ∈ γ '' Ioo 0 1) ∧ ∃ u₀ ∈ Ioo (0 : ℝ) 1, γ u₀ = C 0 ∧
        ∀ᶠ u in 𝓝 u₀, ∃ t : ℝ, (t, (0 : ℝ)) ∈ ball (0 : ℝ × ℝ) r ∧ γ u = C (t, 0) := by
  obtain ⟨ε, hε, hbey⟩ := hl.exists_beyond hν hχ hχ0 hβ
  have hx₀ := hl.pos_start
  -- the whole path
  let Λ : ℝ → X := fun t => if t ≤ -x₀ then l false (-t - x₀) else
    if t < x₀ then C (-t, 0) else l true (t - x₀)
  have h₁ : ∀ t ≤ -x₀, Λ t = l false (-t - x₀) := fun t ht => if_pos ht
  have h₂ : ∀ t, -x₀ < t → t < x₀ → Λ t = C (-t, 0) := fun t h1 h2 =>
    (if_neg h1.not_ge).trans (if_pos h2)
  have h₃ : ∀ t, x₀ ≤ t → Λ t = l true (t - x₀) := fun t ht =>
    (if_neg (by linarith)).trans (if_neg ht.not_gt)
  have hmid : ∀ t, |t| ≤ x₀ → Λ =ᶠ[𝓝 t] fun t => C (-t, 0) := fun t ht => by
    have h4 : ∀ᶠ t' in 𝓝 t, t' ≤ -x₀ → l false (-t' - x₀) = C (-t', 0) := by
      rcases (neg_le_of_abs_le ht).eq_or_lt with rfl | h5
      · have h5 : Tendsto (fun t' : ℝ => -t' - x₀) (𝓝 (-x₀)) (𝓝 0) :=
          Continuous.tendsto' (by fun_prop) _ _ (by simp)
        filter_upwards [h5.eventually hl.apply_start] with t' h6 _
        rw [h6.1, add_sub_cancel]
      · filter_upwards [lt_mem_nhds h5] with t' h6 h7 using absurd h7 h6.not_ge
    have h5 : ∀ᶠ t' in 𝓝 t, x₀ ≤ t' → l true (t' - x₀) = C (-t', 0) := by
      rcases (le_of_abs_le ht).eq_or_lt with rfl | h5
      · have h5 : Tendsto (fun t' : ℝ => t' - t) (𝓝 t) (𝓝 0) :=
          Continuous.tendsto' (by fun_prop) _ _ (by simp)
        filter_upwards [h5.eventually hl.apply_start] with t' h6 _
        rw [h6.2, add_sub_cancel]
      · filter_upwards [gt_mem_nhds h5] with t' h6 h7 using absurd h7 h6.not_ge
    filter_upwards [h4, h5] with t' h6 h7
    rcases le_or_gt t' (-x₀) with h8 | h8
    · rw [h₁ t' h8, h6 h8]
    rcases le_or_gt x₀ t' with h9 | h9
    · rw [h₃ t' h9, h7 h9]
    · exact h₂ t' h8 h9
  have hball : ∀ t, |t| ≤ x₀ → (-t, (0 : ℝ)) ∈ ball (0 : ℝ × ℝ) r := fun t ht => by
    rw [← ball_prod_same]
    exact ⟨by simpa using ht.trans_lt hl.start_lt, by simpa using hx₀.trans hl.start_lt⟩
  have himm : ∀ t ∈ Ioo (-(x₀ + ℓ false) - ε) (x₀ + ℓ true + ε),
      (ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ Λ t ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 2) Λ t (1 : ℝ) ≠ 0) ∧
        0 < ν (Λ t) := fun t ht => by
    rcases le_or_gt |t| x₀ with h4 | h4
    · have h5 := hl.isLocalDiffeomorphAt _ (hball t h4)
      refine ⟨immersed_congr (hmid t h4) (curve_comp_immersed (γ := fun t => (-t, (0 : ℝ)))
        (v := (-1, 0)) h5.contMDiffAt (h5.mfderivToContinuousLinearEquiv (by simp)).injective
        (by fun_prop) ((hasDerivAt_id t).neg.prodMk (hasDerivAt_const t 0)) (by simp)), ?_⟩
      rw [(hmid t h4).self_of_nhds]
      exact hl.pos_chart _ (hball t h4)
    rcases lt_abs.1 h4 with h5 | h5
    · have h6 := hbey true (t - x₀) ⟨by linarith, by linarith [ht.2]⟩
      refine ⟨immersed_congr (f' := fun t => l true (t - x₀)) ?_ (immersed_time h6.1 (by fun_prop)
        ((hasDerivAt_id t).sub_const x₀) one_ne_zero), by rw [h₃ t h5.le]; exact h6.2⟩
      filter_upwards [lt_mem_nhds h5] with t' h7 using h₃ t' h7.le
    · have h6 := hbey false (-t - x₀) ⟨by linarith, by linarith [ht.1]⟩
      refine ⟨immersed_congr (f' := fun t => l false (-t - x₀)) ?_ (immersed_time h6.1
        (by fun_prop) ((hasDerivAt_id t).neg.sub_const x₀) (by norm_num)), by
          rw [h₁ t (by linarith)]; exact h6.2⟩
      filter_upwards [gt_mem_nhds (show t < -x₀ by linarith)] with t' h7 using h₁ t' h7.le
  -- its places
  have hreg : ∀ t ∈ Ioo (-(x₀ + ℓ false)) (x₀ + ℓ true),
      (|t| ≤ x₀ ∧ Λ t = C (-t, 0)) ∨ (∃ s ∈ Ioo 0 (ℓ false), t = -s - x₀ ∧ Λ t = l false s) ∨
        ∃ s ∈ Ioo 0 (ℓ true), t = s + x₀ ∧ Λ t = l true s := fun t ht => by
    rcases le_or_gt |t| x₀ with h4 | h4
    · exact Or.inl ⟨h4, (hmid t h4).self_of_nhds⟩
    rcases lt_abs.1 h4 with h5 | h5
    · exact Or.inr (Or.inr ⟨t - x₀, ⟨by linarith, by linarith [ht.2]⟩, by ring, h₃ t h5.le⟩)
    · exact Or.inr (Or.inl ⟨-t - x₀, ⟨by linarith, by linarith [ht.1]⟩, by ring,
        h₁ t (by linarith)⟩)
  have hlow : ∀ t, |t| ≤ x₀ → ν (C (-t, 0)) = ν (C 0) + t ^ 2 ∧ t ^ 2 ≤ x₀ ^ 2 := fun t ht => by
    refine ⟨?_, sq_le_sq' (neg_le_of_abs_le ht) (le_of_abs_le ht)⟩
    rw [hl.apply_chart _ (hball t ht)]
    ring
  have hinj : InjOn Λ (Ioo (-(x₀ + ℓ false)) (x₀ + ℓ true)) := fun t ht t' ht' he => by
    rcases hreg t ht with ⟨h4, h5⟩ | ⟨s, hs, h4, h5⟩ | ⟨s, hs, h4, h5⟩ <;>
    rcases hreg t' ht' with ⟨h4', h5'⟩ | ⟨s', hs', h4', h5'⟩ | ⟨s', hs', h4', h5'⟩ <;>
    rw [h5, h5'] at he
    · have h6 := congrArg Prod.fst (hl.injOn_chart (hball t h4) (hball t' h4') he)
      exact neg_injective h6
    · have h6 := (hl.lt _ s' hs').1
      rw [← he, (hlow t h4).1] at h6
      linarith [(hlow t h4).2]
    · have h6 := (hl.lt _ s' hs').1
      rw [← he, (hlow t h4).1] at h6
      linarith [(hlow t h4).2]
    · have h6 := (hl.lt _ s hs).1
      rw [he, (hlow t' h4').1] at h6
      linarith [(hlow t' h4').2]
    · rw [h4, h4', hl.injOn _ (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hs') he]
    · exact absurd he (hl.ne s hs s' hs')
    · have h6 := (hl.lt _ s hs).1
      rw [he, (hlow t' h4').1] at h6
      linarith [(hlow t' h4').2]
    · exact absurd he.symm (hl.ne s' hs' s hs)
    · rw [h4, h4', hl.injOn _ (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hs') he]
  -- its time
  have hℓ := hl.pos
  obtain ⟨τ, hτ, hτ', hτL, hτe⟩ := exists_loopTime (L := (2 * x₀ + ℓ false + ℓ true) / 2)
    (l := 3) (r := 3) (by linarith [hℓ false, hℓ true]) hε three_pos three_pos
  obtain ⟨K, hK⟩ : ∃ K : ℝ → ℝ, K = fun u => (ℓ true - ℓ false) / 2 + τ u := ⟨_, rfl⟩
  have hKs : ContDiff ℝ ∞ K := hK ▸ contDiff_const.add hτ
  have hKd : ∀ u, HasDerivAt K (deriv τ u) u := fun u =>
    hK ▸ ((hτ.differentiable (by simp)) u).hasDerivAt.const_add _
  have hKm : StrictMono K := strictMono_of_deriv_pos fun u => by
    rw [(hKd u).deriv]
    exact hτ' u
  have hKI : ∀ u, K u ∈ Ioo (-(x₀ + ℓ false) - ε) (x₀ + ℓ true + ε) := fun u => by
    have h4 := abs_lt.1 (hτL u)
    rw [hK]
    exact ⟨by linarith, by linarith⟩
  have hKe : ∀ᶠ u in 𝓝 (0 : ℝ),
      K u = 3 * u - (x₀ + ℓ false) ∧ K (1 - u) = x₀ + ℓ true - 3 * u := by
    filter_upwards [hτe] with u hu
    rw [hK]
    exact ⟨by linarith, by linarith⟩
  have hK0 : K 0 = -(x₀ + ℓ false) := by simpa using hKe.self_of_nhds.1
  have hK1 : K 1 = x₀ + ℓ true := by simpa using hKe.self_of_nhds.2
  have hKu : ∀ u ∈ Ioo (0 : ℝ) 1, K u ∈ Ioo (-(x₀ + ℓ false)) (x₀ + ℓ true) := fun u hu => by
    rw [← hK0, ← hK1]
    exact ⟨hKm hu.1, hKm hu.2⟩
  have hval : ∀ t, |t| ≤ x₀ → ∃ u ∈ Ioo (0 : ℝ) 1, K u = t := fun t ht =>
    intermediate_value_Ioo zero_le_one hKs.continuous.continuousOn (by
      rw [hK0, hK1]
      exact ⟨by linarith [hℓ false, neg_le_of_abs_le ht], by linarith [hℓ true, le_of_abs_le ht]⟩)
  have hγ := fun u => immersed_time (himm (K u) (hKI u)).1 hKs.contDiffAt (hKd u) (hτ' u).ne'
  refine ⟨fun u => Λ (K u), fun u => (hγ u).1, fun u => (hγ u).2, fun u => (himm (K u) (hKI u)).2,
    ?_, fun u hu => ?_, fun u hu v hv he => hKm.injective (hinj (hKu u hu) (hKu v hv) he), ?_, ?_⟩
  · have h4 : Tendsto (fun u : ℝ => 3 * u) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [hKe, h4.eventually (hl.apply_end false), h4.eventually (hl.apply_end true),
      h4.eventually (gt_mem_nhds (hℓ false)), h4.eventually (gt_mem_nhds (hℓ true))]
      with u h5 h6 h7 h8 h9
    rw [mul_div_cancel_left₀ _ three_ne_zero] at h6 h7
    rw [h5.1, h5.2, h₁ _ (by linarith), h₃ _ (by linarith), ← h6, ← h7]
    exact ⟨congrArg _ (by ring), congrArg _ (by ring)⟩
  · rcases hreg _ (hKu u hu) with ⟨h4, h5⟩ | ⟨s, hs, -, h5⟩ | ⟨s, hs, -, h5⟩ <;> simp only [h5]
    · exact ⟨hl.notMem_chart _ (hball _ h4), by rw [(hlow _ h4).1]; linarith [sq_nonneg (K u)]⟩
    · exact ⟨(hl.lt _ s hs).2, by linarith [(hl.lt _ s hs).1, sq_nonneg x₀]⟩
    · exact ⟨(hl.lt _ s hs).2, by linarith [(hl.lt _ s hs).1, sq_nonneg x₀]⟩
  · intro t ht
    obtain ⟨u, hu, he⟩ := hval (-t) (by rwa [abs_neg])
    exact ⟨u, hu, by simp only [he, (hmid (-t) (by rwa [abs_neg])).self_of_nhds, neg_neg]⟩
  · obtain ⟨u₀, hu₀, hu⟩ := hval 0 (by simpa using hx₀.le)
    refine ⟨u₀, hu₀, ?_, ?_⟩
    · show Λ (K u₀) = C 0
      rw [hu, (hmid 0 (by simpa using hx₀.le)).self_of_nhds]
      exact congrArg C (Prod.ext neg_zero rfl)
    · filter_upwards [hKs.continuous.abs.continuousAt.eventually (gt_mem_nhds
        (show |K u₀| < x₀ by rwa [hu, abs_zero]))] with u h4
      exact ⟨-K u, hball _ h4.le, (hmid _ h4.le).self_of_nhds⟩

end IsSaddleLegs

/-- **One more loop.**  A saddle off the loops gives one more loop. -/
theorem IsPositiveSystem.exists_option [IsManifold (𝓡 2) ∞ X] [CompactSpace X] [T2Space X]
    {κ : Type*} [Finite κ] [Nonempty κ] {g : κ → ℝ → X} {w : X} {a : κ × Bool → ℂ}
    {S : κ → ℝ × ℝ → X} (hg : IsPositiveSystem h g w χ a S)
    (hν : IsPeakFunction h (⋃ i, g i '' Icc 0 1) c ν) {q : X} (hq : 0 < h q)
    (hqΓ : q ∉ ⋃ i, g i '' Icc 0 1) (hq0 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ν q = 0) :
    ∃ (γ : ℝ → X) (b : Bool → ℂ) (S' : Option κ → ℝ × ℝ → X),
      IsPositiveSystem h (fun i : Option κ => i.elim γ g) w χ
        (fun p => p.1.elim (b p.2) fun i => a (i, p.2)) S' := by
  obtain ⟨C, r, x₀, l, ℓ, β, hl, rfl, hβ, hβa, hβne⟩ := hg.exists_isSaddleLegs hν hq hqΓ hq0
  have hw : χ 0 = w := by
    obtain ⟨i⟩ := ‹Nonempty κ›
    simpa [hg.apply_zero i] using (hg.apply_ray i).self_of_nhds.1.symm
  have hwΓ : w ∈ ⋃ i, g i '' Icc 0 1 := by
    obtain ⟨i⟩ := ‹Nonempty κ›
    exact mem_iUnion.2 ⟨i, 0, by simp, hg.apply_zero i⟩
  have hνΓ : ∀ i u, 0 < ν (g i u) := fun i u => hν.pos _ (hg.pos i u)
  obtain ⟨γ, hγ, hγ', hγν, hγe, hγΓ, hγi, hγC, u₀, hu₀, hγu₀, hγ₀⟩ := hl.exists_loop hν.continuous
    hg.isLocalDiffeomorphAt_star (by
      rw [hw]
      obtain ⟨i⟩ := ‹Nonempty κ›
      exact hg.apply_zero i ▸ hνΓ i 0) fun i h0 => by simpa [h0] using hβ i
  have hγ0 : γ 0 = w := by simpa [hw] using hγe.self_of_nhds.1
  have hγ1 : γ 1 = w := by simpa [hw] using hγe.self_of_nhds.2
  have hγend : ∀ v ∈ Icc (0 : ℝ) 1, v ∉ Ioo (0 : ℝ) 1 → γ v = w := fun v hv h1 => by
    rcases hv.1.eq_or_lt with rfl | h2
    · exact hγ0
    rcases hv.2.eq_or_lt with rfl | h3
    exacts [hγ1, absurd ⟨h2, h3⟩ h1]
  obtain ⟨S₀, hS₀, hS₀γ⟩ := exists_stripAlong (c := γ) (t := 1 / 2)
    (Eventually.of_forall fun u => hγ u) (hγ' _)
  have hsys : IsLoopSystem (E := EuclideanSpace ℝ (Fin 2)) (fun i : Option κ => i.elim γ g) w χ
      (fun p => p.1.elim (β p.2) fun i => a (i, p.2)) fun i => i.elim S₀ S :=
    { contMDiff := Option.rec hγ hg.contMDiff
      mfderiv_ne_zero := Option.rec hγ' hg.mfderiv_ne_zero
      apply_zero := Option.rec hγ0 hg.apply_zero
      apply_one := Option.rec hγ1 hg.apply_one
      eq_of_eq := fun i k u hu v hv he => by
        obtain _ | i := i <;> obtain _ | k := k <;>
          simp only [Option.elim_none, Option.elim_some] at he
        · refine ⟨rfl, ?_⟩
          by_cases h1 : v ∈ Ioo (0 : ℝ) 1
          · exact hγi hu h1 he
          · exact absurd (he ▸ hγend v hv h1 ▸ hwΓ) (hγΓ u hu).1
        · exact absurd (he ▸ mem_iUnion.2 ⟨k, v, hv, rfl⟩) (hγΓ u hu).1
        · by_cases h1 : v ∈ Ioo (0 : ℝ) 1
          · exact absurd (he ▸ mem_iUnion.2 ⟨i, u, Ioo_subset_Icc_self hu, rfl⟩) (hγΓ v h1).1
          · exact absurd (he.trans (hγend v hv h1)) (hg.apply_ne hu)
        · exact (hg.eq_of_eq i k u hu v hv he).imp_left (congrArg some)
      isLocalDiffeomorphAt_star := hg.isLocalDiffeomorphAt_star
      injective_ray := fun p p' he => by
        obtain ⟨_ | i, b⟩ := p <;> obtain ⟨_ | k, b'⟩ := p' <;>
          simp only [Option.elim_none, Option.elim_some] at he
        · cases b <;> cases b'
          exacts [rfl, absurd he hβne, absurd he.symm hβne, rfl]
        · exact absurd ⟨_, he.symm⟩ (hβa b)
        · exact absurd ⟨_, he⟩ (hβa b')
        · have h1 := hg.injective_ray he
          simp only [Prod.mk.injEq] at h1 ⊢
          exact h1.imp_left (congrArg some)
      norm_ray := fun p => by
        obtain ⟨_ | i, b⟩ := p
        exacts [hβ b, hg.norm_ray (i, b)]
      apply_ray := Option.rec hγe hg.apply_ray
      isLocalDiffeomorphAt_strip := Option.rec hS₀ hg.isLocalDiffeomorphAt_strip
      exists_apply_half := Option.rec ⟨1, one_pos, hS₀γ.mono fun u hu => by
        rw [one_mul]
        exact hu.symm⟩
        hg.exists_apply_half }
  refine ⟨γ, β, _, { toIsLoopSystem := hsys, pos := ?_, exists_reaching := fun x hx hxΓ => ?_ }⟩
  · exact Option.rec (fun u => (hν.pos_iff _).1 (hγν u)) hg.pos
  -- the rest is joined to the zeros
  have : LocallyConnectedSpace X :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  set Γ := ⋃ i, g i '' Icc 0 1
  obtain ⟨Γ', hΓ'⟩ : ∃ Γ', Γ' = ⋃ i : Option κ, (i.elim γ g) '' Icc 0 1 := ⟨_, rfl⟩
  have hmem : ∀ y, y ∈ Γ' ↔ y ∈ Γ ∨ y ∈ γ '' Ioo 0 1 := fun y => by
    rw [hΓ', mem_iUnion, Option.exists]
    refine ⟨fun h1 => h1.elim ?_ fun h1 => Or.inl (mem_iUnion.2 h1), fun h1 => h1.elim
      (fun h1 => Or.inr (mem_iUnion.1 h1)) fun h1 => Or.inl (image_mono Ioo_subset_Icc_self h1)⟩
    rintro ⟨u, hu, rfl⟩
    change γ u ∈ Γ ∨ γ u ∈ γ '' Ioo 0 1
    by_cases h2 : u ∈ Ioo (0 : ℝ) 1
    exacts [Or.inr ⟨u, h2, rfl⟩, Or.inl ((hγend u hu h2).symm ▸ hwΓ)]
  have hνΓ' : ∀ y ∈ Γ', 0 < ν y := fun y hy => by
    rcases (hmem y).1 hy with h1 | ⟨u, -, rfl⟩
    · obtain ⟨i, u, -, rfl⟩ := mem_iUnion.1 h1
      exact hνΓ i u
    · exact hγν u
  have hΓc : IsClosed Γ' := hΓ' ▸ isClosed_iUnion_of_finite fun i =>
    (isCompact_Icc.image (hsys.contMDiff i).continuous).isClosed
  rw [← hΓ'] at hxΓ ⊢
  have hO : IsOpen {y | 0 < ν y} := isOpen_lt continuous_const hν.continuous
  have hW : IsOpen ({y | 0 < ν y} \ Γ') := hO.sdiff hΓc
  have hxW : x ∈ {y | 0 < ν y} \ Γ' := ⟨hν.pos x hx, hxΓ⟩
  have hzero : ∀ y, 0 ≤ ν y → 0 ≤ h y ∧ (ν y = 0 → h y = 0) := fun y hy => by
    rcases lt_or_ge 0 (h y) with h1 | h1
    · exact ⟨h1.le, fun h2 => absurd h2 (hν.pos y h1).ne'⟩
    · have h2 := (hν.eventuallyEq y h1).self_of_nhds
      exact ⟨h2 ▸ hy, fun h3 => h2 ▸ h3⟩
  obtain ⟨D, hD⟩ : ∃ D, D = connectedComponentIn ({y | 0 < ν y} \ Γ') x := ⟨_, rfl⟩
  have hDo : IsOpen D := hD ▸ hW.connectedComponentIn
  have hDW : D ⊆ {y | 0 < ν y} \ Γ' := hD ▸ connectedComponentIn_subset _ _
  have hDc : IsPreconnected D := hD ▸ isPreconnected_connectedComponentIn
  have hxD : x ∈ D := hD ▸ mem_connectedComponentIn hxW
  have hDcl : ∀ y ∈ closure D, 0 < ν y → y ∉ Γ' → y ∈ D := fun y hy h1 h2 => by
    rw [hD] at hy ⊢
    exact mem_connectedComponentIn_of_mem_closure hy ⟨h1, h2⟩ hxW
  have hD0 : ∀ y ∈ closure D, 0 ≤ ν y := fun y hy =>
    closure_minimal (fun z hz => (hDW hz).1.le) (isClosed_le continuous_const hν.continuous) hy
  by_cases hz : ∃ y ∈ closure D, ν y = 0
  · obtain ⟨y, hy, hy0⟩ := hz
    refine ⟨insert y D, insert_subset ⟨(hzero y hy0.ge).1, fun h1 => (hνΓ' y h1).ne' hy0⟩
      fun z hz => ⟨(hzero z (hDW hz).1.le).1, (hDW hz).2⟩, hDc.subset_closure (subset_insert y D)
        (insert_subset hy subset_closure), mem_insert_of_mem _ hxD, y, mem_insert _ _,
        (hzero y hy0.ge).2 hy0⟩
  have hDpos : ∀ y ∈ closure D, 0 < ν y := fun y hy =>
    (hD0 y hy).lt_of_ne' fun h1 => hz ⟨y, hy, h1⟩
  exfalso
  by_cases hmeet : (closure D ∩ γ '' Ioo 0 1).Nonempty
  · -- from the saddle one goes down, but there are no valleys
    have hγO : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∈ {y | 0 < ν y} ∩ Γ' := fun u hu =>
      ⟨hγν u, (hmem _).2 (Or.inr ⟨u, hu, rfl⟩)⟩
    have hbr : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ V ∈ 𝓝 u, ∀ᶠ z in 𝓝 (γ u), z ∈ Γ' → ∃ s ∈ V, z = γ s :=
      fun u hu V hV => hΓ' ▸ hsys.eventually_branch (i := none) hu hV
    have hq0 : C 0 ∈ closure D := by
      rw [hD] at hmeet ⊢
      exact hγu₀ ▸ image_subset_closure_of_arc hO isPreconnected_Ioo isOpen_Ioo
        (fun u _ => ⟨hγ u, hγ' u⟩) hγO hbr hmeet (mem_image_of_mem γ hu₀)
    obtain ⟨y₁, hy₁, hνy₁⟩ : ∃ y ∈ D, ν y < ν (C 0) := by
      have h0r : (0 : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) r :=
        mem_ball_self (hl.pos_start.trans hl.start_lt)
      obtain ⟨Φ, hΦ0, hCΦ⟩ := id (hl.isLocalDiffeomorphAt 0 h0r)
      have h1 := hbr u₀ hu₀ _ hγ₀
      rw [hγu₀] at h1
      obtain ⟨ρ₁, hρ₁, hρC⟩ := Metric.eventually_nhds_iff_ball.1
        (((hl.isLocalDiffeomorphAt 0 h0r).contMDiffAt.continuousAt.eventually h1).and
          (Φ.open_source.eventually_mem hΦ0))
      obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = min ρ₁ x₀ := ⟨_, rfl⟩
      have hρ0 : 0 < ρ := hρ ▸ lt_min hρ₁ hl.pos_start
      have hρr : ball (0 : ℝ × ℝ) ρ ⊆ ball 0 r :=
        ball_subset_ball (hρ ▸ (min_le_right _ _).trans hl.start_lt.le)
      have hρ1 : ball (0 : ℝ × ℝ) ρ ⊆ ball 0 ρ₁ := ball_subset_ball (hρ ▸ min_le_left _ _)
      have hρΓ : ∀ p ∈ ball (0 : ℝ × ℝ) ρ, C p ∈ Γ' → p.2 = 0 := fun p hp hpΓ => by
        obtain ⟨s, ⟨t, ht, hs⟩, he⟩ := (hρC p (hρ1 hp)).1 hpΓ
        exact congrArg Prod.snd (hl.injOn_chart (hρr hp) ht (he.trans hs))
      obtain ⟨p, hp, hpD⟩ : ∃ p ∈ ball (0 : ℝ × ℝ) ρ, C p ∈ D := by
        have h2 : Φ '' ball 0 ρ ∈ 𝓝 (C 0) := by
          rw [hCΦ hΦ0]
          exact Φ.toOpenPartialHomeomorph.image_mem_nhds hΦ0 (ball_mem_nhds _ hρ0)
        obtain ⟨_, ⟨p, hp, rfl⟩, hpD⟩ := mem_closure_iff_nhds.1 hq0 _ h2
        exact ⟨p, hp, by rwa [hCΦ (hρC p (hρ1 hp)).2]⟩
      have hp' := hp
      rw [← ball_prod_same] at hp'
      have hp0 : p.2 ≠ 0 := fun h2 => by
        have h3 := hγC p.1 ((le_of_lt (by simpa using hp'.1)).trans (hρ ▸ min_le_right _ _))
        rw [show (p.1, (0 : ℝ)) = p from Prod.ext rfl h2.symm] at h3
        exact (hDW hpD).2 ((hmem _).2 (Or.inr h3))
      obtain ⟨J, hJ, hpJ, hJρ, hJ0⟩ : ∃ J : Set ℝ, IsPreconnected J ∧ p.2 ∈ J ∧ J ⊆ ball 0 ρ ∧
          (0 : ℝ) ∉ J := by
        have h3 := hp'.2
        rw [Prod.snd_zero, Real.ball_eq_Ioo, zero_sub, zero_add] at h3
        rw [Real.ball_eq_Ioo, zero_sub, zero_add]
        rcases lt_or_gt_of_ne hp0 with h2 | h2
        · exact ⟨Ioo (-ρ) 0, isPreconnected_Ioo, ⟨h3.1, h2⟩, Ioo_subset_Ioo_right hρ0.le,
            fun h => lt_irrefl _ h.2⟩
        · exact ⟨Ioo 0 ρ, isPreconnected_Ioo, ⟨h2, h3.2⟩, Ioo_subset_Ioo_left (neg_nonpos.2 hρ0.le),
            fun h => lt_irrefl _ h.1⟩
      have hHρ : ball (0 : ℝ) ρ ×ˢ J ⊆ ball (0 : ℝ × ℝ) ρ := by
        rw [← ball_prod_same]
        exact prod_mono subset_rfl hJρ
      have h2 : C '' (ball (0 : ℝ) ρ ×ˢ J) ⊆ D := by
        have h3 := (((convex_ball (0 : ℝ) ρ).isPreconnected.prod hJ).image C fun p hp =>
          (hl.isLocalDiffeomorphAt p
            (hρr (hHρ hp))).contMDiffAt.continuousAt.continuousWithinAt).subset_connectedComponentIn
              (mem_image_of_mem C (show p ∈ _ from ⟨hp'.1, hpJ⟩))
              (F := {y | 0 < ν y} \ Γ') (by
                rintro _ ⟨p, hp, rfl⟩
                exact ⟨hl.pos_chart p (hρr (hHρ hp)), fun h4 => hJ0 (hρΓ p (hHρ hp) h4 ▸ hp.2)⟩)
        rw [hD] at hpD ⊢
        rwa [← connectedComponentIn_eq hpD] at h3
      have h3 : ((0 : ℝ), p.2) ∈ ball (0 : ℝ) ρ ×ˢ J := ⟨mem_ball_self hρ0, hpJ⟩
      refine ⟨_, h2 (mem_image_of_mem C h3), ?_⟩
      rw [hl.apply_chart _ (hρr (hHρ h3))]
      have h4 : 0 < p.2 ^ 2 := sq_pos_iff.2 hp0
      simp only
      linarith
    obtain ⟨y, hy, hmin⟩ := isClosed_closure.isCompact.exists_isMinOn (s := closure D)
      ⟨x, subset_closure hxD⟩ hν.continuous.continuousOn
    have hνy : ν y < ν (C 0) := (hmin (subset_closure hy₁)).trans_lt hνy₁
    have hyΓ : y ∉ Γ' := fun h1 => by
      rcases (hmem y).1 h1 with h2 | ⟨u, hu, rfl⟩
      · rw [(hν.eq_iff y).2 h2] at hνy
        exact hνy.not_ge (hν.le _)
      · exact hνy.not_ge (hγΓ u hu).2
    refine hν.not_isLocalExtr ((hν.pos_iff y).1 (hDpos y hy)) (fun h1 => hyΓ ((hmem y).2
      (Or.inl h1))) (Or.inl ?_)
    filter_upwards [hDo.mem_nhds (hDcl y hy (hDpos y hy) hyΓ)] with z hz using
      hmin (subset_closure hz)
  · -- the component is one of the old complement
    obtain ⟨K, hK, hKc, hxK, y, hyK, hy0⟩ := hg.exists_reaching x hx fun h1 => hxΓ
      ((hmem x).2 (Or.inl h1))
    have h1 : K ⊆ D := hKc.subset_of_closure_inter_subset hDo ⟨x, hxK, hxD⟩ fun z hz =>
      hDcl z hz.1 (hDpos z hz.1) fun h2 => ((hmem z).1 h2).elim (hK hz.2).2 fun h3 =>
        hmeet ⟨z, hz.1, h3⟩
    exact ((hν.pos_iff y).1 (hDW (h1 hyK)).1).ne' hy0

end FurtherProofs.ContactClass
