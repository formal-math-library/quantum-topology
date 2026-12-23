/-
The flow of the field of a stack straightens the lines.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.StackField
import Canon.Lemmas.Analysis.BoundedFlow

/-!
# Straightening the lines of a stack

Every trajectory of the field of a stack meets a low level exactly once: backwards it leaves each
layer in bounded time, since the height of the layer falls at a positive rate.  The flow from that
level is a diffeomorphism of space, fixed near the side, that carries vertical lines to the
segments of the lines between the outer discs, and only their points between these discs.

## Main result

* `FloerLinks.GrigsbyNi.IsLayerStack.exists_straightening`
-/

open Set Metric Topology Filter Function
open scoped ContDiff Manifold NNReal

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

/-- A function that crosses a value only upwards stays above it. -/
theorem lt_of_upcrossing {f f' : ℝ → ℝ} {τ : ℝ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (hpos : ∀ s, f s = τ → 0 < f' s) {s₀ : ℝ} (h₀ : τ ≤ f s₀) {s : ℝ} (hs : s₀ < s) : τ < f s := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun s => (hf s).continuousAt
  by_contra hle
  -- the first time after `s₀` at which the value is reached
  obtain ⟨v, hv0, hv, hvs⟩ : ∃ v, s₀ < v ∧ τ < f v ∧ v < s := by
    rcases h₀.lt_or_eq with h1 | h1
    · obtain ⟨v, hv⟩ := ((((hc.tendsto s₀).eventually (eventually_gt_nhds h1)).and
        (eventually_lt_nhds hs)).filter_mono nhdsWithin_le_nhds |>.and
        (eventually_mem_nhdsWithin (s := Ioi s₀))).exists
      exact ⟨v, hv.2, hv.1.1, hv.1.2⟩
    · have h2 := ((hasDerivAt_iff_tendsto_slope.1 (hf s₀)).eventually
        (eventually_gt_nhds (hpos s₀ h1.symm))).filter_mono
        (nhdsWithin_mono s₀ (s := Ioi s₀) fun t (ht : s₀ < t) => ne_of_gt ht)
      obtain ⟨v, hv⟩ := ((h2.and ((eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds)).and
        (eventually_mem_nhdsWithin (s := Ioi s₀))).exists
      obtain ⟨⟨hv1, hv2⟩, hv3 : s₀ < v⟩ := hv
      rw [slope_def_field, ← h1, lt_div_iff₀ (sub_pos.2 hv3)] at hv1
      exact ⟨v, hv3, by linarith, hv2⟩
  set A := Icc v s ∩ f ⁻¹' Iic τ
  have hA : IsCompact A := isCompact_Icc.inter_right (isClosed_Iic.preimage hc)
  obtain ⟨a, ha, hmin⟩ := hA.exists_isMinOn ⟨s, right_mem_Icc.2 hvs.le, not_lt.1 hle⟩
    continuousOn_id
  have hav : v < a := ha.1.1.lt_of_ne fun e => hv.not_ge (e ▸ ha.2)
  obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc' hav.le hc.continuousOn
    (show τ ∈ Icc (f a) (f v) from ⟨ha.2, hv.le⟩)
  have hwa : a ≤ w := hmin ⟨⟨hw.1, hw.2.trans ha.1.2⟩, hwe.le⟩
  obtain rfl : w = a := le_antisymm hw.2 hwa
  have h2 := ((hasDerivAt_iff_tendsto_slope.1 (hf w)).eventually
    (eventually_gt_nhds (hpos w hwe))).filter_mono
    (nhdsWithin_mono w (s := Iio w) fun t (ht : t < w) => ne_of_lt ht)
  obtain ⟨x, hx⟩ := ((h2.and ((eventually_gt_nhds hav).filter_mono nhdsWithin_le_nhds)).and
    (eventually_mem_nhdsWithin (s := Iio w))).exists
  obtain ⟨⟨hx1, hx2⟩, hx3 : x < w⟩ := hx
  rw [slope_def_field, hwe, lt_div_iff_of_neg (sub_neg.2 hx3)] at hx1
  exact absurd (hmin ⟨⟨hx2.le, hx3.le.trans ha.1.2⟩, show f x ≤ τ by linarith⟩ : w ≤ x) hx3.not_ge

/-- A value crossed only upwards is taken once. -/
theorem eq_of_upcrossing {f f' : ℝ → ℝ} {τ : ℝ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (hpos : ∀ s, f s = τ → 0 < f' s) {a b : ℝ} (ha : f a = τ) (hb : f b = τ) : a = b :=
  le_antisymm (not_lt.1 fun h => (lt_of_upcrossing hf hpos hb.ge h).ne' ha)
    (not_lt.1 fun h => (lt_of_upcrossing hf hpos ha.ge h).ne' hb)

/-- A function cannot stay above a bound while it falls at a positive rate for all past times. -/
theorem false_of_rate {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) {L c : ℝ} (hc : 0 < c)
    (hb : ∀ s ≤ 0, L ≤ f s) (hrate : ∀ s ≤ 0, c ≤ f' s) : False := by
  set T := (f 0 - L + 1) / c
  have hT : 0 < T := div_pos (by linarith [hb 0 le_rfl]) hc
  have h1 := (convex_Iic (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv
    (continuous_iff_continuousAt.2 fun s => (hf s).continuousAt).continuousOn
    (fun s _ => (hf s).differentiableAt.differentiableWithinAt)
    (fun s hs => (hf s).deriv.symm ▸ hrate s (le_of_lt (by simpa using hs)))
    (-T) (by simp; linarith) 0 self_mem_Iic (by linarith)
  have h2 : c * (0 - -T) = f 0 - L + 1 := by
    simp only [zero_sub, neg_neg, T]
    rw [mul_div_cancel₀ _ hc.ne']
  linarith [hb (-T) (by linarith)]

/-- A continuous function positive on a closed set in a compact box has a positive lower bound
there. -/
theorem exists_rate {K A : Set (ℂ × ℝ)} (hK : IsCompact K) (hA : IsClosed A) {f : ℂ × ℝ → ℝ}
    (hf : Continuous f) (hpos : ∀ p ∈ A, 0 < f p) : ∃ c > 0, ∀ p ∈ K ∩ A, c ≤ f p := by
  rcases (K ∩ A).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun p hp => by simp [he] at hp⟩
  obtain ⟨q, hq, hmin⟩ := (hK.inter_right hA).exists_isMinOn hne hf.continuousOn
  exact ⟨f q, hpos q hq.2, fun p hp => hmin hp⟩

namespace IsStackField

variable {ι : Type*} {γ : ι → ℝ → ℂ × ℝ} {τ : ℕ → ℝ} {D : ℕ → ℂ → ℂ × ℝ} {N : ℕ}
  {G : ℕ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {F : ℕ → ℂ × ℝ → ℝ} {ρ M : ℝ} {X : ℂ × ℝ → ℂ × ℝ}
  (hX : IsStackField γ τ D N G F ρ M X)

include hX in
/-- The field has a global smooth flow. -/
theorem exists_flow : ∃ Θ : ℝ → ℂ × ℝ → ℂ × ℝ, ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℝ) => Θ p.1 p.2) ∧
    (∀ x, Θ 0 x = x) ∧ (∀ t x, HasDerivAt (fun s => Θ s x) (X (Θ t x)) t) ∧
    (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧ ∃ L : ℝ≥0, LipschitzWith L X := by
  set V : ℂ × ℝ → ℂ × ℝ := fun x => X x - (0, 1)
  have hV : HasCompactSupport V := by
    refine HasCompactSupport.intro ((isCompact_closedBall (0 : ℂ) ρ).prod
      (isCompact_Icc (a := -M) (b := M))) fun x hx => ?_
    rw [mem_prod, mem_closedBall_zero_iff, mem_Icc, ← abs_le, not_and_or, not_le, not_le] at hx
    simp [V, hX.vertical x (hx.imp le_of_lt le_of_lt)]
  have hVs : ContDiff ℝ ∞ V := hX.contDiff.sub contDiff_const
  obtain ⟨L, hL⟩ := hVs.lipschitzWith_of_hasCompactSupport hV (by simp)
  obtain ⟨C, hC⟩ := hV.exists_bound_of_continuous hVs.continuous
  have hLX : LipschitzWith L X := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [V, dist_eq_norm] using hL.dist_le_mul x y
  obtain ⟨Θ, h1, h2, h3, h4⟩ := SmoothFlow.exists_contDiff_flow_of_bounded hX.contDiff hLX
    (C := (|C| + 1).toNNReal) fun x => by
      rw [Real.coe_toNNReal _ (by positivity)]
      have h1 := norm_add_le (V x) ((0 : ℂ), (1 : ℝ))
      simp only [V, sub_add_cancel] at h1
      have h2 : ‖((0 : ℂ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      linarith [hC x, le_abs_self C]
  exact ⟨Θ, h1, h2, h3, h4, L, hLX⟩

include hX in
/-- A vertical segment in the vertical zone is a piece of trajectory. -/
theorem flow_vertical {Θ : ℝ → ℂ × ℝ → ℂ × ℝ} (hΘ0 : ∀ x, Θ 0 x = x)
    (hΘ : ∀ t x, HasDerivAt (fun s => Θ s x) (X (Θ t x)) t)
    (hadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)) {L : ℝ≥0} (hL : LipschitzWith L X) {z : ℂ}
    {a b : ℝ} (hzone : ∀ t ∈ uIcc a b, ρ ≤ ‖z‖ ∨ M ≤ |t|) : Θ (b - a) (z, a) = (z, b) := by
  have key : ∀ a b, a ≤ b → (∀ t ∈ Icc a b, ρ ≤ ‖z‖ ∨ M ≤ |t|) → Θ (b - a) (z, a) = (z, b) := by
    intro a b hab hz
    have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ((z, a + s) : ℂ × ℝ)) (0, 1) s := fun s =>
      (hasDerivAt_const s z).prodMk ((hasDerivAt_id' s).const_add a)
    have hΘc : Continuous fun s => Θ s (z, a) :=
      continuous_iff_continuousAt.2 fun s => (hΘ s (z, a)).continuousAt
    have := ODE_solution_unique_of_mem_Icc_right (v := fun _ => X) (s := fun _ => univ) (K := L)
      (fun _ _ => hL.lipschitzOnWith) hΘc.continuousOn
      (fun s _ => (hΘ s (z, a)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (g := fun s => (z, a + s)) (by fun_prop)
      (fun s hs => by
        rw [hX.vertical (z, a + s) (hz (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
        exact (hline s).hasDerivWithinAt)
      (fun _ _ => mem_univ _) (a := 0) (b := b - a) (by simp [hΘ0]) (right_mem_Icc.2 (by linarith))
    simpa using this
  rcases le_total a b with hab | hab
  · exact key a b hab fun t ht => hzone t (uIcc_of_le hab ▸ ht)
  · rw [← key b a hab fun t ht => hzone t (uIcc_of_ge hab ▸ ht), ← hadd,
      show b - a + (a - b) = 0 by ring, hΘ0]

include hX in
/-- **Every trajectory reaches a low level.** -/
theorem exists_reach {Θ : ℝ → ℂ × ℝ → ℂ × ℝ} (hΘ0 : ∀ x, Θ 0 x = x)
    (hΘ : ∀ t x, HasDerivAt (fun s => Θ s x) (X (Θ t x)) t)
    (hadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)) {L : ℝ≥0} (hL : LipschitzWith L X) {b : ℝ}
    (hb : b ≤ -M) (p : ℂ × ℝ) : ∃ s, (Θ s p).2 = b := by
  have hM : 0 < M := (abs_nonneg _).trans_lt (hX.level_lt 0 (Nat.zero_le N))
  -- near the side trajectories are vertical, so the others stay inside
  have hside : ∀ q : ℂ × ℝ, ρ ≤ ‖q.1‖ → ∀ t, Θ t q = (q.1, q.2 + t) := fun q hq t => by
    have := hX.flow_vertical hΘ0 hΘ hadd hL (z := q.1) (a := q.2) (b := q.2 + t)
      fun _ _ => Or.inl hq
    rwa [add_sub_cancel_left] at this
  rcases le_or_gt ρ ‖p.1‖ with hp | hp
  · exact ⟨b - p.2, by simp [hside p hp]⟩
  have hin : ∀ q : ℂ × ℝ, ‖q.1‖ < ρ → ∀ t, ‖(Θ t q).1‖ < ρ := fun q hq t => by
    by_contra hc
    have h1 := hside (Θ t q) (not_lt.1 hc) (-t)
    rw [← hadd, neg_add_cancel, hΘ0] at h1
    have h2 := congrArg Prod.fst h1
    simp only at h2
    exact hc (h2 ▸ hq)
  have hd : ∀ (f : ℂ × ℝ → ℝ), ContDiff ℝ ∞ f → ∀ q s,
      HasDerivAt (fun r => f (Θ r q)) (fderiv ℝ f (Θ s q) (X (Θ s q))) s := fun f hf q s =>
    (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hΘ s q)
  have hgd : ∀ j q s, HasDerivAt (fun r => flatHeight (G j) (Θ r q))
      (fderiv ℝ (flatHeight (G j)) (Θ s q) (X (Θ s q))) s := fun j =>
    hd _ (contDiff_flatHeight _)
  set box := closedBall (0 : ℂ) ρ ×ˢ Icc (-M) M
  have hbox : IsCompact box := (isCompact_closedBall _ _).prod isCompact_Icc
  have hcont : ∀ f : ℂ × ℝ → ℝ, ContDiff ℝ ∞ f → Continuous fun q => fderiv ℝ f q (X q) :=
    fun f hf => (hf.continuous_fderiv (by simp)).clm_apply hX.contDiff.continuous
  have hgc : ∀ j, Continuous (flatHeight (G j)) := fun j => (contDiff_flatHeight _).continuous
  -- below the bottom disc
  have low : ∀ q : ℂ × ℝ, ‖q.1‖ < ρ → flatHeight (G 0) q ≤ τ 0 → ∃ s, (Θ s q).2 = b := by
    intro q hq hq0
    by_contra hne
    push Not at hne
    have hlow : ∀ s, (Θ s q).2 > -M := fun s => by
      by_contra hs
      refine hne (b - (Θ s q).2 + s) ?_
      rw [hadd, show Θ s q = ((Θ s q).1, (Θ s q).2) from rfl,
        hX.flow_vertical hΘ0 hΘ hadd hL fun t ht => Or.inr (le_abs.2 (Or.inr ?_))]
      have h1 := ht.2
      rw [le_max_iff] at h1
      rcases h1 with h1 | h1 <;> linarith [not_lt.1 hs]
    have hbelow : ∀ s ≤ 0, flatHeight (G 0) (Θ s q) ≤ τ 0 := fun s hs => by
      rcases hs.lt_or_eq with h1 | h1
      · refine (not_lt.1 fun h2 => ?_)
        have := lt_of_upcrossing (hgd 0 q)
          (fun r hr => hX.disc 0 (Nat.zero_le N) _ hr) h2.le h1
        simp only [hΘ0] at this
        exact this.not_ge hq0
      · rw [h1, hΘ0]; exact hq0
    have hmem : ∀ s ≤ 0, Θ s q ∈ box := fun s hs => by
      refine ⟨mem_closedBall_zero_iff.2 (hin q hq s).le, (hlow s).le, not_lt.1 fun h1 => ?_⟩
      have h2 := hX.flat 0 (Nat.zero_le N) (Θ s q) (Or.inr (le_abs.2 (Or.inl h1.le)))
      have h3 := hbelow s hs
      rw [h2] at h3
      linarith [(abs_lt.1 (hX.level_lt 0 (Nat.zero_le N))).2]
    obtain ⟨c, hc, hrate⟩ := exists_rate hbox (isClosed_le (hgc 0) continuous_const)
      (hcont _ (contDiff_flatHeight (G 0))) hX.bottom
    obtain ⟨B, hB⟩ := (hbox.image (hgc 0)).isBounded.exists_norm_le
    exact false_of_rate (hgd 0 q) hc
      (fun s hs => (abs_le.1 (hB _ ⟨_, hmem s hs, rfl⟩)).1)
      fun s hs => hrate _ ⟨hmem s hs, hbelow s hs⟩
  -- below a disc
  have desc : ∀ j ≤ N, ∀ q : ℂ × ℝ, ‖q.1‖ < ρ → flatHeight (G j) q ≤ τ j →
      ∃ s, (Θ s q).2 = b := by
    intro j
    induction j with
    | zero => exact fun _ => low
    | succ k ih =>
      intro hk q hq hqk
      by_cases hdown : ∃ s ≤ 0, flatHeight (G k) (Θ s q) ≤ τ k
      · obtain ⟨s, -, hs⟩ := hdown
        obtain ⟨r, hr⟩ := ih (by omega) (Θ s q) (hin q hq s) hs
        exact ⟨r + s, by rw [hadd, hr]⟩
      push Not at hdown
      have hbelow : ∀ s ≤ 0, flatHeight (G (k + 1)) (Θ s q) ≤ τ (k + 1) := fun s hs => by
        rcases hs.lt_or_eq with h1 | h1
        · refine (not_lt.1 fun h2 => ?_)
          have := lt_of_upcrossing (hgd (k + 1) q) (fun r hr => hX.disc (k + 1) hk _ hr) h2.le h1
          simp only [hΘ0] at this
          exact this.not_ge hqk
        · rw [h1, hΘ0]; exact hqk
      have hcyl : ∀ s, ‖(Θ s q).1‖ ≤ 1 := fun s => ((hin q hq s).trans hX.rho_lt).le
      have hmem : ∀ s ≤ 0, Θ s q ∈ box := fun s hs => by
        refine ⟨mem_closedBall_zero_iff.2 (hin q hq s).le, ?_, ?_⟩ <;> by_contra h1
        · have h2 := hdown s hs
          rw [hX.flat k (by omega) _ (Or.inr (le_abs.2 (Or.inr (by linarith [not_le.1 h1]))))] at h2
          linarith [(abs_lt.1 (hX.level_lt k (by omega))).1, not_le.1 h1]
        · have h2 := hbelow s hs
          rw [hX.flat (k + 1) hk _ (Or.inr (le_abs.2 (Or.inl (not_le.1 h1).le)))] at h2
          linarith [(abs_lt.1 (hX.level_lt (k + 1) hk)).2, not_le.1 h1]
      set A := {p : ℂ × ℝ | ‖p.1‖ ≤ 1 ∧ τ k ≤ flatHeight (G k) p ∧
        flatHeight (G (k + 1)) p ≤ τ (k + 1)}
      obtain ⟨c, hc, hrate⟩ := exists_rate (A := A) hbox
        ((isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
          ((isClosed_le continuous_const (hgc k)).inter (isClosed_le (hgc (k + 1)) continuous_const)))
        (hcont _ (hX.contDiff_height k hk))
        fun p hp => hX.layer k hk p hp.1 hp.2.1 hp.2.2
      exact (false_of_rate (hd _ (hX.contDiff_height k hk) q) hc
        (fun s hs => (hX.height_mem k hk _ (hcyl s) (hdown s hs).le (hbelow s hs)).1)
        fun s hs => hrate _ ⟨hmem s hs, hcyl s, (hdown s hs).le, hbelow s hs⟩).elim
  by_cases hdown : ∃ s ≤ 0, flatHeight (G N) (Θ s p) ≤ τ N
  · obtain ⟨s, -, hs⟩ := hdown
    obtain ⟨r, hr⟩ := desc N le_rfl (Θ s p) (hin p hp s) hs
    exact ⟨r + s, by rw [hadd, hr]⟩
  push Not at hdown
  -- above the top disc the rate is bounded below also far up
  obtain ⟨c, hc, hrate⟩ := exists_rate hbox (isClosed_le continuous_const (hgc N))
    (hcont _ (contDiff_flatHeight (G N))) hX.top
  refine (false_of_rate (hgd N p) (lt_min hc one_pos) (fun s hs => (hdown s hs).le)
    fun s hs => ?_).elim
  rcases le_or_gt |(Θ s p).2| M with h1 | h1
  · exact (min_le_left _ _).trans (hrate _ ⟨⟨mem_closedBall_zero_iff.2 (hin p hp s).le,
      abs_le.1 h1⟩, (hdown s hs).le⟩)
  · have hev : flatHeight (G N) =ᶠ[𝓝 (Θ s p)] Prod.snd :=
      ((isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).eventually_mem
        (show M < |(Θ s p).2| from h1)).mono fun q hq => hX.flat N le_rfl q (Or.inr (le_of_lt hq))
    rw [hev.fderiv_eq, fderiv_snd, hX.vertical _ (Or.inr h1.le)]
    exact min_le_right _ _

end IsStackField

namespace IsLayerStack

variable {ι : Type*} [Fintype ι] {γ : ι → ℝ → ℂ × ℝ} {τ : ℕ → ℝ} {D : ℕ → ℂ → ℂ × ℝ} {N : ℕ}

/-- **The lines of a stack are straightened** between the outer discs: a diffeomorphism of space
fixed near the side carries vertical lines through distinct points to the lines, exactly between
the outer discs, upwards. -/
theorem exists_straightening (h : IsLayerStack γ τ D N) (hN : 0 < N) :
    ∃ (G₀ G₁ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (Ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (ρ : ℝ) (P : ι → ℂ),
      IsFlattening (τ 0) (D 0) G₀ ∧ IsFlattening (τ N) (D N) G₁ ∧ ρ < 1 ∧
      (∀ p : ℂ × ℝ, ρ ≤ ‖p.1‖ → Ψ p = p) ∧ (∀ i, ‖P i‖ < ρ) ∧ Injective P ∧
      (∀ i t, τ 0 ≤ flatHeight G₀ (Ψ (P i, t)) → flatHeight G₁ (Ψ (P i, t)) ≤ τ N →
        ∃ u, Ψ (P i, t) = γ i u) ∧
      ∀ i u, τ 0 ≤ flatHeight G₀ (γ i u) → flatHeight G₁ (γ i u) ≤ τ N →
        (Ψ.symm (γ i u)).1 = P i ∧ 0 < (fderiv ℝ Ψ.symm (γ i u) (deriv (γ i) u)).2 := by
  obtain ⟨G, F, ρ, M, X, hX⟩ := h.exists_field hN
  obtain ⟨Θ, hΘs, hΘ0, hΘ, hadd, L, hL⟩ := hX.exists_flow
  have hM : 0 < M := (abs_nonneg _).trans_lt (hX.level_lt 0 (Nat.zero_le N))
  set b := -M - 2 with hb
  have hbM : b ≤ -M := by rw [hb]; linarith
  have hreach := hX.exists_reach hΘ0 hΘ hadd hL hbM
  choose σ hσ using hreach
  have hsnd : ∀ p s, HasDerivAt (fun r => (Θ r p).2) (X (Θ s p)).2 s := fun p s =>
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt s (hΘ s p)
  have huniq : ∀ p s, (Θ s p).2 = b → σ p = s := fun p s hs =>
    eq_of_upcrossing (hsnd p) (fun r hr => by
      rw [hX.vertical _ (Or.inr (by rw [hr, abs_of_neg (by linarith)]; linarith))]
      exact one_pos) (hσ p) hs
  set ψ : ℂ × ℝ → ℂ × ℝ := fun x => Θ (x.2 - b) (x.1, b) with hψ
  set φ : ℂ × ℝ → ℂ × ℝ := fun p => ((Θ (σ p) p).1, b - σ p) with hφ
  have hφψ : ∀ x, φ (ψ x) = x := fun x => by
    have hback : Θ (b - x.2) (ψ x) = (x.1, b) := by
      rw [hψ, ← hadd, show b - x.2 + (x.2 - b) = 0 by ring, hΘ0]
    have he : σ (ψ x) = b - x.2 := huniq _ _ (by rw [hback])
    simp only [hφ, he, hback]
    refine Prod.ext rfl ?_
    simp
  have hψφ : ∀ p, ψ (φ p) = p := fun p => by
    have he : ((Θ (σ p) p).1, b) = Θ (σ p) p := Prod.ext rfl (hσ p).symm
    simp only [hψ, hφ, he]
    rw [← hadd, show b - σ p - b + σ p = 0 by ring, hΘ0]
  have hψs : ContDiff ℝ ∞ ψ :=
    hΘs.comp ((contDiff_snd.sub contDiff_const).prodMk (contDiff_fst.prodMk contDiff_const))
  have hφs : ContDiff ℝ ∞ φ := by
    refine contDiff_iff_contDiffAt.2 fun p₀ => ?_
    set s₀ := σ p₀
    have hs : ContDiff ℝ ∞ fun p => Θ s₀ p := hΘs.comp (contDiff_const.prodMk contDiff_id)
    refine ((contDiff_fst.comp hs).prodMk ((contDiff_snd.comp hs).sub
      (contDiff_const (c := s₀)))).contDiffAt.congr_of_eventuallyEq ?_
    have hlt : ∀ᶠ p in 𝓝 p₀, |(Θ s₀ p).2 - b| < 1 :=
      ((continuous_snd.comp hs.continuous).sub continuous_const).abs.continuousAt.eventually
        (eventually_lt_nhds (show |(Θ s₀ p₀).2 - b| < 1 by rw [hσ p₀]; simp))
    filter_upwards [hlt] with p hp
    set q := Θ s₀ p
    have hv : Θ (b - q.2) q = (q.1, b) := by
      refine hX.flow_vertical hΘ0 hΘ hadd hL (z := q.1) fun t ht => Or.inr (le_abs.2 (Or.inr ?_))
      have h1 := ht.2
      rw [le_max_iff] at h1
      rw [abs_lt] at hp
      rcases h1 with h1 | h1 <;> linarith [hp.1, hp.2]
    have he : σ p = b - q.2 + s₀ := huniq _ _ (by rw [hadd, hv])
    simp only [hφ, he, hadd, Function.comp_apply]
    rw [hv]
    refine Prod.ext rfl ?_
    show b - (b - q.2 + s₀) = q.2 - s₀
    ring
  let Ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := ⟨⟨ψ, φ, hφψ, hψφ⟩, hψs.contMDiff, hφs.contMDiff⟩
  have hside : ∀ p : ℂ × ℝ, ρ ≤ ‖p.1‖ → Ψ p = p := fun p hp => by
    show Θ (p.2 - b) (p.1, b) = p
    rw [hX.flow_vertical hΘ0 hΘ hadd hL (z := p.1) fun _ _ => Or.inl hp]
  -- in these coordinates the field is vertical
  have hpush : ∀ p, fderiv ℝ φ p (X p) = (0, 1) := fun p => by
    have h1 : HasDerivAt (fun s => φ (Θ s p)) (fderiv ℝ φ p (X p)) 0 := by
      have := (hφs.differentiable (by simp) (Θ 0 p)).hasFDerivAt.comp_hasDerivAt 0 (hΘ 0 p)
      simp only [hΘ0] at this
      exact this
    have he : (fun s => φ (Θ s p)) = fun s => φ p + s • ((0 : ℂ), (1 : ℝ)) := funext fun s => by
      conv_lhs => rw [← hψφ p]
      have : Θ s (ψ (φ p)) = ψ ((φ p).1, (φ p).2 + s) := by
        simp only [hψ, ← hadd]
        rw [show s + ((φ p).2 - b) = (φ p).2 + s - b by ring]
      rw [this, hφψ]
      refine Prod.ext ?_ ?_ <;> simp
    rw [he] at h1
    have h2 : HasDerivAt (fun s : ℝ => φ p + s • ((0 : ℂ), (1 : ℝ))) ((0 : ℂ), (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℂ), (1 : ℝ))).const_add (φ p)
    exact h1.unique h2
  have hG0 := hX.flattening 0 (Nat.zero_le N)
  have hGN := hX.flattening N le_rfl
  have hseg : ∀ i, ∃ u₀ u₁, γ i u₀ ∈ D 0 '' ball 0 1 ∧ γ i u₁ ∈ D N '' ball 0 1 ∧
      innerSegment γ τ N G i = Icc u₀ u₁ ∧ u₀ ≤ u₁ := fun i => by
    obtain ⟨u₀, u₁, h0, h1, he⟩ := h.innerSegment_eq hN hX.flattening i
    refine ⟨u₀, u₁, h0, h1, he, ?_⟩
    refine (h.le_flatHeight_iff hN (Nat.zero_le N) hG0 h0 u₁).1 (le_of_lt ?_)
    obtain ⟨z, hz, hze⟩ := h1
    exact h.lt_flatHeight_of_lt hX.flattening hN le_rfl (hze ▸
      ((hGN.flatHeight_eq_iff ((h.disc N le_rfl).mapsTo z hz).le).2
        ⟨z, ball_subset_closedBall hz, rfl⟩).ge)
  choose u₀ u₁ hu₀ hu₁ hI hle using hseg
  -- along a segment
  set c : ι → ℝ → ℂ × ℝ := fun i u => φ (γ i u)
  have hc : ∀ i u, HasDerivAt (c i) (fderiv ℝ φ (γ i u) (deriv (γ i) u)) u := fun i u =>
    (hφs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
      ((h.contDiff i).differentiable (by simp) u).hasDerivAt
  have hvert : ∀ i, ∀ u ∈ Icc (u₀ i) (u₁ i), ∃ e : ℝ, e ≠ 0 ∧
      X (γ i u) = e • deriv (γ i) u ∧ fderiv ℝ φ (γ i u) (deriv (γ i) u) = (0, e⁻¹) := fun i u hu => by
    obtain ⟨-, e, he⟩ := hX.tangent i u ((hI i).symm ▸ hu)
    have h1 := hpush (γ i u)
    rw [he, map_smul] at h1
    have he0 : e ≠ 0 := fun e0 => by simp [e0, Prod.ext_iff] at h1
    refine ⟨e, he0, he, ?_⟩
    rw [← inv_smul_smul₀ he0 (fderiv ℝ φ (γ i u) (deriv (γ i) u)), h1]
    simp
  have hfst : ∀ i, ∀ u ∈ Icc (u₀ i) (u₁ i), (c i u).1 = (c i (u₀ i)).1 := fun i => by
    refine constant_of_has_deriv_right_zero
      (continuous_fst.comp (continuous_iff_continuousAt.2 fun u => (hc i u).continuousAt)).continuousOn
      fun u hu => ?_
    obtain ⟨e, -, -, he⟩ := hvert i u (Ico_subset_Icc_self hu)
    have := (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt u (hc i u)
    rw [he] at this
    exact this.hasDerivWithinAt
  have hd2 : ∀ i, Continuous fun u => (fderiv ℝ φ (γ i u) (deriv (γ i) u)).2 := fun i =>
    continuous_snd.comp (((hφs.continuous_fderiv (by simp)).comp (h.contDiff i).continuous).clm_apply
      ((h.contDiff i).continuous_deriv (by simp)))
  have hpos : ∀ i, ∀ u ∈ Icc (u₀ i) (u₁ i), 0 < (fderiv ℝ φ (γ i u) (deriv (γ i) u)).2 := by
    intro i
    have hne : ∀ u ∈ Icc (u₀ i) (u₁ i), (fderiv ℝ φ (γ i u) (deriv (γ i) u)).2 ≠ 0 := fun u hu => by
      obtain ⟨e, he0, -, he⟩ := hvert i u hu
      rw [he]
      exact inv_ne_zero he0
    have h00 : 0 < (fderiv ℝ φ (γ i (u₀ i)) (deriv (γ i) (u₀ i))).2 := by
      obtain ⟨e, he0, hXe, he⟩ := hvert i (u₀ i) (left_mem_Icc.2 (hle i))
      obtain ⟨z, hz, hze⟩ := hu₀ i
      have hlev : flatHeight (G 0) (γ i (u₀ i)) = τ 0 := hze ▸
        (hG0.flatHeight_eq_iff ((h.disc 0 (Nat.zero_le N)).mapsTo z hz).le).2
          ⟨z, ball_subset_closedBall hz, rfl⟩
      have h1 := hX.disc 0 (Nat.zero_le N) _ hlev
      rw [hXe, map_smul, smul_eq_mul] at h1
      rw [he]
      exact inv_pos.2 (pos_of_mul_pos_left h1
        (h.deriv_pos_of_crossing hN (Nat.zero_le N) hG0 (hu₀ i)).le)
    intro u hu
    by_contra hcon
    obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc' hu.1 (hd2 i).continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hcon, h00.le⟩)
    exact hne w ⟨hw.1, hw.2.trans hu.2⟩ hwe
  set P : ι → ℂ := fun i => (c i (u₀ i)).1
  have hflow : ∀ z s t, ψ (z, t) = Θ (t - s) (ψ (z, s)) := fun z s t => by
    simp only [hψ, ← hadd]
    rw [show t - s + (s - b) = t - b by ring]
  have hg : ∀ j z s, HasDerivAt (fun t => flatHeight (G j) (ψ (z, t)))
      (fderiv ℝ (flatHeight (G j)) (ψ (z, s)) (X (ψ (z, s)))) s := fun j z s =>
    ((contDiff_flatHeight _).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      ((hΘ (s - b) (z, b)).comp_sub_const s b)
  refine ⟨G 0, G N, Ψ, ρ, P, hG0, hGN, hX.rho_lt, hside, fun i => ?_, fun i k hik => ?_,
    fun i t ht0 ht1 => ?_, fun i u hu0 hu1 => ?_⟩
  · obtain ⟨hn, -⟩ := hX.tangent i (u₀ i) ((hI i).symm ▸ left_mem_Icc.2 (hle i))
    by_contra hcon
    have hfix := hside (c i (u₀ i)) (not_lt.1 hcon)
    have he : Ψ (c i (u₀ i)) = γ i (u₀ i) := hψφ _
    rw [hfix] at he
    exact hcon (show ‖(c i (u₀ i)).1‖ < ρ from he.symm ▸ hn)
  · -- one crossing of the bottom disc on each vertical line
    have hz : ∀ i, flatHeight (G 0) (ψ (P i, (c i (u₀ i)).2)) = τ 0 := fun i => by
      rw [show ψ (P i, (c i (u₀ i)).2) = γ i (u₀ i) from hψφ _]
      obtain ⟨z, hz, hze⟩ := hu₀ i
      exact hze ▸ (hG0.flatHeight_eq_iff ((h.disc 0 (Nat.zero_le N)).mapsTo z hz).le).2
        ⟨z, ball_subset_closedBall hz, rfl⟩
    have hk := hz k
    rw [← hik] at hk
    have heq := eq_of_upcrossing (hg 0 (P i)) (fun s hs => hX.disc 0 (Nat.zero_le N) _ hs) (hz i) hk
    have h1 : c i (u₀ i) = c k (u₀ k) := Prod.ext hik heq
    have h2 := congrArg ψ h1
    simp only [c, hψφ] at h2
    exact congrArg Prod.fst (h.injective (a₁ := (i, u₀ i)) (a₂ := (k, u₀ k)) h2)
  · have hcc : Continuous fun u => (c i u).2 :=
      continuous_snd.comp (continuous_iff_continuousAt.2 fun u => (hc i u).continuousAt)
    have hends : ∀ j ≤ N, ∀ u, γ i u ∈ D j '' ball 0 1 → u ∈ Icc (u₀ i) (u₁ i) →
        flatHeight (G j) (ψ (P i, (c i u).2)) = τ j := fun j hj u hmem hu => by
      rw [show (P i, (c i u).2) = c i u from Prod.ext (hfst i u hu).symm rfl,
        show ψ (c i u) = γ i u from hψφ _]
      obtain ⟨z, hz, hze⟩ := hmem
      exact hze ▸ ((hX.flattening j hj).flatHeight_eq_iff ((h.disc j hj).mapsTo z hz).le).2
        ⟨z, ball_subset_closedBall hz, rfl⟩
    have hlo : (c i (u₀ i)).2 ≤ t := not_lt.1 fun hlt =>
      (lt_of_upcrossing (hg 0 (P i)) (fun s hs => hX.disc 0 (Nat.zero_le N) _ hs) ht0 hlt).ne'
        (hends 0 (Nat.zero_le N) _ (hu₀ i) (left_mem_Icc.2 (hle i)))
    have hhi : t ≤ (c i (u₁ i)).2 := not_lt.1 fun hlt =>
      ht1.not_gt (lt_of_upcrossing (hg N (P i)) (fun s hs => hX.disc N le_rfl _ hs)
        (hends N le_rfl _ (hu₁ i) (right_mem_Icc.2 (hle i))).ge hlt)
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc (hle i) hcc.continuousOn
      (show t ∈ Icc _ _ from ⟨hlo, hhi⟩)
    refine ⟨u, ?_⟩
    rw [← hue, show (P i, (c i u).2) = c i u from Prod.ext (hfst i u hu).symm rfl]
    exact hψφ _
  · have hu : u ∈ Icc (u₀ i) (u₁ i) := hI i ▸ (show u ∈ innerSegment γ τ N G i from ⟨hu0, hu1⟩)
    exact ⟨hfst i u hu, hpos i u hu⟩

end IsLayerStack

end GrigsbyNi

end FloerLinks
