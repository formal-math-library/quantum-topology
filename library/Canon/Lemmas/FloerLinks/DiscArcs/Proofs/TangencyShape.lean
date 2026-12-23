/-
A tangency of a moving link is a second move of the arcs over small discs about it.
-/
import Canon.Lemmas.FloerLinks.DiscArcs.Proofs.EventParams
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.TangencyEvent

/-!
# The arcs about a tangency

Over a small disc about the place of a tangency the link lies in two arcs, one above the other,
with no double point on one side in time and two on the other.

## Main results

* `FloerLinks.DiscArcs.hasEventShapes_of_isTangencyAt`: a tangency has the shapes of an event.
-/

noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff

namespace FloerLinks.DiscArcs

variable {F : Canon.CurveFamily} {s : ℝ} {i j : Fin F.numComponents} {a b : ℝ}

/-- At times near a tangency, in one pair of windows, each branch is embedded, one is above, and
they meet nowhere on one side in time and twice, as near as wished, on the other. -/
theorem exists_tangencyWindows (hs : s ∈ Icc (0 : ℝ) 1) (h : F.IsTangencyAt s (i, a) (j, b)) :
    ∃ (T M : Fin 2) (W κ : ℝ), T ≠ M ∧ 0 < W ∧ κ ≠ 0 ∧ ∀ ε > 0, ∀ᶠ τ in 𝓝 s,
      (∀ q, InjOn (fun t => F.plane (![i, j] q) (τ, t)) (Icc (![a, b] q - W) (![a, b] q + W))) ∧
      (∀ t ∈ Icc (![a, b] T - W) (![a, b] T + W), ∀ t' ∈ Icc (![a, b] M - W) (![a, b] M + W),
        F.height (![i, j] M) (τ, t') < F.height (![i, j] T) (τ, t)) ∧
      (0 < κ * (τ - s) → ∀ t ∈ Icc (![a, b] T - W) (![a, b] T + W),
        ∀ t' ∈ Icc (![a, b] M - W) (![a, b] M + W),
          F.plane (![i, j] T) (τ, t) ≠ F.plane (![i, j] M) (τ, t')) ∧
      (κ * (τ - s) < 0 → ∃ A A' B B', A ∈ Icc (![a, b] T - ε) (![a, b] T + ε) ∧
        A' ∈ Icc (![a, b] M - ε) (![a, b] M + ε) ∧ B ∈ Icc (![a, b] T - ε) (![a, b] T + ε) ∧
        B' ∈ Icc (![a, b] M - ε) (![a, b] M + ε) ∧ (A, A') ≠ (B, B') ∧
        F.plane (![i, j] T) (τ, A) = F.plane (![i, j] M) (τ, A') ∧
        F.plane (![i, j] T) (τ, B) = F.plane (![i, j] M) (τ, B') ∧
        ∀ t ∈ Icc (![a, b] T - W) (![a, b] T + W), ∀ t' ∈ Icc (![a, b] M - W) (![a, b] M + W),
          F.plane (![i, j] T) (τ, t) = F.plane (![i, j] M) (τ, t') →
            t = A ∧ t' = A' ∨ t = B ∧ t' = B') := by
  obtain ⟨ρ₁, hρ₁, hinj₁⟩ := exists_eventually_injOn_plane (h.immersed i a)
  obtain ⟨ρ₂, hρ₂, hinj₂⟩ := exists_eventually_injOn_plane (h.immersed j b)
  -- the order of heights persists
  obtain ⟨η, hη, hup⟩ : ∃ η > 0, ∀ τ t t', |τ - s| < η → |t - a| < η → |t' - b| < η →
      (F.height j (s, b) < F.height i (s, a) → F.height j (τ, t') < F.height i (τ, t)) ∧
        (F.height i (s, a) < F.height j (s, b) → F.height i (τ, t) < F.height j (τ, t')) := by
    have hi := (F.contDiff_height i).continuous
    have hj := (F.contDiff_height j).continuous
    have hci : Continuous fun z : ℝ × ℝ × ℝ => F.height i (z.1, z.2.1) := by fun_prop
    have hcj : Continuous fun z : ℝ × ℝ × ℝ => F.height j (z.1, z.2.2) := by fun_prop
    have hev : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (s, a, b),
        (F.height j (s, b) < F.height i (s, a) →
          F.height j (z.1, z.2.2) < F.height i (z.1, z.2.1)) ∧
        (F.height i (s, a) < F.height j (s, b) →
          F.height i (z.1, z.2.1) < F.height j (z.1, z.2.2)) :=
      (eventually_imp_distrib_left.2 fun e => (hcj.tendsto _).eventually_lt (hci.tendsto _) e).and
        (eventually_imp_distrib_left.2 fun e => (hci.tendsto _).eventually_lt (hcj.tendsto _) e)
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨η, hη, fun τ t t' h₁ h₂ h₃ => hball (y := (τ, t, t')) ?_⟩
    simp only [Prod.dist_eq, Real.dist_eq]
    exact max_lt h₁ (max_lt h₂ h₃)
  obtain ⟨ε₀, hε₀, hle⟩ : ∃ ε₀ > 0, ε₀ < min (min ρ₁ ρ₂) η :=
    exists_between (lt_min (lt_min hρ₁ hρ₂) hη)
  simp only [lt_min_iff] at hle
  obtain ⟨δ, ρ, κ, hδ, hδε, hρ, hρε, hκ, hev⟩ := h.exists_unfolding ε₀ hε₀
  dsimp only at hev
  have hinside : ∀ {c d e t : ℝ}, d ≤ e → t ∈ Icc (c - d) (c + d) → t ∈ Icc (c - e) (c + e) :=
    fun hde ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hnear : ∀ {c d t : ℝ}, t ∈ Icc (c - d) (c + d) → |t - c| ≤ d :=
    fun ht => abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- meetings in the windows come close to the tangency
  have hclose : ∀ ε > 0, ∀ᶠ τ in 𝓝 s, ∀ t ∈ Icc (a - δ) (a + δ), ∀ t' ∈ Icc (b - ρ) (b + ρ),
      F.plane i (τ, t) = F.plane j (τ, t') → |t - a| < ε ∧ |t' - b| < ε := fun ε hε => by
    have hK : IsCompact ((Icc (a - δ) (a + δ) ×ˢ Icc (b - ρ) (b + ρ)) ∩
        {z : ℝ × ℝ | ε ≤ |z.1 - a| ∨ ε ≤ |z.2 - b|}) :=
      (isCompact_Icc.prod isCompact_Icc).inter_right
        ((isClosed_le continuous_const ((continuous_fst.sub continuous_const).abs)).union
          (isClosed_le continuous_const ((continuous_snd.sub continuous_const).abs)))
    have hne : ∀ᶠ τ in 𝓝 s, ∀ z ∈ (Icc (a - δ) (a + δ) ×ˢ Icc (b - ρ) (b + ρ)) ∩
        {z : ℝ × ℝ | ε ≤ |z.1 - a| ∨ ε ≤ |z.2 - b|}, F.plane i (τ, z.1) ≠ F.plane j (τ, z.2) := by
      refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
      have hi := (F.contDiff_plane i).continuous
      have hj := (F.contDiff_plane j).continuous
      have hci : Continuous fun w : ℝ × ℝ × ℝ => F.plane i (w.1, w.2.1) := by fun_prop
      have hcj : Continuous fun w : ℝ × ℝ × ℝ => F.plane j (w.1, w.2.2) := by fun_prop
      have h0 : F.plane i (s, z.1) ≠ F.plane j (s, z.2) := fun e => by
        obtain ⟨e₁, e₂⟩ := hev.self_of_nhds.2.1 rfl z.1 hz.1.1 z.2 hz.1.2 e
        rcases hz.2 with g | g <;> simp [e₁, e₂] at g <;> linarith
      exact (isOpen_ne_fun hci hcj).mem_nhds (x := (s, z)) h0
    filter_upwards [hne] with τ hτ t ht t' ht' e
    by_contra hfar
    exact hτ (t, t') ⟨⟨ht, ht'⟩, (not_and_or.1 hfar).imp not_lt.1 not_lt.1⟩ e
  have hη' : ∀ᶠ τ in 𝓝 s, |τ - s| < η :=
    eventually_of_mem (Metric.ball_mem_nhds s hη) fun τ hτ => (Real.dist_eq τ s).symm.trans_lt hτ
  have hWδ := min_le_left δ ρ
  have hWρ := min_le_right δ ρ
  -- both orders of the two branches
  have hall : ∀ ε > 0, ∀ᶠ τ in 𝓝 s,
      (∀ q, InjOn (fun t => F.plane (![i, j] q) (τ, t))
        (Icc (![a, b] q - min δ ρ) (![a, b] q + min δ ρ))) ∧
      (∀ t ∈ Icc (a - min δ ρ) (a + min δ ρ), ∀ t' ∈ Icc (b - min δ ρ) (b + min δ ρ),
        (F.height j (s, b) < F.height i (s, a) → F.height j (τ, t') < F.height i (τ, t)) ∧
          (F.height i (s, a) < F.height j (s, b) → F.height i (τ, t) < F.height j (τ, t'))) ∧
      (0 < κ * (τ - s) → ∀ t ∈ Icc (a - min δ ρ) (a + min δ ρ),
        ∀ t' ∈ Icc (b - min δ ρ) (b + min δ ρ), F.plane i (τ, t) ≠ F.plane j (τ, t')) ∧
      (κ * (τ - s) < 0 → ∃ u u' v v', u ∈ Icc (a - ε) (a + ε) ∧ u' ∈ Icc (b - ε) (b + ε) ∧
        v ∈ Icc (a - ε) (a + ε) ∧ v' ∈ Icc (b - ε) (b + ε) ∧ u ≠ v ∧
        F.plane i (τ, u) = F.plane j (τ, u') ∧ F.plane i (τ, v) = F.plane j (τ, v') ∧
        ∀ t ∈ Icc (a - min δ ρ) (a + min δ ρ), ∀ t' ∈ Icc (b - min δ ρ) (b + min δ ρ),
          F.plane i (τ, t) = F.plane j (τ, t') → t = u ∧ t' = u' ∨ t = v ∧ t' = v') := by
    intro ε hε
    filter_upwards [hinj₁, hinj₂, hev, hclose ε hε, hη'] with τ g₁ g₂ g g₃ g₄
    refine ⟨fun q => ?_, fun t ht t' ht' => hup τ t t' g₄ ?_ ?_,
      fun hside t ht t' ht' => g.1 hside t (hinside hWδ ht) t' (hinside hWρ ht'), fun hside => ?_⟩
    · fin_cases q
      · exact g₁.mono fun t ht => hinside (by linarith) ht
      · exact g₂.mono fun t ht => hinside (by linarith) ht
    · exact (hnear ht).trans_lt (by linarith)
    · exact (hnear ht').trans_lt (by linarith)
    · obtain ⟨u, v, u', v', hu, hv, hu', hv', huv, e₁, e₂, -, huniq⟩ := g.2.2 hside
      obtain ⟨c₁, c₁'⟩ := g₃ u hu u' hu' e₁
      obtain ⟨c₂, c₂'⟩ := g₃ v hv v' hv' e₂
      rw [abs_lt] at c₁ c₁' c₂ c₂'
      exact ⟨u, u', v, v', ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, huv.ne, e₁, e₂,
        fun t ht t' ht' e => huniq t (hinside hWδ ht) t' (hinside hWρ ht') e⟩
  rcases (Canon.CurveFamily.height_ne_of_isMeeting hs h.isMeeting).lt_or_gt with hz | hz
  · refine ⟨1, 0, min δ ρ, κ, by decide, lt_min hδ hρ, hκ, fun ε hε => (hall ε hε).mono
      fun τ ⟨g₁, g₂, g₃, g₄⟩ => ⟨g₁, fun t ht t' ht' => (g₂ t' ht' t ht).2 hz,
        fun hside t ht t' ht' e => g₃ hside t' ht' t ht e.symm, fun hside => ?_⟩⟩
    obtain ⟨u, u', v, v', hu, hu', hv, hv', hne, e₁, e₂, huniq⟩ := g₄ hside
    exact ⟨u', u, v', v, hu', hu, hv', hv, fun e => hne (Prod.mk.inj e).2, e₁.symm, e₂.symm,
      fun t ht t' ht' e => (huniq t' ht' t ht e.symm).imp And.symm And.symm⟩
  · refine ⟨0, 1, min δ ρ, κ, by decide, lt_min hδ hρ, hκ, fun ε hε => (hall ε hε).mono
      fun τ ⟨g₁, g₂, g₃, g₄⟩ => ⟨g₁, fun t ht t' ht' => (g₂ t ht t' ht').1 hz, g₃, fun hside => ?_⟩⟩
    obtain ⟨u, u', v, v', hu, hu', hv, hv', hne, e₁, e₂, huniq⟩ := g₄ hside
    exact ⟨u, u', v, v', hu, hu', hv, hv', fun e => hne (Prod.mk.inj e).1, e₁, e₂, huniq⟩

/-- **A tangency is a second move of the arcs over the small discs about it.** -/
theorem hasEventShapes_of_isTangencyAt {x y : Fin F.numComponents × ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (h : F.IsTangencyAt s x y) : HasEventShapes F s (F.plane x.1 (s, x.2)) := by
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  dsimp only
  obtain ⟨T, M, W, κ, hTM, hW, hκ, hev⟩ := exists_tangencyWindows (Ioo_subset_Icc_self hs) h
  have hat : ∀ q : Fin 2, F.plane (![i, j] q) (s, ![a, b] q) = F.plane i (s, a) :=
    Fin.forall_fin_two.2 ⟨rfl, h.isMeeting.1.symm⟩
  obtain ⟨r₀, hr₀, harcs⟩ := exists_eventArcs (I := ![i, j]) (p := ![a, b]) hs
    (fun k t ht => by
      by_cases g : Canon.SameParam (i, a) (k, t)
      · exact ⟨0, g⟩
      · exact ⟨1, h.noTriple (i, a) (j, b) (k, t) h.isMeeting ⟨ht.symm, g⟩⟩)
    hat
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ => rfl, fun e => absurd e h.isMeeting.2⟩,
      Fin.forall_fin_two.2 ⟨fun e => absurd e.symm h.isMeeting.2, fun _ => rfl⟩⟩)
    (fun q => eventually_radialSpeed_pos (hat q) (h.immersed _ _)) hW
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨lo, hi, η, ε, hη, hε, hsub, hc, harc⟩ := harcs r hr
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hev ε hε)
  have hsub' : Metric.ball s (min η δ) ⊆ Metric.ball s η :=
    Metric.ball_subset_ball (min_le_left _ _)
  refine ⟨2, ![i, j], lo, hi, min η δ, lt_min hη hδ,
    fun q => ⟨(hc q).1.mono hsub', (hc q).2.mono hsub'⟩,
    fun τ hτ hτI => (harc τ (hsub' hτ) hτI).1, fun σ hσ τ hτ hσs hsτ hσI hτI => ?_⟩
  have key : ∀ τ ∈ Metric.ball s (min η δ), ∀ hτI : τ ∈ Icc (0 : ℝ) 1,
      (∀ z ∈ arcDoubles (linkAt F hτI) ![i, j] (fun q => lo q τ) (fun q => hi q τ),
        z.1.1 = T ∧ z.2.1 = M) ∧
      (0 < κ * (τ - s) → (arcDoubles (linkAt F hτI) ![i, j] (fun q => lo q τ)
        fun q => hi q τ).ncard = 0) ∧
      (κ * (τ - s) < 0 → (arcDoubles (linkAt F hτI) ![i, j] (fun q => lo q τ)
        fun q => hi q τ).ncard = 2) := fun τ hτ hτI => by
    obtain ⟨hinj, hup, hempty, hpair⟩ :=
      hball (Metric.mem_ball.1 hτ |>.trans_le (min_le_right _ _))
    have hmarg := fun q => near_of_mem_arc ((harc τ (hsub' hτ) hτI).2 q)
    have hpl : ∀ z ∈ arcDoubles (linkAt F hτI) ![i, j] (fun q => lo q τ) (fun q => hi q τ),
        ∃ t ∈ Icc (![a, b] T - W) (![a, b] T + W), ∃ t' ∈ Icc (![a, b] M - W) (![a, b] M + W),
          z = ((T, 2 * Real.pi * t), M, 2 * Real.pi * t') ∧
            F.plane (![i, j] T) (τ, t) = F.plane (![i, j] M) (τ, t') := by
      rintro ⟨⟨q, θ⟩, q', θ'⟩ hz
      obtain ⟨t, rfl⟩ := exists_eq_two_pi_mul θ
      obtain ⟨t', rfl⟩ := exists_eq_two_pi_mul θ'
      obtain ⟨m, m', e, hlt⟩ := (mem_arcDoubles_linkAt hτI rfl rfl).1 hz
      have ht := (hmarg q).2.1 t m
      have ht' := (hmarg q').2.1 t' m'
      dsimp only at e hlt ⊢
      have hqq : q ≠ q' := by
        rintro rfl
        obtain rfl : t = t' := hinj q ht ht' e
        exact lt_irrefl _ hlt
      obtain ⟨rfl, rfl⟩ : q = T ∧ q' = M := by
        rcases (show q = T ∧ q' = M ∨ q = M ∧ q' = T by omega) with g | ⟨rfl, rfl⟩
        · exact g
        · exact absurd (hup t' ht' t ht) hlt.not_gt
      exact ⟨t, ht, t', ht', rfl, e⟩
    refine ⟨fun z hz => ?_, fun hside => ?_, fun hside => ?_⟩
    · obtain ⟨t, -, t', -, rfl, -⟩ := hpl z hz
      exact ⟨rfl, rfl⟩
    · rw [show arcDoubles (linkAt F hτI) ![i, j] (fun q => lo q τ) (fun q => hi q τ) = ∅ from
        eq_empty_of_forall_notMem fun z hz => ?_, ncard_empty]
      obtain ⟨t, ht, t', ht', -, e⟩ := hpl z hz
      exact hempty hside t ht t' ht' e
    · obtain ⟨A, A', B, B', hA, hA', hB, hB', hne, eA, eB, huniq⟩ := hpair hside
      have hwin : ∀ {q : Fin 2} {t : ℝ}, t ∈ Icc (![a, b] q - ε) (![a, b] q + ε) →
          2 * Real.pi * t ∈ Icc (lo q τ) (hi q τ) ∧ t ∈ Icc (![a, b] q - W) (![a, b] q + W) :=
        fun {q t} ht => ⟨(hmarg q).2.2 t ht, (hmarg q).2.1 t ((hmarg q).2.2 t ht)⟩
      refine ncard_eq_two.2 ⟨((T, 2 * Real.pi * A), M, 2 * Real.pi * A'),
        ((T, 2 * Real.pi * B), M, 2 * Real.pi * B'), fun e => hne ?_, Set.ext fun z => ?_⟩
      · simp only [Prod.mk.injEq, true_and] at e
        have h2π := Real.two_pi_pos.ne'
        exact Prod.ext (mul_left_cancel₀ h2π e.1) (mul_left_cancel₀ h2π e.2)
      refine ⟨fun hz => ?_, ?_⟩
      · obtain ⟨t, ht, t', ht', rfl, e⟩ := hpl z hz
        rcases huniq t ht t' ht' e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [mem_insert _ _, mem_insert_of_mem _ (mem_singleton _)]
      · rintro (rfl | rfl)
        · exact (mem_arcDoubles_linkAt hτI rfl rfl).2 ⟨(hwin hA).1, (hwin hA').1, eA,
            hup A (hwin hA).2 A' (hwin hA').2⟩
        · exact (mem_arcDoubles_linkAt hτI rfl rfl).2 ⟨(hwin hB).1, (hwin hB').1, eB,
            hup B (hwin hB).2 B' (hwin hB').2⟩
  obtain ⟨kσ, kσ0, kσ2⟩ := key σ hσ hσI
  obtain ⟨kτ, kτ0, kτ2⟩ := key τ hτ hτI
  refine ⟨?_, fun _ => ⟨fun z hz => ?_, fun z hz => ?_⟩, fun _ => ⟨fun z hz z' hz' => ?_,
    fun z hz z' hz' => ?_⟩, fun h3 => absurd h3 (by norm_num)⟩
  · rcases lt_or_gt_of_ne hκ with hneg | hpos
    · exact .inr (.inr (.inr (.inl ⟨rfl, kσ0 (by nlinarith), kτ2 (by nlinarith)⟩)))
    · exact .inr (.inr (.inl ⟨rfl, kσ2 (by nlinarith), kτ0 (by nlinarith)⟩))
  · rw [(kσ z hz).1, (kσ z hz).2]
    exact hTM
  · rw [(kτ z hz).1, (kτ z hz).2]
    exact hTM
  · rw [(kσ z hz).1, (kσ z' hz').1]
  · rw [(kτ z hz).1, (kτ z' hz').1]

end FloerLinks.DiscArcs

end
