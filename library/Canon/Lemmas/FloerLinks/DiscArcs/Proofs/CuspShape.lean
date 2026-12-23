/-
A cusp of a moving link is a first move of the arcs over small discs about it.
-/
import Canon.Lemmas.FloerLinks.DiscArcs.Proofs.EventParams
import Canon.Other.Proofs.Lemmas.Knot.PlaneReidemeister.CuspMove

/-!
# The arcs about a cusp

Over a small disc about the place of a cusp the link lies in one arc, which has no double point on
one side in time and one on the other.

## Main results

* `FloerLinks.DiscArcs.hasEventShapes_of_isCuspAt`: a cusp has the shapes of an event.
-/

noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff

namespace FloerLinks.DiscArcs

variable {F : Canon.CurveFamily} {s : ℝ} {x : Fin F.numComponents × ℝ}

/-- The unfolding of a cusp in all small windows, with one sign for the side of the loop. -/
theorem exists_cuspWindows (h : F.IsCuspAt s x) :
    ∃ κ : ℝ, κ ≠ 0 ∧ ∀ ε > 0, ∃ l r, x.2 - ε ≤ l ∧ l < x.2 ∧ x.2 < r ∧ r ≤ x.2 + ε ∧
      ∀ᶠ τ in 𝓝 s, (0 ≤ κ * (τ - s) → InjOn (fun t => F.plane x.1 (τ, t)) (Icc l r)) ∧
        (κ * (τ - s) < 0 → ∃ u v, l ≤ u ∧ u < v ∧ v ≤ r ∧
          F.plane x.1 (τ, u) = F.plane x.1 (τ, v) ∧
          ∀ a ∈ Icc l r, ∀ b ∈ Icc l r, a < b → F.plane x.1 (τ, a) = F.plane x.1 (τ, b) →
            a = u ∧ b = v) := by
  refine ⟨_, mul_ne_zero h.third_ne h.speed_ne, fun ε hε => ?_⟩
  obtain ⟨l, r, h₁, h₂, h₃, h₄, hev⟩ := Canon.exists_cusp_unfolding_signed (F.contDiff_plane x.1)
    rfl h.eq_zero rfl rfl h.third_ne h.speed_ne ε hε
  refine ⟨l, r, h₁, h₂, h₃, h₄, hev.mono fun τ hτ => ⟨hτ.1, fun hs => ?_⟩⟩
  obtain ⟨u, v, hu, huv, hv, he, -, huniq⟩ := hτ.2.2 hs
  exact ⟨u, v, hu, huv, hv, he, huniq⟩

/-- **A cusp is a first move of the arcs over the small discs about it.** -/
theorem hasEventShapes_of_isCuspAt (hs : s ∈ Ioo (0 : ℝ) 1) (h : F.IsCuspAt s x) :
    HasEventShapes F s (F.plane x.1 (s, x.2)) := by
  obtain ⟨κ, hκ, hw⟩ := exists_cuspWindows h
  obtain ⟨i, p⟩ := x
  obtain ⟨l, r', hl₁, hl, hr', hr₁, hev⟩ := hw (1 / 4) (by norm_num)
  dsimp only at hl₁ hl hr' hr₁ ⊢
  have hmono : ∀ᶠ t in 𝓝[≠] p, 0 < (t - p) * F.radialSpeed (F.plane i (s, p)) i (s, t) := by
    have h₀ := Canon.CurveFamily.eventually_radialRate_pos_of_eq_zero i p h.eq_zero fun e =>
      h.third_ne (by simp [e, Canon.Link.planeCross])
    have ht : Tendsto (fun t => t - p) (𝓝[≠] p) (𝓝 0) :=
      ((continuous_id.sub continuous_const).tendsto' p 0 (sub_self p)).mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually h₀, self_mem_nhdsWithin] with t ht hne
    have := ht (sub_ne_zero.2 hne)
    rwa [add_sub_cancel] at this
  obtain ⟨r₀, hr₀, harcs⟩ := exists_eventArcs (I := fun _ : Fin 1 => i) (p := fun _ => p) hs
    (fun j t ht => ⟨0, by_contra fun hne => h.not_isMeeting (j, t) ⟨ht.symm, hne⟩⟩)
    (fun _ => rfl) (fun q q' _ => Subsingleton.elim q q') (fun _ => hmono)
    (lt_min (sub_pos.2 hl) (sub_pos.2 hr'))
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨lo, hi, η, ε, hη, hε, hsub, hc, harc⟩ := harcs r hr
  obtain ⟨l₂, r₂, hl₂, -, -, hr₂, hev₂⟩ := hw ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hev.and hev₂)
  have hsub' : Metric.ball s (min η δ) ⊆ Metric.ball s η :=
    Metric.ball_subset_ball (min_le_left _ _)
  refine ⟨1, fun _ => i, lo, hi, min η δ, lt_min hη hδ,
    fun q => ⟨(hc q).1.mono hsub', (hc q).2.mono hsub'⟩,
    fun τ hτ hτI => (harc τ (hsub' hτ) hτI).1, fun σ hσ τ hτ hσs hsτ hσI hτI => ?_⟩
  have key : ∀ τ ∈ Metric.ball s (min η δ), ∀ hτI : τ ∈ Icc (0 : ℝ) 1,
      (0 ≤ κ * (τ - s) → (arcDoubles (linkAt F hτI) (fun _ : Fin 1 => i) (fun q => lo q τ)
        fun q => hi q τ).ncard = 0) ∧
      (κ * (τ - s) < 0 → (arcDoubles (linkAt F hτI) (fun _ : Fin 1 => i) (fun q => lo q τ)
        fun q => hi q τ).ncard = 1) := fun τ hτ hτI => by
    obtain ⟨h₁, h₂⟩ := hball (Metric.mem_ball.1 hτ |>.trans_le (min_le_right _ _))
    obtain ⟨-, hwin, hback⟩ := near_of_mem_arc ((harc τ (hsub' hτ) hτI).2 0)
    have hin : ∀ {t}, t ∈ Icc (p - min (p - l) (r' - p)) (p + min (p - l) (r' - p)) →
        t ∈ Icc l r' := fun {t} ht => by
      have := min_le_left (p - l) (r' - p)
      have := min_le_right (p - l) (r' - p)
      constructor <;> linarith [ht.1, ht.2]
    refine ⟨fun hside => ?_, fun hside => ?_⟩
    · rw [show arcDoubles (linkAt F hτI) (fun _ : Fin 1 => i) (fun q => lo q τ)
          (fun q => hi q τ) = ∅ from eq_empty_of_forall_notMem fun y hy => ?_, ncard_empty]
      obtain ⟨⟨q, θ⟩, q', θ'⟩ := y
      obtain rfl := Subsingleton.elim q 0
      obtain rfl := Subsingleton.elim q' 0
      obtain ⟨t, rfl⟩ := exists_eq_two_pi_mul θ
      obtain ⟨t', rfl⟩ := exists_eq_two_pi_mul θ'
      obtain ⟨m, m', he, hz⟩ := (mem_arcDoubles_linkAt hτI rfl rfl).1 hy
      obtain rfl : t = t' := h₁.1 hside (hin (hwin t m)) (hin (hwin t' m')) he
      exact lt_irrefl _ hz
    · obtain ⟨u, v, hlu, huv, hvr, he, huniq⟩ := h₁.2 hside
      have hside₂ := h₂.2 hside
      obtain ⟨u₂, v₂, hlu₂, huv₂, hvr₂, he₂, -⟩ := hside₂
      have hu₂ : u₂ ∈ Icc (p - ε) (p + ε) := ⟨by linarith, by linarith⟩
      have hv₂ : v₂ ∈ Icc (p - ε) (p + ε) := ⟨by linarith, by linarith⟩
      obtain ⟨rfl, rfl⟩ := huniq u₂ (hin (hwin _ (hback _ hu₂))) v₂ (hin (hwin _ (hback _ hv₂)))
        huv₂ he₂
      have hne : F.height i (τ, u₂) ≠ F.height i (τ, v₂) := fun e => huv.ne
        (eq_of_plane_eq_of_height_eq hτI (abs_lt.2 ⟨by linarith, by linarith⟩) he e)
      have hU := hback _ hu₂
      have hV := hback _ hv₂
      obtain ⟨A, B, hA, hB, hAB, hz, huniq'⟩ : ∃ A B, 2 * Real.pi * A ∈ Icc (lo 0 τ) (hi 0 τ) ∧
          2 * Real.pi * B ∈ Icc (lo 0 τ) (hi 0 τ) ∧ F.plane i (τ, A) = F.plane i (τ, B) ∧
          F.height i (τ, B) < F.height i (τ, A) ∧ ∀ a ∈ Icc l r', ∀ b ∈ Icc l r',
            F.plane i (τ, a) = F.plane i (τ, b) → F.height i (τ, b) < F.height i (τ, a) →
              a = A ∧ b = B := by
        rcases hne.lt_or_gt with hz | hz
        · refine ⟨v₂, u₂, hV, hU, he.symm, hz, fun a ha b hb e hab => ?_⟩
          rcases lt_trichotomy a b with g | rfl | g
          · obtain ⟨rfl, rfl⟩ := huniq a ha b hb g e
            exact absurd hz hab.not_gt
          · exact absurd hab (lt_irrefl _)
          · exact (huniq b hb a ha g e.symm).symm
        · refine ⟨u₂, v₂, hU, hV, he, hz, fun a ha b hb e hab => ?_⟩
          rcases lt_trichotomy a b with g | rfl | g
          · exact huniq a ha b hb g e
          · exact absurd hab (lt_irrefl _)
          · obtain ⟨rfl, rfl⟩ := huniq b hb a ha g e.symm
            exact absurd hz hab.not_gt
      refine ncard_eq_one.2 ⟨((0, 2 * Real.pi * A), 0, 2 * Real.pi * B), Set.ext fun y => ?_⟩
      refine ⟨fun hy => ?_, ?_⟩
      · obtain ⟨⟨q, θ⟩, q', θ'⟩ := y
        obtain rfl := Subsingleton.elim q 0
        obtain rfl := Subsingleton.elim q' 0
        obtain ⟨t, rfl⟩ := exists_eq_two_pi_mul θ
        obtain ⟨t', rfl⟩ := exists_eq_two_pi_mul θ'
        obtain ⟨m, m', e, hab⟩ := (mem_arcDoubles_linkAt hτI rfl rfl).1 hy
        obtain ⟨rfl, rfl⟩ := huniq' t (hin (hwin t m)) t' (hin (hwin t' m')) e hab
        exact mem_singleton _
      · rintro rfl
        exact (mem_arcDoubles_linkAt hτI rfl rfl).2 ⟨hA, hB, hAB, hz⟩
  refine ⟨?_, fun h2 => absurd h2 (by norm_num), fun h2 => absurd h2 (by norm_num),
    fun h3 => absurd h3 (by norm_num)⟩
  rcases lt_or_gt_of_ne hκ with hneg | hpos
  · exact .inr (.inl ⟨rfl, (key σ hσ hσI).1 (by nlinarith), (key τ hτ hτI).2 (by nlinarith)⟩)
  · exact .inl ⟨rfl, (key σ hσ hσI).2 (by nlinarith), (key τ hτ hτI).1 (by nlinarith)⟩

end FloerLinks.DiscArcs

end
