/-
The arcs of a moving link over a small disc about the place of an event.
-/
import Canon.Bridge.Proofs.Knot.Link
import Canon.Lemmas.FloerLinks.DiscArcs.StepShape
import Canon.Lemmas.FloerLinks.MorseFlat.RimBounds
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.DiscPerturbation
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Events

/-!
# Arcs about the place of an event

If at a time finitely many parameters of a moving link are over a point and each branch leaves it
with growing distance in both directions, then over every small enough round disc about the point
the link lies, at all times near, in one arc for each parameter, with ends that move continuously.

## Main definitions

* `FloerLinks.DiscArcs.HasEventShapes`: over small discs about a point the arcs on the two
  sides of a time carry the double points of a positive move.

## Main results

* `FloerLinks.DiscArcs.exists_eventArcs`: the arcs.
-/

noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff

open Diagram.PlaneDiagram (OnArc InArc)

namespace FloerLinks.DiscArcs

/-- The link of a moving link at a time, read with period `2π`. -/
abbrev linkAt (F : Canon.CurveFamily) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.numComponents :=
  Knot.Link.ofPeriodOne (F.link hτ) (Equiv.refl _)

/-- About the time `s`, over every small round disc about `y` the link lies in arcs with ends that
move continuously, and those before and after `s` carry the double points of a positive move. -/
def HasEventShapes (F : Canon.CurveFamily) (s : ℝ) (y : ℝ × ℝ) : Prop :=
  ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∃ (a : ℕ) (I : Fin a → Fin F.numComponents)
    (lo hi : Fin a → ℝ → ℝ) (η : ℝ), 0 < η ∧
    (∀ q, ContinuousOn (lo q) (Metric.ball s η) ∧ ContinuousOn (hi q) (Metric.ball s η)) ∧
    (∀ τ ∈ Metric.ball s η, ∀ hτ : τ ∈ Icc (0 : ℝ) 1,
      IsDiscArcs (linkAt F hτ) (Canon.roundDisc y r) I (fun q => lo q τ) fun q => hi q τ) ∧
    ∀ σ ∈ Metric.ball s η, ∀ τ ∈ Metric.ball s η, σ < s → s < τ →
      ∀ (hσ : σ ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1),
        IsArcsMove (linkAt F hσ) (linkAt F hτ) I (fun q => lo q σ) (fun q => hi q σ)
          I (fun q => lo q τ) fun q => hi q τ

variable {F : Canon.CurveFamily} {s : ℝ} {y : ℝ × ℝ}

/-- The shadow of the link read with period `2π` at the parameter `2π t` is that at `t`. -/
theorem planeProj_linkAt {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (i : Fin F.numComponents) (t : ℝ) :
    FoamCat.planeProj (linkAt F hτ i (2 * Real.pi * t)) = F.plane i (τ, t) := by
  have h : Real.pi⁻¹ * 2⁻¹ * (2 * Real.pi * t) = t := by field_simp
  simp [linkAt, Knot.Link.ofPeriodOne_apply, Canon.CurveFamily.link, FoamCat.planeProj, h]

/-- A number that is not whole keeps away from all whole numbers. -/
theorem exists_pos_le_abs_sub {d : ℝ} (hd : ∀ k : ℤ, d ≠ k) : ∃ δ > 0, ∀ k : ℤ, δ ≤ |d - k| :=
  ⟨|d - round d|, abs_pos.2 (sub_ne_zero.2 (hd _)), fun k => round_le d k⟩

/-- Where a function falls to a point and rises from it, of two larger values there are unique
parameters on the two sides. -/
theorem exists_two_roots {f : ℝ → ℝ} {p w c : ℝ} (hw : 0 < w) (hf : Continuous f)
    (hdown : StrictAntiOn f (Icc (p - w) p)) (hup : StrictMonoOn f (Icc p (p + w)))
    (hp : f p < c) (hl : c < f (p - w)) (hr : c < f (p + w)) :
    ∃ u ∈ Ioo (p - w) p, ∃ v ∈ Ioo p (p + w), f u = c ∧ f v = c ∧
      (∀ t ∈ Ioo u v, f t < c) ∧ ∀ t ∈ Icc (p - w) (p + w), t ∉ Icc u v → c < f t := by
  obtain ⟨u, hu, hfu⟩ := intermediate_value_Ioo' (show p - w ≤ p by linarith) hf.continuousOn
    ⟨hp, hl⟩
  obtain ⟨v, hv, hfv⟩ := intermediate_value_Ioo (show p ≤ p + w by linarith) hf.continuousOn
    ⟨hp, hr⟩
  refine ⟨u, hu, v, hv, hfu, hfv, fun t ht => ?_, fun t ht hno => ?_⟩
  · rcases le_total t p with htp | htp
    · exact hfu ▸ hdown (Ioo_subset_Icc_self hu) ⟨by linarith [hu.1, ht.1], htp⟩ ht.1
    · exact hfv ▸ hup ⟨htp, by linarith [hv.2, ht.2]⟩ (Ioo_subset_Icc_self hv) ht.2
  · rcases not_and_or.1 hno with h | h <;> rw [not_le] at h
    · exact hfu ▸ hdown ⟨ht.1, by linarith [hu.2]⟩ (Ioo_subset_Icc_self hu) h
    · exact hfv ▸ hup (Ioo_subset_Icc_self hv) ⟨by linarith [hv.1], ht.2⟩ h

variable {a : ℕ} {I : Fin a → Fin F.numComponents} {p : Fin a → ℝ}

/-- Windows about the parameters over the point on which the distance from it grows away from
them, each apart from all others up to whole turns. -/
theorem exists_windows (hsep : ∀ q q', Canon.SameParam (I q, p q) (I q', p q') → q = q')
    (hmono : ∀ q, ∀ᶠ t in 𝓝[≠] p q, 0 < (t - p q) * F.radialSpeed y (I q) (s, t))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ w > 0, w < ρ ∧ w < 1 / 4 ∧
      (∀ q q', I q = I q' → ∀ t ∈ Icc (p q - w) (p q + w), ∀ k : ℤ,
        t + k ∈ Icc (p q' - w) (p q' + w) → q = q') ∧
      ∀ q, ∀ t ∈ Icc (p q - w) (p q + w), t ≠ p q →
        0 < (t - p q) * F.radialSpeed y (I q) (s, t) := by
  have h₁ : ∀ q q', ∀ᶠ w in 𝓝[>] (0 : ℝ), I q = I q' → q ≠ q' →
      ∀ k : ℤ, 2 * w < |p q' - p q - k| := fun q q' => by
    by_cases h : I q = I q' ∧ q ≠ q'
    · obtain ⟨δ, hδ, hle⟩ := exists_pos_le_abs_sub (d := p q' - p q) fun k e =>
        h.2 (hsep q q' ⟨h.1, k, by linarith⟩)
      filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with w hw _ _ k
      linarith [hle k, hw.2]
    · exact Eventually.of_forall fun w h1 h2 => absurd ⟨h1, h2⟩ h
  have h₂ : ∀ q, ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (p q - w) (p q + w), t ≠ p q →
      0 < (t - p q) * F.radialSpeed y (I q) (s, t) := fun q => by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hmono q)
    filter_upwards [Ioo_mem_nhdsGT hδ] with w hw t ht hne
    exact hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
      linarith [ht.1, ht.2, hw.2], hne⟩
  have h₃ : ∀ᶠ w in 𝓝[>] (0 : ℝ), 0 < w ∧ w < ρ ∧ w < 1 / 4 := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hρ (by norm_num : (0 : ℝ) < 1 / 4))] with w hw
    exact ⟨hw.1, hw.2.trans_le (min_le_left _ _), hw.2.trans_le (min_le_right _ _)⟩
  obtain ⟨w, ⟨hw0, hwρ, hw4⟩, hw₁, hw₂⟩ :=
    (h₃.and ((eventually_all.2 fun q => eventually_all.2 fun q' => h₁ q q').and
      (eventually_all.2 h₂))).exists
  refine ⟨w, hw0, hwρ, hw4, fun q q' hI t ht k hk => ?_, hw₂⟩
  by_contra hne
  have := lt_abs.1 (hw₁ q q' hI hne k)
  rcases this with h | h <;> linarith [ht.1, ht.2, hk.1, hk.2]

/-- Small discs meet no branch off the windows, and their radii are below the distance at the
ends of the windows. -/
theorem exists_radius {w : ℝ} (hw : 0 < w)
    (hpre : ∀ (j : Fin F.numComponents) (t : ℝ), F.plane j (s, t) = y →
      ∃ q, Canon.SameParam (I q, p q) (j, t))
    (hend : ∀ q, 0 < F.sqDist y (I q) (s, p q - w) ∧ 0 < F.sqDist y (I q) (s, p q + w)) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
      (∀ q, r ^ 2 < F.sqDist y (I q) (s, p q - w) ∧ r ^ 2 < F.sqDist y (I q) (s, p q + w)) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (∃ q, I q = j ∧ ∃ k : ℤ, t + k ∈ Ioo (p q - w) (p q + w)) ∨
        r ^ 2 < F.sqDist y j (s, t) := by
  have hsmall : ∀ {c : ℝ}, 0 < c → ∀ᶠ r in 𝓝 (0 : ℝ), r ^ 2 < c := fun {c} hc =>
    (continuous_pow 2).continuousAt.eventually (gt_mem_nhds (by simpa using hc))
  have hout : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      (∃ q, I q = j ∧ ∃ k : ℤ, t + k ∈ Ioo (p q - w) (p q + w)) ∨
        r ^ 2 < F.sqDist y j (s, t) := by
    refine eventually_all.2 fun j => isCompact_Icc.eventually_forall_of_forall_eventually
      fun x _ => ?_
    by_cases hx : F.plane j (s, x) = y
    · obtain ⟨q, hI, k, hk⟩ := hpre j x hx
      dsimp only at hI hk
      have hev : ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), x), z.2 + (-k : ℤ) ∈ Ioo (p q - w) (p q + w) :=
        (continuous_snd.add continuous_const).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds
          (show x + ((-k : ℤ) : ℝ) ∈ Ioo (p q - w) (p q + w) by
            push_cast; constructor <;> linarith))
      exact hev.mono fun z hz => .inl ⟨q, hI, _, hz⟩
    · have hpos : (0 : ℝ) < F.sqDist y j (s, x) := by
        refine lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) fun h0 => hx ?_
        obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0.symm
        exact Prod.ext (sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 h1))
          (sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 h2))
      have hc : Continuous fun z : ℝ × ℝ => F.sqDist y j (s, z.2) - z.1 ^ 2 :=
        ((F.continuous_sqDist y j).comp (continuous_const.prodMk continuous_snd)).sub
          (continuous_fst.pow 2)
      exact ((hc.continuousAt (x := ((0 : ℝ), x))).eventually (lt_mem_nhds (show (0 : ℝ) <
        F.sqDist y j (s, x) - (0 : ℝ) ^ 2 by simpa using hpos))).mono
          fun z hz => .inr (sub_pos.1 hz)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((eventually_all.2 fun q => (hsmall (hend q).1).and (hsmall (hend q).2)).and hout)
  exact ⟨δ, hδ, fun r hr => hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact hr.2)⟩

/-- **Arcs about the place of an event.**  Over small discs about a point over which the link has
finitely many parameters, the branches leaving it with growing distance, the link lies at times
near in one arc about each parameter, with ends that move continuously. -/
theorem exists_eventArcs (hs : s ∈ Ioo (0 : ℝ) 1)
    (hpre : ∀ (j : Fin F.numComponents) (t : ℝ), F.plane j (s, t) = y →
      ∃ q, Canon.SameParam (I q, p q) (j, t))
    (hat : ∀ q, F.plane (I q) (s, p q) = y)
    (hsep : ∀ q q', Canon.SameParam (I q, p q) (I q', p q') → q = q')
    (hmono : ∀ q, ∀ᶠ t in 𝓝[≠] p q, 0 < (t - p q) * F.radialSpeed y (I q) (s, t))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∃ (lo hi : Fin a → ℝ → ℝ) (η ε : ℝ), 0 < η ∧ 0 < ε ∧
      Metric.ball s η ⊆ Icc (0 : ℝ) 1 ∧
      (∀ q, ContinuousOn (lo q) (Metric.ball s η) ∧ ContinuousOn (hi q) (Metric.ball s η)) ∧
      ∀ τ ∈ Metric.ball s η, ∀ hτ : τ ∈ Icc (0 : ℝ) 1,
        IsDiscArcs (linkAt F hτ) (Canon.roundDisc y r) I (fun q => lo q τ) (fun q => hi q τ) ∧
          ∀ q, 2 * Real.pi * (p q - ρ) < lo q τ ∧ lo q τ < 2 * Real.pi * (p q - ε) ∧
            2 * Real.pi * (p q + ε) < hi q τ ∧ hi q τ < 2 * Real.pi * (p q + ρ) := by
  classical
  obtain ⟨w, hw, hwρ, hw4, hdisj, hspeed⟩ := exists_windows hsep hmono hρ
  set f : Fin a → ℝ → ℝ → ℝ := fun q τ t => F.sqDist y (I q) (τ, t) with hf
  have hfc : ∀ q τ, Continuous (f q τ) := fun q τ =>
    (F.continuous_sqDist y (I q)).comp (continuous_const.prodMk continuous_id)
  have hfd : ∀ q τ t, HasDerivAt (f q τ) (2 * F.radialSpeed y (I q) (τ, t)) t :=
    fun q τ t => F.hasDerivAt_sqDist y (I q) τ t
  have hzero : ∀ q, f q s (p q) = 0 := fun q => by
    simp [f, Canon.CurveFamily.sqDist, hat q]
  have hdown : ∀ q, StrictAntiOn (f q s) (Icc (p q - w) (p q)) := fun q =>
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) (hfc q s).continuousOn
      (fun t _ => (hfd q s t).hasDerivWithinAt) fun t ht => by
        rw [interior_Icc] at ht
        nlinarith [hspeed q t ⟨ht.1.le, by linarith [ht.2]⟩ ht.2.ne, ht.2]
  have hup : ∀ q, StrictMonoOn (f q s) (Icc (p q) (p q + w)) := fun q =>
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (hfc q s).continuousOn
      (fun t _ => (hfd q s t).hasDerivWithinAt) fun t ht => by
        rw [interior_Icc] at ht
        nlinarith [hspeed q t ⟨by linarith [ht.1], ht.2.le⟩ ht.1.ne', ht.1]
  obtain ⟨r₀, hr₀, hrad⟩ := exists_radius hw hpre fun q =>
    ⟨by have := hdown q ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : p q - w < p q)
        rwa [hzero] at this,
      by have := hup q ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : p q < p q + w)
         rwa [hzero] at this⟩
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨hend, hout⟩ := hrad r hr
  have hr2 : (0 : ℝ) < r ^ 2 := pow_pos hr.1 2
  choose u hu v hv hfu hfv hin hoff using fun q => exists_two_roots hw (hfc q s) (hdown q) (hup q)
    (by rw [hzero]; exact hr2) (hend q).1 (hend q).2
  -- margins about the roots
  obtain ⟨e, he, hmarg⟩ : ∃ e > 0, ∀ q, p q - w + e < u q ∧ u q + e < p q ∧ p q < v q - e ∧
      v q + e < p q + w := by
    have hev : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ q, p q - w + e < u q ∧ u q + e < p q ∧ p q < v q - e ∧
        v q + e < p q + w :=
      eventually_all.2 fun q =>
        ((continuous_const.add continuous_id).continuousAt.eventually
          (gt_mem_nhds (by simpa using (hu q).1))).and
        (((continuous_const.add continuous_id).continuousAt.eventually
          (gt_mem_nhds (by simpa using (hu q).2))).and
        (((continuous_const.sub continuous_id).continuousAt.eventually
          (lt_mem_nhds (by simpa using (hv q).1))).and
        ((continuous_const.add continuous_id).continuousAt.eventually
          (gt_mem_nhds (by simpa using (hv q).2)))))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨δ / 2, half_pos hδ, hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
                                         linarith)⟩
  have hspeedc : ∀ q, Continuous fun z : ℝ × ℝ => F.radialSpeed y (I q) z := fun q => by
    have h := (F.contDiff_plane (I q)).continuous
    have h' := (Canon.contDiff_partialParam (F.contDiff_plane (I q))).continuous
    unfold Canon.CurveFamily.radialSpeed
    fun_prop
  have hnear : ∀ᶠ τ in 𝓝 s, (∀ q,
      (∀ t ∈ Icc (u q - e) (u q + e), F.radialSpeed y (I q) (τ, t) < 0) ∧
      (∀ t ∈ Icc (v q - e) (v q + e), 0 < F.radialSpeed y (I q) (τ, t)) ∧
      (∀ t ∈ Icc (u q + e) (v q - e), f q τ t < r ^ 2) ∧
      (∀ t ∈ Icc (p q - w) (u q - e), r ^ 2 < f q τ t) ∧
      ∀ t ∈ Icc (v q + e) (p q + w), r ^ 2 < f q τ t) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (∃ q, I q = j ∧ ∃ k : ℤ, t + k ∈ Ioo (p q - w) (p q + w)) ∨
        r ^ 2 < F.sqDist y j (τ, t) := by
    refine (eventually_all.2 fun q => ?_).and (eventually_all.2 fun j => ?_)
    · obtain ⟨m1, m2, m3, m4⟩ := hmarg q
      refine (isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_).and
        ((isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_).and
        ((isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_).and
        ((isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_).and
        (isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_))))
      · refine (hspeedc q).continuousAt.eventually (gt_mem_nhds ?_)
        have := hspeed q t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith [ht.2])
        nlinarith [ht.2]
      · refine (hspeedc q).continuousAt.eventually (lt_mem_nhds ?_)
        have := hspeed q t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith [ht.1])
        nlinarith [ht.1]
      · exact (F.continuous_sqDist y (I q)).continuousAt.eventually
          (gt_mem_nhds (hin q t ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      · exact (F.continuous_sqDist y (I q)).continuousAt.eventually
          (lt_mem_nhds (hoff q t ⟨ht.1, by linarith [ht.2, (hv q).2, (hu q).2, (hv q).1]⟩
            fun h => by linarith [h.1, ht.2]))
      · exact (F.continuous_sqDist y (I q)).continuousAt.eventually
          (lt_mem_nhds (hoff q t ⟨by linarith [ht.1, (hu q).1, (hu q).2, (hv q).1], ht.2⟩
            fun h => by linarith [h.2, ht.1]))
    · refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
      rcases hout j t ht with ⟨q, hI, k, hk⟩ | h
      · have hev : ∀ᶠ z : ℝ × ℝ in 𝓝 (s, t), z.2 + k ∈ Ioo (p q - w) (p q + w) :=
          (continuous_snd.add continuous_const).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hk)
        exact hev.mono fun z hz => .inl ⟨q, hI, k, hz⟩
      · exact ((F.continuous_sqDist y j).continuousAt.eventually (lt_mem_nhds h)).mono
          fun z hz => .inr hz
  obtain ⟨η, hη, hball⟩ :=
    Metric.eventually_nhds_iff.1 (hnear.and (Ioo_mem_nhds hs.1 hs.2))
  -- the moving roots
  have hroots : ∀ q, ∀ τ ∈ Metric.ball s η,
      ∃ l ∈ Ioo (u q - e) (u q + e), ∃ h ∈ Ioo (v q - e) (v q + e),
        f q τ l = r ^ 2 ∧ f q τ h = r ^ 2 ∧
        (∀ t ∈ Ioo l h, f q τ t < r ^ 2) ∧
        (∀ t ∈ Icc (p q - w) (p q + w), t ∉ Icc l h → r ^ 2 < f q τ t) ∧
        StrictAntiOn (f q τ) (Icc (u q - e) (u q + e)) ∧
        StrictMonoOn (f q τ) (Icc (v q - e) (v q + e)) := fun q τ hτ => by
    obtain ⟨m1, m2, m3, m4⟩ := hmarg q
    obtain ⟨sd, su, si, ol, or'⟩ := (hball hτ).1.1 q
    have ad : StrictAntiOn (f q τ) (Icc (u q - e) (u q + e)) :=
      strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) (hfc q τ).continuousOn
        (fun t _ => (hfd q τ t).hasDerivWithinAt) fun t ht => by
          linarith [sd t (interior_subset ht)]
    have au : StrictMonoOn (f q τ) (Icc (v q - e) (v q + e)) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (hfc q τ).continuousOn
        (fun t _ => (hfd q τ t).hasDerivWithinAt) fun t ht => by
          linarith [su t (interior_subset ht)]
    obtain ⟨l, hl, hfl⟩ := intermediate_value_Ioo' (show u q - e ≤ u q + e by linarith)
      (hfc q τ).continuousOn ⟨si _ ⟨le_rfl, by linarith [(hu q).2, (hv q).1]⟩,
        ol _ ⟨by linarith, le_rfl⟩⟩
    obtain ⟨h, hh, hfh⟩ := intermediate_value_Ioo (show v q - e ≤ v q + e by linarith)
      (hfc q τ).continuousOn ⟨si _ ⟨by linarith [(hu q).2, (hv q).1], le_rfl⟩,
        or' _ ⟨le_rfl, by linarith⟩⟩
    refine ⟨l, hl, h, hh, hfl, hfh, fun t ht => ?_, fun t ht hno => ?_, ad, au⟩
    · by_cases h1 : t ≤ u q + e
      · exact hfl ▸ ad (Ioo_subset_Icc_self hl) ⟨by linarith [hl.1, ht.1], h1⟩ ht.1
      by_cases h2 : v q - e ≤ t
      · exact hfh ▸ au ⟨h2, by linarith [hh.2, ht.2]⟩ (Ioo_subset_Icc_self hh) ht.2
      · exact si t ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩
    · rcases not_and_or.1 hno with h1 | h1 <;> rw [not_le] at h1
      · by_cases h2 : u q - e ≤ t
        · exact hfl ▸ ad ⟨h2, by linarith [hl.2]⟩ (Ioo_subset_Icc_self hl) h1
        · exact ol t ⟨ht.1, (not_le.1 h2).le⟩
      · by_cases h2 : t ≤ v q + e
        · exact hfh ▸ au (Ioo_subset_Icc_self hh) ⟨by linarith [hh.1], h2⟩ h1
        · exact or' t ⟨(not_le.1 h2).le, ht.2⟩
  choose l hl h hh hfl hfh hins houts had hau using hroots
  set lo : Fin a → ℝ → ℝ := fun q τ =>
    if hτ : τ ∈ Metric.ball s η then 2 * Real.pi * l q τ hτ else 0
  set hi : Fin a → ℝ → ℝ := fun q τ =>
    if hτ : τ ∈ Metric.ball s η then 2 * Real.pi * h q τ hτ else 0
  have hlo : ∀ q τ (hτ : τ ∈ Metric.ball s η), lo q τ = 2 * Real.pi * l q τ hτ :=
    fun q τ hτ => dif_pos hτ
  have hhi : ∀ q τ (hτ : τ ∈ Metric.ball s η), hi q τ = 2 * Real.pi * h q τ hτ :=
    fun q τ hτ => dif_pos hτ
  obtain ⟨ε, hε, hεq⟩ : ∃ ε > 0, ∀ q, ε < p q - (u q + e) ∧ ε < v q - e - p q := by
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ q, ε < p q - (u q + e) ∧ ε < v q - e - p q :=
      eventually_all.2 fun q => (gt_mem_nhds (sub_pos.2 (hmarg q).2.1)).and
        (gt_mem_nhds (sub_pos.2 (hmarg q).2.2.1))
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨δ / 2, half_pos hδ, hb (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
                                      linarith)⟩
  have h2π := Real.two_pi_pos
  refine ⟨lo, hi, η, ε, hη, hε, fun τ hτ => Ioo_subset_Icc_self (hball hτ).2, fun q => ⟨?_, ?_⟩,
    fun τ hτ hτI => ⟨?_, fun q => ?_⟩⟩
  · -- the left ends move continuously
    intro τ₁ hτ₁
    refine ContinuousAt.continuousWithinAt (Metric.tendsto_nhds.2 fun δ hδ => ?_)
    set δ' := min (δ / (2 * Real.pi) / 2) (min (l q τ₁ hτ₁ - (u q - e)) (u q + e - l q τ₁ hτ₁))
    have hδ' : 0 < δ' := lt_min (by positivity)
      (lt_min (sub_pos.2 (hl q τ₁ hτ₁).1) (sub_pos.2 (hl q τ₁ hτ₁).2))
    have hm1 : δ' ≤ l q τ₁ hτ₁ - (u q - e) := (min_le_right _ _).trans (min_le_left _ _)
    have hm2 : δ' ≤ u q + e - l q τ₁ hτ₁ := (min_le_right _ _).trans (min_le_right _ _)
    have h₁ := had q τ₁ hτ₁ ⟨by linarith, by linarith⟩ ⟨(hl q τ₁ hτ₁).1.le, (hl q τ₁ hτ₁).2.le⟩
      (show l q τ₁ hτ₁ - δ' < l q τ₁ hτ₁ by linarith)
    have h₂ := had q τ₁ hτ₁ ⟨(hl q τ₁ hτ₁).1.le, (hl q τ₁ hτ₁).2.le⟩ ⟨by linarith, by linarith⟩
      (show l q τ₁ hτ₁ < l q τ₁ hτ₁ + δ' by linarith)
    rw [hfl] at h₁ h₂
    have hc : ∀ t, Continuous fun τ => f q τ t := fun t =>
      (F.continuous_sqDist y (I q)).comp (continuous_id.prodMk continuous_const)
    filter_upwards [Metric.isOpen_ball.mem_nhds hτ₁,
      (hc (l q τ₁ hτ₁ - δ')).continuousAt.eventually (lt_mem_nhds h₁),
      (hc (l q τ₁ hτ₁ + δ')).continuousAt.eventually (gt_mem_nhds h₂)] with τ hτ g₁ g₂
    have a₁ : l q τ₁ hτ₁ - δ' < l q τ hτ := by
      by_contra hle
      exact (hfl q τ hτ).not_gt ((had q τ hτ).antitoneOn ⟨(hl q τ hτ).1.le, (hl q τ hτ).2.le⟩
        ⟨by linarith, by linarith⟩ (not_lt.1 hle) |>.trans_lt' g₁)
    have a₂ : l q τ hτ < l q τ₁ hτ₁ + δ' := by
      by_contra hle
      exact (hfl q τ hτ).not_lt (((had q τ hτ).antitoneOn ⟨by linarith, by linarith⟩
        ⟨(hl q τ hτ).1.le, (hl q τ hτ).2.le⟩ (not_lt.1 hle)).trans_lt g₂)
    rw [Real.dist_eq, hlo q τ hτ, hlo q τ₁ hτ₁, ← mul_sub, abs_mul, abs_of_pos h2π,
      ← lt_div_iff₀' h2π, abs_lt]
    have := min_le_left (δ / (2 * Real.pi) / 2)
      (min (l q τ₁ hτ₁ - (u q - e)) (u q + e - l q τ₁ hτ₁))
    have : 0 < δ / (2 * Real.pi) := by positivity
    constructor <;> linarith
  · -- the right ends move continuously
    intro τ₁ hτ₁
    refine ContinuousAt.continuousWithinAt (Metric.tendsto_nhds.2 fun δ hδ => ?_)
    set δ' := min (δ / (2 * Real.pi) / 2) (min (h q τ₁ hτ₁ - (v q - e)) (v q + e - h q τ₁ hτ₁))
    have hδ' : 0 < δ' := lt_min (by positivity)
      (lt_min (sub_pos.2 (hh q τ₁ hτ₁).1) (sub_pos.2 (hh q τ₁ hτ₁).2))
    have hm1 : δ' ≤ h q τ₁ hτ₁ - (v q - e) := (min_le_right _ _).trans (min_le_left _ _)
    have hm2 : δ' ≤ v q + e - h q τ₁ hτ₁ := (min_le_right _ _).trans (min_le_right _ _)
    have h₁ := hau q τ₁ hτ₁ ⟨by linarith, by linarith⟩ ⟨(hh q τ₁ hτ₁).1.le, (hh q τ₁ hτ₁).2.le⟩
      (show h q τ₁ hτ₁ - δ' < h q τ₁ hτ₁ by linarith)
    have h₂ := hau q τ₁ hτ₁ ⟨(hh q τ₁ hτ₁).1.le, (hh q τ₁ hτ₁).2.le⟩ ⟨by linarith, by linarith⟩
      (show h q τ₁ hτ₁ < h q τ₁ hτ₁ + δ' by linarith)
    rw [hfh] at h₁ h₂
    have hc : ∀ t, Continuous fun τ => f q τ t := fun t =>
      (F.continuous_sqDist y (I q)).comp (continuous_id.prodMk continuous_const)
    filter_upwards [Metric.isOpen_ball.mem_nhds hτ₁,
      (hc (h q τ₁ hτ₁ - δ')).continuousAt.eventually (gt_mem_nhds h₁),
      (hc (h q τ₁ hτ₁ + δ')).continuousAt.eventually (lt_mem_nhds h₂)] with τ hτ g₁ g₂
    have a₁ : h q τ₁ hτ₁ - δ' < h q τ hτ := by
      by_contra hle
      exact (hfh q τ hτ).not_lt (((hau q τ hτ).monotoneOn ⟨(hh q τ hτ).1.le, (hh q τ hτ).2.le⟩
        ⟨by linarith, by linarith⟩ (not_lt.1 hle)).trans_lt g₁)
    have a₂ : h q τ hτ < h q τ₁ hτ₁ + δ' := by
      by_contra hle
      exact (hfh q τ hτ).not_gt (g₂.trans_le ((hau q τ hτ).monotoneOn ⟨by linarith, by linarith⟩
        ⟨(hh q τ hτ).1.le, (hh q τ hτ).2.le⟩ (not_lt.1 hle)))
    rw [Real.dist_eq, hhi q τ hτ, hhi q τ₁ hτ₁, ← mul_sub, abs_mul, abs_of_pos h2π,
      ← lt_div_iff₀' h2π, abs_lt]
    have := min_le_left (δ / (2 * Real.pi) / 2)
      (min (h q τ₁ hτ₁ - (v q - e)) (v q + e - h q τ₁ hτ₁))
    have : 0 < δ / (2 * Real.pi) := by positivity
    constructor <;> linarith
  · -- the link lies over the disc in the arcs
    have hwin : ∀ q, p q - w < l q τ hτ ∧ l q τ hτ < p q ∧ p q < h q τ hτ ∧ h q τ hτ < p q + w :=
      fun q => by
        obtain ⟨m1, m2, m3, m4⟩ := hmarg q
        exact ⟨by linarith [(hl q τ hτ).1], by linarith [(hl q τ hτ).2],
          by linarith [(hh q τ hτ).1], by linarith [(hh q τ hτ).2]⟩
    have hkey : ∀ (j : Fin F.numComponents) (t : ℝ),
        (F.sqDist y j (τ, t) ≤ r ^ 2 ↔
            ∃ q, j = I q ∧ ∃ k : ℤ, t + k ∈ Icc (l q τ hτ) (h q τ hτ)) ∧
          (F.sqDist y j (τ, t) < r ^ 2 ↔
            ∃ q, j = I q ∧ ∃ k : ℤ, t + k ∈ Ioo (l q τ hτ) (h q τ hτ)) := fun j t => by
      have hval : ∀ q (k : ℤ), j = I q → F.sqDist y j (τ, t) = f q τ (t + k) := fun q k e => by
        rw [e]; exact (F.sqDist_add_int y (I q) τ t k).symm
      have himp : F.sqDist y j (τ, t) ≤ r ^ 2 →
          ∃ q, j = I q ∧ ∃ k : ℤ, t + k ∈ Icc (l q τ hτ) (h q τ hτ) := fun hle => by
        rcases (hball hτ).1.2 j (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ with
          ⟨q, hI, k, hk⟩ | hlt
        · refine ⟨q, hI.symm, k - ⌊t⌋, by_contra fun hno => ?_⟩
          have e : t + ((k - ⌊t⌋ : ℤ) : ℝ) = Int.fract t + k := by
            rw [Int.fract]; push_cast; ring
          have := houts q τ hτ _ (e ▸ Ioo_subset_Icc_self hk) hno
          rw [← hval q _ hI.symm] at this
          exact this.not_ge hle
        · rw [← F.sqDist_add_int y j τ (Int.fract t) ⌊t⌋, Int.fract_add_floor] at hlt
          exact absurd hle hlt.not_ge
      refine ⟨⟨himp, fun ⟨q, hI, k, hk⟩ => ?_⟩, ⟨fun hlt => ?_, fun ⟨q, hI, k, hk⟩ => ?_⟩⟩
      · rw [hval q k hI]
        rcases hk.1.eq_or_lt with e₁ | e₁
        · rw [← e₁, hfl]
        rcases hk.2.eq_or_lt with e₂ | e₂
        · rw [e₂, hfh]
        exact (hins q τ hτ _ ⟨e₁, e₂⟩).le
      · obtain ⟨q, hI, k, hk⟩ := himp hlt.le
        rw [hval q k hI] at hlt
        exact ⟨q, hI, k, hk.1.lt_of_ne fun e₁ => hlt.ne (by rw [← e₁, hfl]),
          hk.2.lt_of_ne fun e₂ => hlt.ne (by rw [e₂, hfh])⟩
      · rw [hval q k hI]
        exact hins q τ hτ _ hk
    have hconv : ∀ (θ : ℝ) (q : Fin a) (k : ℤ),
        (θ + k * (2 * Real.pi) ∈ Icc (lo q τ) (hi q τ) ↔
          θ / (2 * Real.pi) + k ∈ Icc (l q τ hτ) (h q τ hτ)) ∧
        (θ + k * (2 * Real.pi) ∈ Ioo (lo q τ) (hi q τ) ↔
          θ / (2 * Real.pi) + k ∈ Ioo (l q τ hτ) (h q τ hτ)) := fun θ q k => by
      have e : θ + k * (2 * Real.pi) = 2 * Real.pi * (θ / (2 * Real.pi) + k) := by field_simp
      simp only [mem_Icc, mem_Ioo, hlo q τ hτ, hhi q τ hτ, e, mul_le_mul_iff_of_pos_left h2π,
        mul_lt_mul_iff_of_pos_left h2π, and_self]
    have hproj : ∀ (j : Fin F.numComponents) (θ : ℝ),
        FoamCat.planeProj (linkAt F hτI j θ) = F.plane j (τ, θ / (2 * Real.pi)) := fun j θ => by
      rw [← planeProj_linkAt hτI, mul_div_cancel₀ _ h2π.ne']
    refine ⟨fun q => ?_, fun q => ?_, fun j θ => ?_, fun j θ => ?_, fun q q' j θ h₁ h₂ => ?_⟩
    · rw [hlo q τ hτ, hhi q τ hτ]
      exact mul_lt_mul_of_pos_left (by linarith [(hwin q).2.1, (hwin q).2.2.1]) h2π
    · rw [hlo q τ hτ, hhi q τ hτ, ← mul_add_one]
      exact mul_lt_mul_of_pos_left
        (by linarith [(hwin q).1, (hwin q).2.2.2]) h2π
    · rw [hproj]
      refine (hkey j (θ / (2 * Real.pi))).1.trans (exists_congr fun q => ?_)
      exact and_congr_right fun _ => exists_congr fun k => (hconv θ q k).1.symm
    · rw [hproj, show Canon.roundDisc y r = FoamCat.roundDisc y r from rfl,
        MorseFlat.mem_interior_iff_discFun hr.1.ne', MorseFlat.discFun, sub_neg]
      refine (hkey j (θ / (2 * Real.pi))).2.trans (exists_congr fun q => ?_)
      exact and_congr_right fun _ => exists_congr fun k => (hconv θ q k).2.symm
    · obtain ⟨rfl, k, hk⟩ := h₁
      obtain ⟨hI, k', hk'⟩ := h₂
      rw [(hconv θ q k).1] at hk
      rw [(hconv θ q' k').1] at hk'
      refine hdisj q q' hI (θ / (2 * Real.pi) + k) ⟨?_, ?_⟩ (k' - k) ?_
      · linarith [hk.1, (hwin q).1]
      · linarith [hk.2, (hwin q).2.2.2]
      · push_cast
        rw [add_assoc, add_sub_cancel]
        exact ⟨by linarith [hk'.1, (hwin q').1], by linarith [hk'.2, (hwin q').2.2.2]⟩
  · obtain ⟨m1, m2, m3, m4⟩ := hmarg q
    rw [hlo q τ hτ, hhi q τ hτ]
    exact ⟨mul_lt_mul_of_pos_left (by linarith [(hl q τ hτ).1]) h2π,
      mul_lt_mul_of_pos_left (by linarith [(hl q τ hτ).2, (hεq q).1]) h2π,
      mul_lt_mul_of_pos_left (by linarith [(hh q τ hτ).1, (hεq q).2]) h2π,
      mul_lt_mul_of_pos_left (by linarith [(hh q τ hτ).2]) h2π⟩

end FloerLinks.DiscArcs

end
