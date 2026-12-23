/-
Coordinates of the lines near a degenerate chord.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.SheetLines
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.Sheets

/-!
# The lines near a degenerate chord

## Main results

* `KnotContact.exists_isFoldFamily`: coordinates near a chord between two sheets.
* `KnotContact.HasSimpleFolds.exists_isFoldFamily`: **coordinates near a degenerate chord.**
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

open Compactness (relDist)

private theorem norm_sub_le_relDist {x y : Phase} (hx : ‖x.2‖ = 1) : ‖y - x‖ ≤ relDist y x := by
  rw [relDist, hx, inv_one, one_mul]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

/-- If the difference of the support functions of the two sheets at the ends of a chord has a simple
fold, the lines near the chord have coordinates as near a chord where two chords are born.  They can
be chosen as near the chord as one likes. -/
theorem exists_isFoldFamily {L : ℝ → Set Phase} {t₀ b ρ ϱ η : ℝ} {x : Phase}
    {q q' : ℝ × Space → Space} {e : Fin 3 → Space} (hb : 0 < b) (he : Orthonormal ℝ e)
    (hx : e 0 = x.2) (hcone : ∀ t, ∀ y ∈ L t, ∀ c : ℝ, 0 < c → scaleFibre c y ∈ L t)
    (hclosed : ∀ y ∈ closure {y : ℝ × Phase | y.2 ∈ L y.1}, y.2.2 ≠ 0 → y.2 ∈ L y.1)
    (hlines : ∀ z ∈ Ioo 0 b, reebFlow z x ∉ L t₀) (hq : IsSheet L t₀ x ρ q)
    (hq' : IsSheet L t₀ (reebFlow b x) ρ q')
    (hfold : IsFoldPoint
      (fun t u => ⟪q' (t, unitChart e u) - q (t, unitChart e u), unitChart e u⟫) t₀ 0)
    (hϱ : 0 < ϱ) (hη : 0 < η) :
    ∃ (G : ℝ → LineFamily) (τ : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (σ r ε δ : ℝ),
      IsFoldFamily L t₀ x b G τ h σ r ϱ ε δ ∧ ∀ a ∈ Icc 0 δ, ∀ y ∈ (G a).region (2 * r) b,
        ∃ z ∈ Icc 0 b, ∃ s > 0, relDist y (scaleFibre s (reebFlow z x)) < η := by
  obtain ⟨σ, ε, r₁, δ₁, τ, E, R, k, h, hσ, hmono, hnot⟩ := exists_isFoldChart he hx hq hq' hfold hϱ
  have hx1 : ‖x.2‖ = 1 := hx ▸ he.1 0
  have h1 : ∀ᶠ y : ℝ × ℂ × ℂ in 𝓝 0, |R (y.1, y.2.1.re) * arcHeight ϱ y.1 y.2.1.re| < 1 / 8 :=
    (Continuous.tendsto' (by fun_prop : Continuous fun y : ℝ × ℂ × ℂ => (y.1, y.2.1.re)) 0 0
      rfl).eventually h.eventually_abs_lt
  obtain ⟨r₂, hr₂, h2⟩ := Metric.eventually_nhds_iff_ball.1 ((h.eventually_mem_iff hb hq hq' hx1
    hclosed hlines).and (h1.and (h.eventually_exists_relDist_lt hq hx1 hb hη)))
  obtain ⟨r, hr, hr'⟩ := exists_between (half_pos (lt_min (lt_min (lt_min h.radius_pos hr₂)
    (lt_min one_pos hb)) (lt_min (half_pos hq.pos) (half_pos hη))))
  simp only [lt_div_iff₀ (two_pos (α := ℝ)), lt_min_iff] at hr'
  obtain ⟨⟨⟨hr1, hr2⟩, hr3, hr4⟩, hr5, hr6⟩ := hr'
  have h3 : ∀ᶠ a in 𝓝 0, |k a 0 - b| < r / 8 := by
    have h4 := (h.tendsto_length hq hq' hx1).comp (Continuous.tendsto'
      (by fun_prop : Continuous fun a : ℝ => (a, (0 : ℝ), (0 : ℝ))) 0 0 rfl)
    simpa [Real.dist_eq] using Metric.tendsto_nhds.1 h4 (r / 8) (by positivity)
  obtain ⟨δ₂, hδ₂, h4⟩ := Metric.eventually_nhds_iff_ball.1
    (h.eventually_forall_mem_region (b := b) hq hr (by linarith))
  obtain ⟨δ₃, hδ₃, h3⟩ := Metric.eventually_nhds_iff_ball.1 h3
  obtain ⟨δ₄, hδ₄, h5⟩ := Metric.eventually_nhds_iff_ball.1 hnot
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (half_pos (lt_min (lt_min h.pos hr)
    (lt_min hδ₂ (lt_min hδ₃ hδ₄))))
  simp only [lt_div_iff₀ (two_pos (α := ℝ)), lt_min_iff] at hδ'
  obtain ⟨⟨hδ1, hδ2⟩, hδ3, hδ4, hδ5⟩ := hδ'
  have ha1 : ∀ a ∈ Icc 0 δ, a ∈ Ioo (-δ₁) δ₁ := fun a ha => ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have ha2 : ∀ a ∈ Icc 0 δ, ∀ ζ ∈ ball (0 : ℂ × ℂ) (2 * r), (a, ζ) ∈ ball (0 : ℝ × ℂ × ℂ) r₂ := by
    intro a ha ζ hζ
    rw [mem_ball_zero_iff] at *
    rw [Prod.norm_mk, Real.norm_eq_abs, abs_of_nonneg ha.1]
    exact max_lt (by linarith [ha.2]) (by linarith)
  refine ⟨sheetLines q τ E R, τ, k, σ, r, ε, δ, ⟨hδ, hσ, h.time_zero, ?_, ?_, ?_, fun a ha => ?_,
    fun a ha => ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact h.contDiffOn_time.continuousOn.mono ha1
  · exact hmono.mono fun a ha => ⟨ha.1, (ha1 a ha).2⟩
  · exact h.isDirected.contDiffOn_lines.mono (prod_mono (Ioo_subset_Ioo (by linarith) (by linarith))
      (ball_subset_ball (by linarith)))
  · exact (h.isDirected.mono le_rfl (by linarith)).isContact (ha1 a ha) (by linarith) b
  · refine ⟨(h.isDirected.mono le_rfl (by linarith)).isContact (ha1 a ha) hr b, by linarith,
      by linarith, by linarith [h.radius_lt], ha.1, by linarith [ha.2], h.abs_eq_one,
      fun s hs => ?_, fun s hs => h.hasDerivAt a (ha1 a ha) s
        ⟨by linarith [hs.1], by linarith [hs.2]⟩, fun ζ hζ z hz t ht => ?_⟩
    · have h6 := (convex_Ioo (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1 / 8)
        (fun s hs => (h.hasDerivAt a (ha1 a ha) s
          ⟨by linarith [hs.1], by linarith [hs.2]⟩).hasDerivWithinAt)
        (fun s hs => (h2 _ (ha2 a ha (s, 0) ?_)).2.1.le) ⟨neg_lt_zero.2 hr, hr⟩ hs
      · have h7 := h3 a (by rw [mem_ball_zero_iff, Real.norm_of_nonneg ha.1]; linarith [ha.2])
        have h8 := abs_lt.2 hs
        rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h6
        linarith [abs_sub_le (k a s) (k a 0) b]
      · simpa using (abs_lt.2 hs).trans (by linarith)
    · have h6 : scaleFibre t ((sheetLines q τ E R a).point ζ z 1) =
          (sheetLines q τ E R a).point ζ z t := by simp [scaleFibre, LineFamily.point]
      have h7 : scaleFibre t⁻¹ ((sheetLines q τ E R a).point ζ z t) =
          (sheetLines q τ E R a).point ζ z 1 := by
        simp [scaleFibre, LineFamily.point, smul_smul, ht.ne']
      rw [← (h2 _ (ha2 a ha ζ (ball_subset_ball (by linarith) hζ))).1 z
        ⟨by linarith [hz.1], by linarith [hz.2]⟩]
      exact ⟨fun h => h7 ▸ hcone _ _ h _ (inv_pos.2 ht), fun h => h6 ▸ hcone _ _ h _ ht⟩
  · rw [h.point_zero hq]
    simp [reebFlow]
  · intro a ha z hz y hy
    rw [h.point_zero hq] at hy
    have h6 := h4 (a, y - reebFlow z x) ?_ z hz
    · rwa [add_sub_cancel] at h6
    · rw [mem_ball_zero_iff, Prod.norm_mk, Real.norm_of_nonneg ha.1]
      exact max_lt (by linarith [ha.2])
        ((norm_sub_le_relDist (x := reebFlow z x) hx1).trans_lt (by linarith))
  · intro t ht htδ y hy hy1 hyx T hT
    refine h5 (t, y, T) ?_ ht hy1 hy
    have h6 : |t - t₀| < δ := by
      rwa [abs_sub_comm, ← one_mul |t₀ - t|, ← hσ, ← abs_mul, abs_of_pos ht]
    have h7 := norm_sub_le_relDist (x := x) (y := y) hx1
    rw [mem_ball, dist_eq_norm, Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.norm_mk, Prod.norm_mk]
    exact max_lt (h6.trans (by linarith)) (max_lt (by linarith) (hT.trans_lt (by linarith)))
  · rintro a ha y ⟨ζ, hζ, z, hz, t, ht, rfl⟩
    obtain ⟨z', hz', h6⟩ :=
      (h2 _ (ha2 a ha ζ hζ)).2.2 z ⟨by linarith [hz.1], by linarith [hz.2]⟩ t ht
    exact ⟨z', hz', t, ht, h6⟩

variable {F : ℝ → SpaceKnot} {P : ℝ → Space} {t₀ : ℝ}

/-- The cones over the links of a family are closed, off the zero covectors. -/
theorem mem_of_mem_closure (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2) (hP : Continuous P)
    {y : ℝ × Phase}
    (hy : y ∈ closure {y : ℝ × Phase | y.2 ∈ conormalCone (F y.1) ∪ fibreCone (P y.1)})
    (h0 : y.2.2 ≠ 0) : y.2 ∈ conormalCone (F y.1) ∪ fibreCone (P y.1) := by
  by_contra h
  have h1 : ∀ᶠ y' in 𝓝 y, ∀ s ∈ Icc 0 (2 * Real.pi),
      (F y'.1 0 s - y'.2.1, ⟪y'.2.2, deriv (F y'.1 0) s⟫) ≠ (0 : Space × ℝ) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have h2 : Continuous fun z : (ℝ × Phase) × ℝ => F z.1.1 0 z.2 :=
      hF.continuous.comp (by fun_prop : Continuous fun z : (ℝ × Phase) × ℝ => (z.1.1, z.2))
    have h3 : Continuous fun z : (ℝ × Phase) × ℝ => deriv (F z.1.1 0) z.2 :=
      (contDiff_pi.1 (contDiff_jet hF) 1).continuous.comp
        (by fun_prop : Continuous fun z : (ℝ × Phase) × ℝ => (z.1.1, z.2))
    refine ((h2.sub (by fun_prop)).prodMk (Continuous.inner (𝕜 := ℝ) (by fun_prop)
      h3)).continuousAt.eventually_ne fun h4 => h (.inl ⟨h0, s, ?_, ?_⟩)
    · exact sub_eq_zero.1 (congrArg Prod.fst h4)
    · exact congrArg Prod.snd h4
  have h2 : ∀ᶠ y' : ℝ × Phase in 𝓝 y, y'.2.1 - P y'.1 ≠ 0 :=
    ContinuousAt.eventually_ne (Continuous.continuousAt (by fun_prop)) fun h4 =>
      h (.inr ⟨sub_eq_zero.1 h4, h0⟩)
  obtain ⟨y', h3, h4, h5⟩ := ((mem_closure_iff_frequently.1 hy).and_eventually (h1.and h2)).exists
  rcases h3 with ⟨-, s, hs, hs'⟩ | h3
  · obtain ⟨s', hs1, e⟩ := ((F y'.1).periodic 0).exists_mem_Ico₀ Real.two_pi_pos s
    refine h4 s' (Ico_subset_Icc_self hs1) ?_
    rw [← (deriv_parameter (F y'.1) s').1, ← e, (deriv_parameter (F y'.1) s).1, hs, hs', sub_self]
    rfl
  · exact h5 (sub_eq_zero.2 h3.1)

/-- **Coordinates near a degenerate chord** of a generic family. -/
theorem HasSimpleFolds.exists_isFoldFamily (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2)
    (hP : ContDiff ℝ ∞ P) (h : HasSimpleFolds F P t₀)
    (hl : HasSimpleLines (unitConormal (F t₀) ∪ unitFibre (P t₀))) (c : LinkChord (F t₀) (P t₀))
    (hc : ¬ c.IsNondegenerate) {η : ℝ} (hη : 0 < η) :
    ∃ (G : ℝ → LineFamily) (τ : ℝ → ℝ) (k : ℝ → ℝ → ℝ) (σ r ε δ : ℝ),
      IsFoldFamily (fun t => conormalCone (F t) ∪ fibreCone (P t)) t₀ c.start c.length G τ k σ r 1 ε
        δ ∧ ∀ a ∈ Icc 0 δ, ∀ y ∈ (G a).region (2 * r) c.length,
          ∃ z ∈ Icc 0 c.length, ∃ s > 0, relDist y (scaleFibre s (reebFlow z c.start)) < η := by
  have hn : ‖c.start.2‖ = 1 := c.start_mem.elim (fun ⟨_, _, h, _⟩ => h) And.right
  obtain ⟨e, he⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (ι := Fin 3)
    (E := Space) (by simp) (v := fun _ => c.start.2) (s := {0})
      (orthonormal_subsingleton_iff.2 fun _ => hn)
  obtain ⟨ρ, q, q', hq, hq', hfold⟩ := h.exists_isSheet hF hP c hc e.orthonormal (he 0 rfl)
  refine KnotContact.exists_isFoldFamily c.length_pos e.orthonormal (he 0 rfl) ?_
    (fun y hy h0 => mem_of_mem_closure hF hP.continuous hy h0) (fun z hz hm => ?_) hq hq' hfold
      one_pos hη
  · rintro t y (⟨h0, s, hs, hs'⟩ | ⟨h0, h1⟩) c hc
    · exact .inl ⟨smul_ne_zero hc.ne' h0, s, hs, by simp [scaleFibre, inner_smul_left, hs']⟩
    · exact .inr ⟨h0, smul_ne_zero hc.ne' h1⟩
  · refine hz.2.ne (hl c.start c.start_mem z c.length hz.1 c.length_pos ?_ c.finish_mem)
    exact hm.imp (fun ⟨_, s, hs, hs'⟩ => ⟨s, hs, hn, hs'⟩) fun h => ⟨h.1, hn⟩

end KnotContact

end
