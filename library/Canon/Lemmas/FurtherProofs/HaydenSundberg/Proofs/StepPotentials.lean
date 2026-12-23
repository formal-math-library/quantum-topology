/-
Potentials modulo a subgroup on the complements of deaths and saddles.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.FlatPotentials
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.ReachingBottom

/-!
# Fundamental groups of the complements of deaths and saddles

Over the disc of a death and over the square of a saddle every point of the complement moves, at
the height of the change, to a place where the level stands still or has been free so far.  So
potentials extend upwards.

## Main results

* `FurtherProofs.HaydenSundberg.extendsUp_of_isDeathStep`;
* `FurtherProofs.HaydenSundberg.extendsUp_of_isSaddleStep`.
-/

open Set Filter Topology VanKampen Knot Function Canon Canon.LinkCobordism

noncomputable section

namespace FurtherProofs.HaydenSundberg

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : Knot.LinkCobordism F.link G.link} {s : Knot.MovieStep X Y}

/-- A point of the plane in polar coordinates. -/
theorem exists_eq_add_sqrt_smul (c z : ℝ × ℝ) :
    ∃ v : ℝ × ℝ, sqDistTo c (c + v) = 1 ∧ z = c + Real.sqrt (sqDistTo c z) • v := by
  rcases (sqDistTo_nonneg c z).eq_or_lt with h0 | h0
  · refine ⟨(1, 0), by simp [sqDistTo], ?_⟩
    rw [← h0, Real.sqrt_zero, zero_smul, add_zero, sqDistTo_eq_zero.1 h0.symm]
  · have hρ : 0 < Real.sqrt (sqDistTo c z) := Real.sqrt_pos.2 h0
    refine ⟨(Real.sqrt (sqDistTo c z))⁻¹ • (z - c), ?_, ?_⟩
    · rw [sqDistTo_add_smul, add_sub_cancel, inv_pow, Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']
    · rw [smul_inv_smul₀ hρ.ne', add_sub_cancel]

/-- **Potentials off a death extend upwards.** -/
theorem extendsUp_of_isDeathStep (hs : IsDeathStep F G E s) : ExtendsUp E := by
  obtain ⟨c, r, h, τ, ρ, hS⟩ := exists_isCircleShape_of_isDeathStep hs
  have h0 := left_mem_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1)
  refine extendsUp_of_flat (R := roundDisc c r) (h := h) (fun t ht x hx => ?_)
    (fun t ht x hx hm => ((hS.inside t ht x hx).1 ((mem_toSlab_iff E ht x).2 hm)).1)
    fun z hz t ht hm => ?_
  · rw [← mem_toSlab_iff E ht, hS.outside t ht x hx, ← hS.outside 0 h0 x hx,
      mem_toSlab_iff E h0, mem_carrier_iff_of_le_zero E le_rfl]
  have hmem : ∀ w ∈ roundDisc c r, ∀ s ∈ Icc (0 : ℝ) 1,
      ((flatPoint h w, s) ∈ E.carrier ↔ sqDistTo c w = ρ s) := fun w hw s hs => by
    rw [← mem_toSlab_iff E hs, hS.inside s hs (flatPoint h w) hw]
    simp
  have hj : ∀ f : ℝ → ℝ × ℝ, Continuous f → f 0 = z →
      (∀ u ∈ Icc (0 : ℝ) 1, f u ∈ roundDisc c r ∧ sqDistTo c (f u) ≠ ρ t) →
      JoinedIn {q : (ℝ × ℝ) × ℝ | q.1 ∈ roundDisc c r ∧ (flatPoint h q.1, q.2) ∉ E.carrier}
        (z, t) (f 1, t) := fun f hf h0 hfu => by
    refine JoinedIn.ofLine (f := fun u => (f u, t)) (by fun_prop) (by rw [h0]) rfl ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨(hfu u hu).1, fun hm => (hfu u hu).2 ((hmem _ (hfu u hu).1 t ht).1 hm)⟩
  obtain ⟨v, hv, hzv⟩ := exists_eq_add_sqrt_smul c z
  set d := Real.sqrt (sqDistTo c z) with hd
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = sqDistTo c z := Real.sq_sqrt (sqDistTo_nonneg c z)
  have hdr : d ≤ r := (Real.sqrt_le_left hS.radius_pos.le).2 hz
  have hsq : ∀ a : ℝ, sqDistTo c (c + a • v) = a ^ 2 := fun a => by
    rw [sqDistTo_add_smul, hv, mul_one]
  have hdisc : ∀ a : ℝ, 0 ≤ a → a ≤ r → c + a • v ∈ roundDisc c r := fun a ha har =>
    mem_roundDisc_iff.2 (by rw [hsq]; exact pow_le_pow_left₀ ha har 2)
  rcases lt_or_gt_of_ne (fun he => hm ((hmem z hz t ht).2 he)) with hlt | hgt
  · -- inside the circle one moves to the centre
    have hu' : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (1 - u) * d ∧ (1 - u) * d ≤ d := fun u hu =>
      ⟨mul_nonneg (by linarith [hu.2]) hd0, by nlinarith [hu.1]⟩
    refine ⟨_, t, ht.1, fun s hs hst hms => ?_, hj (fun u => c + ((1 - u) * d) • v) (by fun_prop)
      (by rw [sub_zero, one_mul, ← hzv]) fun u hu => ⟨hdisc _ (hu' u hu).1
        ((hu' u hu).2.trans hdr), ?_⟩⟩
    · rw [hmem _ (hdisc _ (hu' 1 (right_mem_Icc.2 zero_le_one)).1
        ((hu' 1 (right_mem_Icc.2 zero_le_one)).2.trans hdr)) s hs, hsq, sub_self, zero_mul,
        zero_pow two_ne_zero] at hms
      rcases hst.eq_or_lt with rfl | hst
      · linarith [sqDistTo_nonneg c z]
      · refine absurd hms (hS.after s hs ?_).1.ne
        by_contra h3
        linarith [hS.before t ht (by linarith), sqDistTo_nonneg c z]
    · rw [hsq]
      have h3 := pow_le_pow_left₀ (hu' u hu).1 (hu' u hu).2 2
      linarith
  · -- outside the circle one moves to the boundary of the disc
    have hu' : ∀ u ∈ Icc (0 : ℝ) 1, d ≤ d + u * (r - d) ∧ d + u * (r - d) ≤ r := fun u hu =>
      ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    refine ⟨_, t, ht.1, fun s hs hst hms => ?_, hj (fun u => c + (d + u * (r - d)) • v)
      (by fun_prop) (by rw [zero_mul, add_zero, ← hzv]) fun u hu =>
        ⟨hdisc _ (hd0.trans (hu' u hu).1) (hu' u hu).2, ?_⟩⟩
    · rw [hmem _ (hdisc _ (by simpa using hS.radius_pos.le) (by simp)) s hs, hsq, one_mul,
        add_sub_cancel] at hms
      rcases le_or_gt 0 (-1 * (s - τ)) with h3 | h3
      · exact absurd hms (hS.rho_mem ⟨hs, h3⟩).2.ne'
      · linarith [hS.before s hs h3, sq_nonneg r]
    · rw [hsq]
      have h3 := pow_le_pow_left₀ hd0 (hu' u hu).1 2
      linarith

section Saddle

variable {L₀ L₁ : Canon.Link} {S : Canon.LinkCobordism L₀ L₁} {e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ}
  {h τ σ : ℝ} {γ : ℝ → ℝ → ℝ}

/-- The places over the square and the times at which the curve of a saddle is elsewhere. -/
def offCurve (γ : ℝ → ℝ → ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {y | y.1 ∈ profileSquare ∧ y.2 ∈ Icc (0 : ℝ) 1 ∧ y.1.1 ^ 2 ≠ γ y.1.2 y.2}

/-- From a place in the middle between the two arcs of the curve one moves to a side of the square
that stands still. -/
theorem exists_joinedIn_side (hS : S.IsSaddleShape e h τ σ γ) {q t : ℝ} (hq : q ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h0 : 0 < γ q t) :
    ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧ ∃ t' ∈ Icc (0 : ℝ) 1,
      JoinedIn (offCurve γ) ((0, q), t) ((0, δ), t') := by
  have hoff : ∀ u ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 < γ u s →
      (((0, u), s) : (ℝ × ℝ) × ℝ) ∈ offCurve γ := fun u hu s hs hpos =>
    ⟨⟨by norm_num, hu⟩, hs, by simpa using hpos.ne⟩
  have hline : ∀ {q q' t : ℝ}, q ∈ Icc (-1 : ℝ) 1 → q' ∈ Icc (-1 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      (∀ u ∈ uIcc q q', 0 < γ u t) → JoinedIn (offCurve γ) ((0, q), t) ((0, q'), t) := by
    intro q q' t hq hq' ht hpos
    refine JoinedIn.ofLine (f := fun u => ((0, q + u * (q' - q)), t)) (by fun_prop) (by simp)
      (by simp) ?_
    rintro _ ⟨u, hu, rfl⟩
    have h1 : q + u * (q' - q) ∈ uIcc q q' := by
      rw [← segment_eq_uIcc, segment_eq_image']
      exact ⟨u, hu, rfl⟩
    exact hoff _ (uIcc_subset_Icc hq hq' h1) t ht (hpos _ h1)
  have h1I : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  rcases le_or_gt (σ * (t - τ)) 0 with hs | hs
  · -- where the curve runs through the square one moves along it, away from the change
    obtain ⟨t₀, ht₀, hs₀⟩ : ∃ t₀ ∈ Icc (0 : ℝ) 1, σ * (t₀ - τ) < 0 := by
      rcases hS.sign with rfl | rfl
      · exact ⟨0, by norm_num, by linarith [hS.time_mem.1]⟩
      · exact ⟨1, by norm_num, by linarith [hS.time_mem.2]⟩
    refine ⟨1, .inl rfl, t₀, ht₀, .trans ?_ (hline hq h1I ht₀ fun u hu =>
      hS.through t₀ ht₀ hs₀ u (uIcc_subset_Icc hq h1I hu))⟩
    refine JoinedIn.ofLine (f := fun u => ((0, q), t + u * (t₀ - t))) (by fun_prop) (by simp)
      (by simp) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hI : t + u * (t₀ - t) ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc ht ht₀ (by
      rw [← segment_eq_uIcc, segment_eq_image']
      exact ⟨u, hu, rfl⟩)
    refine hoff q hq _ hI ?_
    rcases hu.1.eq_or_lt with rfl | hu0
    · simpa using h0
    · exact hS.through _ hI (by nlinarith [hu.2]) q hq
  · -- where it is cut one moves away from the gap
    obtain ⟨q₁, q₂, hq₁, h12, hq₂, hiff⟩ := hS.cut t ht hs
    have hpos : ∀ u ∈ Icc (-1 : ℝ) 1, u < q₁ ∨ q₂ < u → 0 < γ u t := fun u hu h3 => by
      rcases lt_trichotomy (γ u t) 0 with h4 | h4 | h4
      · have := (hiff u hu).1.1 h4
        rcases h3 with h3 | h3 <;> linarith
      · rcases (hiff u hu).2.1 h4 with rfl | rfl <;> rcases h3 with h3 | h3 <;> linarith
      · exact h4
    rcases lt_or_ge q q₁ with h3 | h3
    · have h2I : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
      refine ⟨-1, .inr rfl, t, ht, hline hq h2I ht fun u hu => ?_⟩
      rw [uIcc_of_ge hq.1] at hu
      exact hpos u ⟨hu.1, hu.2.trans hq.2⟩ (.inl (hu.2.trans_lt h3))
    · refine ⟨1, .inl rfl, t, ht, hline hq h1I ht fun u hu => ?_⟩
      rw [uIcc_of_le hq.2] at hu
      refine hpos u ⟨hq.1.trans hu.1, hu.2⟩ (.inr (lt_of_lt_of_le ?_ hu.1))
      by_contra h4
      rcases h3.eq_or_lt with rfl | h3
      · exact h0.ne' ((hiff q₁ hq).2.2 (.inl rfl))
      rcases (not_lt.1 h4).eq_or_lt with rfl | h4
      · exact h0.ne' ((hiff q hq).2.2 (.inr rfl))
      · exact absurd ((hiff q hq).1.2 ⟨h3, h4⟩) (not_lt.2 h0.le)

/-- Off the curve of a saddle one moves to a place which the curve never meets. -/
theorem exists_joinedIn_offCurve (hS : S.IsSaddleShape e h τ σ γ) {y : (ℝ × ℝ) × ℝ}
    (hy : y ∈ offCurve γ) : ∃ w ∈ profileSquare, ∃ t ∈ Icc (0 : ℝ) 1,
      (∀ s ∈ Icc (0 : ℝ) 1, w.1 ^ 2 ≠ γ w.2 s) ∧ JoinedIn (offCurve γ) y (w, t) := by
  obtain ⟨⟨p, q⟩, t⟩ := y
  obtain ⟨⟨hp, hq⟩, ht, hne⟩ := hy
  have hline : ∀ p' ∈ Icc (-1 : ℝ) 1, (∀ u ∈ Icc (0 : ℝ) 1, (p + u * (p' - p)) ^ 2 ≠ γ q t) →
      JoinedIn (offCurve γ) ((p, q), t) ((p', q), t) := fun p' hp' hoff => by
    refine JoinedIn.ofLine (f := fun u => ((p + u * (p' - p), q), t)) (by fun_prop) (by simp)
      (by simp) ?_
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨⟨uIcc_subset_Icc hp hp' ?_, hq⟩, ht, hoff u hu⟩
    rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨u, hu, rfl⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨δ, hδ, t', ht', hj⟩ := exists_joinedIn_side hS hq ht ((sq_nonneg p).trans_lt hlt)
    refine ⟨(0, δ), ⟨by norm_num, by rcases hδ with rfl | rfl <;> norm_num⟩, t', ht',
      fun s hs => ?_, .trans (hline 0 (by norm_num) fun u hu => ?_) hj⟩
    · rw [hS.profile_edge hδ hs, zero_pow two_ne_zero]
      exact (hS.profile_edge_zero_pos hδ).ne
    · refine (lt_of_le_of_lt ?_ hlt).ne
      have h3 : (1 - u) ^ 2 ≤ 1 := pow_le_one₀ (by linarith [hu.2]) (by linarith [hu.1])
      calc (p + u * (0 - p)) ^ 2 = (1 - u) ^ 2 * p ^ 2 := by ring
        _ ≤ 1 * p ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg p)
        _ = p ^ 2 := one_mul _
  · obtain ⟨ε, hε, hεp⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 ≤ ε * p := by
      rcases le_total 0 p with h3 | h3
      · exact ⟨1, .inl rfl, by linarith⟩
      · exact ⟨-1, .inr rfl, by linarith⟩
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    refine ⟨(ε, q), ⟨by rcases hε with rfl | rfl <;> norm_num, hq⟩, t, ht, fun s hs => ?_,
      hline ε (by rcases hε with rfl | rfl <;> norm_num) fun u hu => ?_⟩
    · rw [hε2]
      exact (hS.lt_one s hs q hq).ne'
    · refine (hgt.trans_le ?_).ne'
      have h3 : ε * p ≤ 1 := by rcases hε with rfl | rfl <;> linarith [hp.1, hp.2]
      have h4 : ε * p ≤ ε * p + u * (1 - ε * p) := by nlinarith [hu.1]
      calc p ^ 2 = (ε * p) ^ 2 := by rw [mul_pow, hε2, one_mul]
        _ ≤ (ε * p + u * (1 - ε * p)) ^ 2 := pow_le_pow_left₀ hεp h4 2
        _ = (ε * (p + u * (ε - p))) ^ 2 := by
          rw [← hε2]
          ring
        _ = (p + u * (ε - p)) ^ 2 := by rw [mul_pow, hε2, one_mul]

end Saddle

/-- **Potentials off a saddle extend upwards.** -/
theorem extendsUp_of_isSaddleStep (hs : IsSaddleStep F G E s) : ExtendsUp E := by
  obtain ⟨e, h, τ, σ, γ, hS⟩ := hs.exists_isSaddleShape
  have h0 := left_mem_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1)
  refine extendsUp_of_flat (R := {z | e.symm z ∈ profileSquare}) (h := h) (fun t ht x hx => ?_)
    (fun t ht x hx hm => ((hS.inside t ht x hx).1 ((mem_toSlab_iff E ht x).2 hm)).1)
    fun z hz t ht hm => ?_
  · rw [← mem_toSlab_iff E ht, hS.outside t ht x hx, ← hS.outside 0 h0 x hx,
      mem_toSlab_iff E h0, mem_carrier_iff_of_le_zero E le_rfl]
  have hmem : ∀ w ∈ profileSquare, ∀ s ∈ Icc (0 : ℝ) 1,
      ((flatPoint h (e w), s) ∈ E.carrier ↔ w.1 ^ 2 = γ w.2 s) := fun w hw s hs => by
    rw [← mem_toSlab_iff E hs]
    exact hS.squarePoint_mem_iff hw hs
  have hze : e (e.symm z) = z := e.apply_symm_apply z
  obtain ⟨w, hw, t', ht', hfree, hj⟩ := exists_joinedIn_offCurve hS (y := (e.symm z, t))
    ⟨hz, ht, fun he => hm (by rw [← hze]; exact (hmem _ hz t ht).2 he)⟩
  refine ⟨e w, t', ht'.1, fun s hs _ hms => hfree s hs ((hmem w hw s hs).1 hms), ?_⟩
  have h3 := hj.map (f := fun y : (ℝ × ℝ) × ℝ => (e y.1, y.2))
    ((e.continuous.comp continuous_fst).prodMk continuous_snd)
  rw [hze] at h3
  refine h3.mono ?_
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨?_, fun hms => hy.2.2 ((hmem _ hy.1 _ hy.2.1).1 hms)⟩
  show e.symm (e y.1) ∈ profileSquare
  rw [e.symm_apply_apply]
  exact hy.1

end FurtherProofs.HaydenSundberg

end
